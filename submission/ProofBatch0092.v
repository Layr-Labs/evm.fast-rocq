From Candidate Require Import ProofBatch0091 ProofBatch0036 ProofBatch0007 ProofBatch0012 ProofBatch0000 ProofBatch0065 ProofBatch0021 ProofBatch0028 ProofBatch0055 ProofBatch0054 ProofBatch0003 ProofBatch0002 ProofBatch0013 ProofBatch0024 ProofBatch0011 ProofBatch0070 ProofBatch0035 ProofBatch0023 ProofBatch0073 ProofBatch0018 ProofBatch0077 ProofBatch0074 ProofBatch0025 ProofBatch0006 ProofBatch0047 ProofBatch0046 ProofBatch0014 ProofBatch0022 ProofBatch0004 ProofBatch0045 ProofBatch0057 ProofBatch0001 ProofBatch0058 ProofBatch0026 ProofBatch0039 ProofBatch0037 ProofBatch0056 ProofBatch0080 ProofBatch0067 ProofBatch0040 ProofBatch0043 ProofBatch0029 ProofBatch0076 ProofBatch0078 ProofBatch0084 ProofBatch0063 ProofBatch0069 ProofBatch0059 ProofBatch0075 ProofBatch0019 ProofBatch0010 ProofBatch0083 ProofBatch0064 ProofBatch0008 ProofBatch0034 ProofBatch0005 ProofBatch0032 ProofBatch0082 ProofBatch0066 ProofBatch0072 ProofBatch0088 ProofBatch0038 ProofBatch0041 ProofBatch0052 ProofBatch0068 ProofBatch0042 ProofBatch0009 ProofBatch0020 ProofBatch0053 ProofBatch0049 ProofBatch0030 ProofBatch0051 ProofBatch0061 ProofBatch0044 ProofBatch0050 ProofBatch0031 ProofBatch0033 ProofBatch0071 ProofBatch0081 ProofBatch0062 ProofBatch0060 ProofBatch0090 ProofBatch0089 ProofBatch0017 ProofBatch0079 ProofBatch0086 ProofBatch0085.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation SubmissionModel NatE Challenge Observations.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith Relations.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
Module QbR9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QbR7 QcU QJ QT QN QcF Qa2 QhN QaG Qam QaI QQ QG Qac Qbs Qae Qao Qad Qavs Qbn QaU QbJ Qxv ProtectedGlobal QU.
Open Scope N_scope.
Definition Yg6Z:=match Yjc with|Seq(If _(Dec _ _ _(Seq _(Dec _ _ _(Seq(panLang.Call(Some(None,Some(_,(_,h))))_ _)_))))_)_=>h|_=>panLang.Skip end.
Definition Yg6a:=map strlit["create_finish";"state_restore";"refill_frame_state_gas";"frame_halt"].
Definition Yg6b:=check_name(strlit "ev")(check_name(strlit "ev")(YGC(strlit "ev"))(strlit "ceil32"))(strlit "words_of").
Example deposit_keeps_ev:forallb(fun f=>call_global_check(strlit "ev")(enabled Yg6b)(YoE f))Yg6a=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg6c {F}(s t:state 64 F)f args p ls rt child r:code s=Yi ->List.In f Yg6a ->QJ.entry_call s f args p ls rt ->YF s child ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->YF t child.
Proof.
intros C Member Enter Active Run;pose proof deposit_keeps_ev as Check;rewrite forallb_forall in Check.
pose proof(YEW s f args p ls rt C Enter)as Eq.
unfold YF;rewrite(YbN _ _(@YbAd F _ _ _(@YbAd F _ _ _(YnJ _)))p ltac:(rewrite Eq;apply Check;exact Member) (set_locals ls(dec_clock s))t r C Run);exact Active.
Qed.
Definition Yg6d:=panLang.Store(YfH(strlit "ev")120)(Var Global(strlit "evm_empty")).
Definition Yg6e:=panLang.Store(YfH(strlit "ev")128)(Const(n2w 0)).
Definition Yuw f args:prog 64:=panLang.Call(Some(None,None))f args.
Example deposit_handler_shape:Yg6Z=Seq(Yuw(strlit "state_restore")[Var Local(strlit "snapshot")]) (Seq(Yuw(strlit "refill_frame_state_gas")[])(Seq(Yuw(strlit "frame_halt")[Var Local(strlit "err")]) (Seq Yg6d Yg6e))).
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma Yg6f {F}(s t:state 64 F)q frame h r:mapped s ->YF s frame ->YH frame ->Yiq s(strlit "evm_empty") ->Yn s h ->alignment.aligned 3 h ->w2n h<=w2n Yy -> (q=Yg6d \/q=Yg6e) ->evaluate(q,s)=(r,t) ->YaZ r ->table_heap_frame s t h h/\globals t=globals s.
Proof.
intros M Child Fr(empty&Empty)Hp Al Max Kind E Flow.
assert(Norm:r=None).
{ destruct r as[res|];[|reflexivity];destruct res;cbn in Flow;try contradiction;destruct Kind as[->| ->];unfold Yg6d,Yg6e in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;discriminate E. }
subst r;assert(Store:exists off val w,off<=200/\q=panLang.Store(YfH(strlit "ev")off)val/\eval s val=Some(ValWord w)).
{ destruct Kind as[->| ->];[exists 120, (Var Global(strlit "evm_empty")),empty|exists 128,(Const(n2w 0)),(n2w 0)];repeat split;try lia;assumption. }
destruct Store as(off&val&w&Bound& -> &Read).
destruct(YeTF s t _ _ E)as(_&G&_);split;[|exact G].
destruct(YbQ s t _ _ _ _(YdJ s _ frame off Child)Read E)as(_&_&Keep).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);constructor;try assumption.
- unfold Yn;now rewrite G.
- exact(conj(N.le_refl _)Max).
- now rewrite G.
- now rewrite G.
- intros a A;apply Keep;apply(heap_away_child frame a Fr);[change(w2n Yy)with scratchStart in Max;lia|exact Bound].
Qed.
Import QSR QbD Qdu Qaj Qab Qaq QFP.
Definition YEu:=panLang.Call(Some(None,Some(strlit "EvmErr",(strlit "err",Yg6Z)))) (strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")].
Import QbR8.
Section Catch.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(child message:word 64).
Let live(s:state 64 F):=P s/\YF s child.
Hypotheses(M:mapped start)(Fr:YH child)(Empty:Yiq start(strlit "evm_empty")).
Hypothesis same:forall s t,Yj t=Yj s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis heap:forall s,P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t.
Hypothesis calls:forall q f args,(f=strlit "create_finish" \/f=strlit "state_restore") ->YN q f args ->forall s p ls rt r z,reached root start q s ->P s ->YF s child -> (f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\Ya s(strlit "msg")message) ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->P z.
Lemma Yg6g q f args:List.In f Yg6a ->YN q f args ->forall s p ls rt r z,reached root start q s ->live s -> (f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\Ya s(strlit "msg")message) ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->live z.
Proof.
intros Member Here s p ls rt r z At(Ps&Act)Named Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[|exact(Yg6c s z f args p ls rt child r(proj1 Ms)Member Enter Act Run)].
destruct(decide(f=strlit "create_finish" \/f=strlit "state_restore"))as[Exp|Other].
- exact(calls q f args Exp Here s p ls rt r z At Ps Act Named Enter Run Flow).
- assert(Helper:Yg6W f).
{ unfold Yg6W;cbn in Member;intuition congruence. }
destruct(heap s Ps)as(h&Hp&Al&Max).
destruct(Yg6X s z f args p ls rt child r Ms Helper Enter Fr Act Run Flow h Hp Max Al)as(H&A&I).
exact(transfer(set_locals ls(dec_clock s))z h Ms H A I(same s(set_locals ls(dec_clock s))eq_refl Ps)).
Qed.
Lemma Yg6h f args:f<>strlit "create_finish" ->List.In f Yg6a ->Yej root start live(Yuw f args).
Proof.
intros NotFinish Member;refine(Y1Z root start live(fun _=>false)(fun g=>bool_decide(g=f))_ M _ _ _ _).
- intros s t Ms E D B(Ps&A);split;[exact(move s t Ms E D B Ps)|unfold YF;now rewrite(f_equal snd E:globals t=globals s)].
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;intros s p ls rt r z At Live Enter E Flow;exact(Yg6g q f es Member Here s p ls rt r z At Live ltac:(contradiction)Enter E Flow).
- cbn[Yuw Ye8 local_destination];apply bool_decide_spec;reflexivity.
Qed.
Lemma Yg6i q:(q=Yg6d \/q=Yg6e) ->Yej root start live q.
Proof.
intros Kind s r t At(Ps&Ev)E Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(heap s Ps)as(h&H&A&Max).
destruct(Yg6f s t q child h r Ms Ev Fr(YrS _ _ _ _ _ At Empty)H A Max Kind E Flow)as(Fm&G).
split;[apply(transfer s t h Ms Fm);[now rewrite G|now rewrite G|exact Ps]|unfold YF;now rewrite G].
Qed.
Theorem Yg6j:forall s r t,reached root start YEu s ->live s ->Ya s(strlit "msg")message ->evaluate(YEu,s)=(r,t) ->YaZ r ->live t.
Proof.
assert(SameLive:forall s t,Yj t=Yj s ->live s ->live t).
{ intros s t E(Ps&A);split;[exact(same s t E Ps)|].
change(YF(Yj t)child);rewrite E;exact A. }
unfold YEu;apply(Yg6Y root start live SameLive(fun s=>Ya s(strlit "msg")message)).
- reflexivity.
- intros s p ls rt r z At Live Named Enter E Flow.
refine(Yg6g YEu(strlit "create_finish") [Var Local(strlit "msg");Var Local(strlit "child")] (or_introl eq_refl) (conj eq_refl eq_refl)s p ls rt r z At Live _ Enter E Flow);intro;auto.
- rewrite deposit_handler_shape;repeat apply YbN6.
+apply Yg6h;[discriminate|cbn;tauto].
+apply Yg6h;[discriminate|cbn;tauto].
+apply Yg6h;[discriminate|cbn;tauto].
+apply Yg6i;now left.
+apply Yg6i;now right.
Qed.
End Catch.
End QbR9.
Module QbRA.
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
Import Qbq QaX Qcu Qeg.
Import Qb9 QTA ProtectedGlobal Qa2.
Definition Yg6k:=List.map strlit["charge_state_gas";"charge_gas";"add_sat"].
Definition Yg6l:list N:=[64;72;184;192].
Example deposit_helpers_checked:forallb(YbOO(YdB Yg6k)Yg6l)Yg6k=true/\ forallb(preserves_key(strlit "ev")4)Yg6k=true.
Proof. vm_compute;split;reflexivity. Qed.
End QbRA.
Module QbRB.
Import QbR5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaG Qao Qad Qbs Qae QJ QQ QN QT QF5 Qv5.
Import QbR6 QbR9 QQo Qaj QbRA Qac Qb9 ProtectedGlobal QcF.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import Qbk QBA Qzs Qa1 QaMu Qbj Q86 QU QaA Qsy.
Import extra.
Local Opaque evaluate Yi.
Section Return.
Context {F:Type}(P:state 64 F->Prop)(child:word 64).
Hypothesis Fr:YH child.
Hypothesis Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yn x hp/\aligned 3 hp/\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp,mapped x ->table_heap_frame x y hp hp ->FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->P x ->P y.
Local Lemma Yg6m(s t:state 64 F)f args:mapped s ->YF s child ->Yp3 f=true ->evaluate(panLang.Call(Some(None,None))f args,s)=(None,t) ->P s ->P t/\YF t child.
Proof.
intros M A Fee Run Ps;destruct(Ydi s t None f args Run)as(b&ls&rt&v&z&Enter&E&Last&_).
set(en:=set_locals ls(dec_clock s))in*;destruct(Heap s Ps)as(h&Ptr&Al&Max).
destruct(Yg6V s z f args b ls rt _ child h M A Fr Fee Enter E Ptr Al Max)as(H&Ac&Ix).
pose proof(Transfer en z h M H Ac Ix(Move s en M eq_refl eq_refl eq_refl Ps))as Pz.
split.
- apply(Move z t(YI _ _ _ _ E M));[exact(f_equal(@Yx F)Last)|exact(f_equal(@memaddrs _ _)Last)|exact(f_equal(@be _ _)Last)|exact Pz].
- destruct Enter as(vs&_&L&_);rewrite(proj1 M)in L.
assert(Member:YdB Yg6k f=true)by(apply orb_true_iff in Fee as[V|V];apply bool_decide_spec in V;subst f;reflexivity).
unfold YF;rewrite(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Last:FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals z)(strlit "ev")).
rewrite(Yz6 _ _(proj2 deposit_helpers_checked)f Member vs b ls rt L en z _(proj1 M)E);exact A.
Qed.
Theorem Yg6n(s t:state 64 F)ret:mapped s ->YF s child ->P s ->evaluate(body,s)=(Some(panSem.Return ret),t) ->exists n c last,reached body s YEU c/\Ya c(strlit "n")n/\w2n n<=65536/\ FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\YF c child/\P c/\evaluate(YEU,c)=(Some(panSem.Return ret),last) /\ (P last ->P t).
Proof.
intros M A Ps Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v0&z0&Read0&_).
destruct(YcPd s 120 v0 Read0)as(kid&Kid).
destruct(Yg6U s t kid ret Kid Run)as(n&x&u&_&Message&Size&Nx&Cx&Dx&Same&End&Site&Tail).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Move s x M Same Dx(Qbj.reached_byte_order _ _ _ _ Site)Ps)as Px.
unfold YcRJ in Tail;cbn[Yh guestFn_create_finish panLang.body]in Tail.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs&p&ls&rt&val&z&last&Args&Look&_&Words&At&Fees& ->).
lazymatch type of Fees with evaluate(_,?st)=_=>set(a:=st)in Fees,At end.
rewrite(proj1 Mx)in Look.
pose proof(YbTM(strlit "words_of")eq_refl _ _ _ _ Look(set_locals ls(dec_clock x))z _(proj1 Mx)Words)as Read.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(evaluate_invariants _ _ _ _ Words)as(D&_&B&_).
assert(Pa:P a)by(exact(Move x a Mx Read D B Px)).
assert(Aa:YF a child)by(unfold YF;change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord child));rewrite(f_equal snd Read:globals z=globals x),(f_equal snd Same:globals x=globals s);exact A).
assert(Na:Ya a(strlit "n")n)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx).
lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>destruct(YdA q rest a _ _(Ynh q eq_refl)Fees)as(b&Reg&Fees')end.
lazymatch type of Fees' with evaluate(Seq ?q ?rest,_)=_=>destruct(YdA q rest b _ _(Ynh q eq_refl)Fees')as(c&Bank&Install)end.
pose proof(Yg6m a b(strlit "charge_gas")_ Ma Aa eq_refl Reg Pa)as(Pb&Ab).
pose proof(Yg6m b c(strlit "charge_state_gas")_(YI _ _ _ _ Reg Ma)Ab eq_refl Bank Pb)as(Pc&Ac).
assert(Visit:reached body s YEU c).
{ lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest a b Reg))as Next end.
exact(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ b c Bank)). }
assert(Nc:Ya c(strlit "n")n).
{ unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ymy(strlit "n")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ymy(strlit "n")q eq_refl _ _ _ Reg Logic.I)end;exact Na. }
assert(McSlot:FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg")).
{ lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ymy(strlit "msg")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ymy(strlit "msg")q eq_refl _ _ _ Reg Logic.I)end.
unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Message. }
exists n,c,last;refine(conj Visit(conj Nc(conj Size(conj McSlot(conj Ac(conj Pc(conj Install _))))))).
intro Pl;destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
destruct(evaluate_invariants _ _ _ _ Install)as(Dl&_&Bl&_).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
apply(Move last t(YI _ _ _ _ Install Mc));[exact(eq_sym End)| | |exact Pl].
- rewrite Dt,Dl;exact(eq_sym(proj2 Mc)) || (rewrite(proj2 Mc),(proj2 M);reflexivity).
- rewrite Bt,Bl;exact(eq_sym(Qbj.reached_byte_order _ _ _ _ Visit)).
Qed.
End Return.
End QbRB.
Module QbRC.
Import QbA QF5 QZ Qaa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaG Qaa Qao Qad Qbs Qae QJ QQ QN QT QbA QF5 Qv5.
Import QbR6 QbR9 QSR Qaj Qbc QbRA Qac Qb9 Qbn ProtectedGlobal QcF.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import Qb8x Qdu.
Import extra.
Local Opaque evaluate Yi.
Definition Yg6o(child a:word 64):=forall i,List.In i[64;72;184;192] ->a<>(child+n2w i)%w.
Lemma YZ4 child:YH child ->Yg6o child(child+n2w 112)%w.
Proof.
intros Fr off[<-|[<-|[<-|[<-|[]]]]];intro Eql;apply(f_equal w2n)in Eql;destruct Fr as(_&Top&_);change(w2n child+280<=2965299200)in Top;rewrite !Yo in Eql by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Section Caught.
Context {F:Type}(P:state 64 F->Prop)(child:word 64).
Hypothesis Fr:YH child.
Hypothesis Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yn x hp/\aligned 3 hp/\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp,mapped x ->table_heap_frame x y hp hp ->FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->P x ->P y.
Let live(x:state 64 F):=P x/\YF x child.
Local Lemma lift x y:mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->live x ->live y.
Proof. intros M H D B(Px&Ev);split;[exact(Move x y M H D B Px)|unfold YF;now rewrite(f_equal snd H:globals y=globals x)]. Qed.
Local Definition before_deposit p:=Ye8(arithmetic_read_only(arithmetic_reader 5))Yp3 p.
Lemma Yg6p(TransferMessage:forall x y hp,mapped x ->table_heap_frame x y hp hp ->FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") -> (forall a,Yg6o child a ->memory y a=memory x a) ->P x ->P y)p:before_deposit p=true ->forall x r z,mapped x ->live x ->evaluate(p,x)=(r,z) ->YaZ r ->live z.
Proof.
intros Check x r z M L E Fl.
refine(Y1Z p x live _ _ p M lift _ _ Check x r z(reached_root _ _)L E Fl).
- intros q Test s res t At Ps Run Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(lift s t Ms(YdD _(Yb3 5)q Test s t res(proj1 Ms)Run)D B Ps).
- intros q f args Fee Here s b ls rt res t At(Ps&Ev)Enter Run Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
set(en:=set_locals ls(dec_clock s))in*;destruct(Heap s Ps)as(h&Ptr&Al&Max).
destruct(Yg6V s t f args b ls rt res child h Ms Ev Fr Fee Enter Run Ptr Al Max)as(H&A&I).
assert(Cells:forall a,(forall i,List.In i[64;72;184;192] ->a<>(child+n2w i)%w) ->memory t a=memory en a).
{ intros a Away;exact(YhE b en a(proj1 Ms) (YTx s _ _ _ _ _ child a(proj1 Ms)Ev Away Fee Enter) (_,_) (reached_root _ _)(QbA.checked_callee _ _ _ _ _ _(proj1 Ms)Enter)res t Run). }
split;[exact(TransferMessage en t h Ms H A I Cells(Move s en Ms eq_refl eq_refl eq_refl Ps))|].
destruct Enter as(vs&_&Look&_);rewrite(proj1 Ms)in Look.
assert(Member:YdB Yg6k f=true)by(apply orb_true_iff in Fee as[V|V];apply bool_decide_spec in V;subst f;reflexivity).
unfold YF;rewrite(Yz6 _ _(proj2 deposit_helpers_checked)f Member vs b ls rt Look en t res(proj1 Ms)Run);exact Ev.
Qed.
Lemma Yg6q(TransferMessage:forall x y hp,mapped x ->table_heap_frame x y hp hp ->FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->Yl y child 112=Yl x child 112 ->P x ->P y)p:before_deposit p=true ->forall x r z,mapped x ->live x ->evaluate(p,x)=(r,z) ->YaZ r ->live z.
Proof.
refine(Yg6p _ p);intros x y hp M H A I Cells;apply(TransferMessage x y hp M H A I).
exact(Cells _(YZ4 child Fr)).
Qed.
Lemma Yg6r p:before_deposit p=true ->forall x r z,mapped x ->live x ->evaluate(p,x)=(r,z) ->YaZ r ->live z.
Proof. apply(Yg6q(fun x y hp M H A I _=>Transfer x y hp M H A I)). Qed.
Local Definition caught(p:prog 64):=forall(s t:state 64 F)err,mapped s ->live s ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->P t.
Local Lemma caught_decl k sh e q:caught q ->caught(Dec k sh e q).
Proof.
intros Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(bool_decide _)eqn:S;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[r u]eqn:Run in E;injection E as -> <-.
eapply(Move u);[exact(YI _ _ _ _ Run M)|reflexivity|reflexivity|reflexivity|].
exact(Next en u err M(lift s en M eq_refl eq_refl eq_refl L)Run).
Qed.
Local Lemma caught_seq p q:before_deposit p=true ->caught q ->caught(Seq p q).
Proof.
intros Check Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[res|]u]eqn:Run.
- injection E as -> <-;exact(proj1(Yg6r p Check s _ u M L Run eq_refl)).
- exact(Next u t err(YI _ _ _ _ Run M)(Yg6r p Check s None u M L Run I)E).
Qed.
Local Lemma caught_read k sh f args q:@Y4n F f ->caught q ->caught(DecCall k sh f args q).
Proof.
intros Read Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock s=?0)eqn:Cl;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[o z]eqn:B.
rewrite(proj1 M)in Look;pose proof(Read _ _ _ _ Look(set_locals ls(dec_clock s))z o(proj1 M)B)as Same.
destruct(evaluate_invariants _ _ _ _ B)as(D&_&Bt&_).
assert(Keep:forall u:state 64 F,Yx u=Yx z ->memaddrs u=memaddrs z ->be u=be z ->live u).
{ intros u H U V;exact(lift s u M(eq_trans H Same)(eq_trans U D)(eq_trans V Bt)L). }
destruct o as[[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_&&_)%bool eqn:C in E;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[r u]eqn:Q in E;injection E as -> <-.
assert(Me:mapped en)by exact(YI _ _ _ _ B M).
eapply(Move u);[exact(YI _ _ _ _ Q Me)|reflexivity|reflexivity|reflexivity|].
exact(Next en u err Me(Keep en eq_refl eq_refl eq_refl)Q).
- injection E as -> -> <-;apply(proj1(Keep(empty_locals z)eq_refl eq_refl eq_refl)).
Qed.
Theorem Yg6s:caught body.
Proof.
apply caught_decl,caught_decl,caught_seq;[reflexivity|].
apply caught_seq;[reflexivity|].
apply caught_read;[exact(Yb3 5(strlit "words_of")eq_refl)|].
apply caught_seq;[reflexivity|];apply caught_seq;[reflexivity|].
intros s t err M L E;exfalso;exact(Yf1Z s t err(proj1 M)E).
Qed.
End Caught.
End QbRC.
Module QbRD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaG QQo QbR4 QbRB QbRC QU QcB QQ Qae QJ Qaj QY QaV Qbs QaU QT Qao Qad Qb8y Qac.
Open Scope N_scope.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yg6t:=forall site x fin hp len v,reached(Yh guestFn_create_finish)entry YEU site ->reached YEU site(Yh guestFn_set_code)x ->Yn site hp ->Yf1e site x hp ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->lower<=clock fin ->reg x ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return v),fin) ->reg fin/\forall a,watch a ->memory fin a=memory x a.
Theorem Yg6u(last:state 64 F)child r:mapped entry ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->YF entry child ->YH child -> (forall v,r=Some(panSem.Return v) ->Yg6t) ->evaluate(Yh guestFn_create_finish,entry)=(r,last) ->Yah r ->lower<=clock last ->reg entry ->reg last/\forall a,watch a ->memory last a=memory entry a.
Proof.
intros M Owned Room Before Active ChildPlaced Publish Run Flow Time Init.
set(P:=fun s:state 64 F=>reg s/\forall a,watch a ->memory s a=memory entry a).
assert(P0:P entry)by(exact(conj Init(fun _ _=>eq_refl))).
assert(Heap:forall s,P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy).
{ intros s((G&_) &_);destruct G as(h&old&fresh&warm&Ptr&Al&Max&_);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I(R&W);split;[exact(Yhr s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as<-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h&Ptr&Al&Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Yg6n P child ChildPlaced Move Heap Transfer entry last ret M Active P0 Run)as(len&site&done_&Path&Narg&Small&_&_&At&Exec&Close).
apply Close.
destruct(Yg6T site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _(path_mapped _ _ _ _ M Path)Owned Room Before Narg Small ltac:(intros x fin hp v Step Code Len Range Ptr Addr Rx Ex;pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Path Step))as T;rewrite Run,Ex in T;cbn[snd]in T;exact(Publish ret eq_refl site x fin hp len v Path Step Ptr Addr Code Len Small Range ltac:(lia)Rx Ex))Exec I(proj1 At))as(R&W).
exact(conj R(fun a K=>eq_trans(W a K)(proj2 At a K))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(Yg6s P child ChildPlaced Move Heap Transfer entry last err M(conj P0 Active)Run).
Qed.
End Registration.
End QbRD.
Module Q8e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QU QQ QT QN Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbDo Qb4Z QcB Q6I QaP QmE Qau Qat Qjm Qb0 QdB Qel Qae QJ Qap Qaz Qao Qb2.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yg6v:=owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence) /\ exists child h account storage,Ya call(strlit "child")child/\YH child/\ Yfs call h child account storage/\Ybh call child msg/\ let write:=fun a=>YE3 account a \/YE3 storage a in YiA watch write/\ (forall hp parts records zones,YcW call hp dir parts records zones ->forall b len,YeK call hp dir parts records zones b len ->forall a,YC b len a ->~write a) /\ (forall hp ix,Yn call hp ->FLOOKUP(globals call)(Yag false)=Some(ValWord(Yq ix)) ->YaD call hp ix ->forall b len,YV ix b len ->forall a,YC b len a ->~write a).
Theorem Yg6w z rv:mapped call ->Yg6v ->evaluate(Yh guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->reg call ->reg z/\forall a,watch a ->memory z a=memory call a.
Proof.
intros M(Bs&Tx&Msg&ch&h&ac&sk&Ch&Fr&Access&Links&Watch&Directory&Index)Run(Tables&Catalog).
destruct(YaB YE(Yh guestFn_rollback_child_access)call)as(k&Work).
destruct(YfQj call z bs tx msg fence first owns ch h ac sk rv k M Ch Fr Access Links Tables Bs Tx Msg Run Work)as(_&Post&_&Write&hp&old&fresh&Layout&Cold).
split;[split;[exact Post|]|intros a W;apply Write;exact(Watch a W)].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yer6 call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp old fresh[ac;sk]M Catalog Layout Cold _ Dom Byte _ _).
- intro key;refine(YbN key _(YbK key 12)_ _ call z _(proj1 M)Run);vm_compute;reflexivity.
- intros ps rs zs D b len Piece a C;apply Write;exact(Directory hp ps rs zs D b len Piece a C).
- intros ix Name Ready b len S a C;apply Write;exact(Index hp ix(proj1 Layout)Name Ready b len S a C).
Qed.
End Rollback.
End Q8e.
Module Qwe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qdu Qbc Qab QJ.
Import QpN SiteTracker.
Import Parameters.
Import QRU QQ2 QbK QN QT ProtectedGlobal Qas Qbc Qab Qao.
Import Qb5d Q9P QaP Q9F Qb5e Qb5f QaM QcF Q2I QJ.
Import SiteTracker QsL QCJ.
Import lemmas.
Import QT QN Qao Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import QbK.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qbc Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import list.
Import alist.
Import QT QN QbK QfG QaH QJ Qa4 QaR Qab.
Import Qao FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF.
Import extra.
Import Qhw Qub QbK SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
  Definition parent_watch(parent prev a:word 64):=YOJ parent prev a \/exists i,List.In i[8;24;32;40;232;112] /\a=(parent+n2w i)%w.
Definition YNh {F}(fin z:state 64 F)parent prev:=(forall a,parent_watch parent prev a ->memory z a=memory fin a) /\empty_word z.
  End Qwe.
Module QbRE.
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
Import QaG QJ QN QT Qao Qaa Qb9 QQ ProtectedGlobal Qag QfP QdK QcF Qbc QdP QeX Qko QyK Qp8 Qd2 Qck SiteTracker Qcs QnA QaU.
Import panSem.
Import Qko Qrw QcV Qdu QG QpN.
Import QRU QQ2 Qzt QaU QaG QN QT QQ ProtectedGlobal Qas Qb9 Qp8 QnA Qbc Qab Qao.
Import Qb5d Q9P QaP Q9F Qb5e Qb5f QaM QfP Qag Qd2 QcF Q2I QJ.
Import SiteTracker QsL QCJ.
Import lemmas.
Import QT QN Qao QaG Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qaa.
Import Qb9 RunInvCont.
Import SiteEm QiP Qd2 PlacedSites Qr0 HandlerFam3 Quw Qag CoreSites2 Qp8 QrI QfP QaU QcV SiteTracker Qbc Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qcs.
Import alignment.
Import alist.
Import QG QT QN QQ QfG QaG QaH QJ Qa4 QaR Qab.
Import Qao Qaa FrameIterationWork.
Import QaZ Qex Qag Qcu QaU QjJ QcB Qbs Q2I QQ2 Qb9 Qcs Qp8 QnA QcF.
Import QdK.
Import extra.
Import QnA Qcs Qp8 SiteTracker.
Import QQ2 Qwe Qd2 Qub QrI.
Open Scope N_scope.
Definition Yg6x:list N:=[8;24;32;40;232;112].
Definition Yg6y(o c:N):bool:=forallb(fun w=>(w+8<=?o) ||(o+8*c<=?w))Yg6x.
  Fixpoint ev_stores_avoid(se:senv)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>ev_stores_avoid se a&&ev_stores_avoid se b|While _ b=>ev_stores_avoid se b|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid((key,sh)::se)b|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid(srem key se)b|Store dst value=>match Yj6 dst with|None=>true|Some offset=>match vsize se value with|Some count=>(w2n offset+8*count<=?280) &&Yg6y(w2n offset)count|None=>false end end|_=>true end.
Local Lemma Yg6z {F} p(s:state 64 F)q u se:ev_stores_avoid se p=true ->sok se s ->lchild p s q u ->exists se',ev_stores_avoid se' q=true/\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YFQ _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YGo(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YGo(p,dec_clock s)r u H2 ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(YdhR se s _ key Shape);intros x Apart.
rewrite Yhf by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YFQ se(set_locals(locals s)u)key sh val Shape H1).
Qed.
Local Lemma Yg70 {F} root(start s:state 64 F)se p:ev_stores_avoid se root=true ->sok se start ->lreach root start p s ->exists se',ev_stores_avoid se' p=true/\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(Yg6z a u b t se' Ok Exact Edge).
Qed.
Theorem Yg71 {F} root(start s:state 64 F)se dst value offset v:ev_stores_avoid se root=true ->sok se start ->lreach root start(Store dst value)s ->Yj6 dst=Some offset ->eval s value=Some v ->w2n offset+8*LENGTH(flatten v)<=280/\forall i,List.In i Yg6x ->i+8<=w2n offset \/w2n offset+8*LENGTH(flatten v)<=i.
Proof.
intros Check Shape At Offset Value.
destruct(Yg70 root start s se _ Check Shape At)as(se' &Test&Exact).
cbn[ev_stores_avoid]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(YdhK se' s value v count Exact Value Size).
apply andb_true_iff in Test as(Fit&Av);split;[apply N.leb_le;exact Fit|].
intros i I;unfold Yg6y in Av;pose proof(proj1(forallb_forall _ _)Av i I)as Ai.
apply orb_true_iff in Ai as[A|A];apply N.leb_le in A;[left|right];exact A.
Qed.
Lemma Yg72(ev:word 64)k i ws:YH ev ->k+8*N.of_nat(length ws)<=280 ->i<280 -> (i+8<=k \/k+8*N.of_nat(length ws)<=i) ->misses_words(ev+n2w i)%w(ev+n2w k)%w ws.
Proof.
intros R;destruct(YtQ ev R)as(Hi&Lo);revert k;induction ws as[|w ws IH];intros k Fit Small Out;[exact Logic.I|].
cbn[misses_words length]in*;split.
- intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq;try(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Step:(ev+n2w k+byte.bytes_in_word)%w=(ev+n2w(k+8))%w).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
rewrite Step;apply IH;lia.
Qed.
Local Opaque evaluate Yi.
Example helpers_watch_checked:forallb(fun f=>YeZ f&&Ynj f&&ev_stores_avoid(params f)(YoE f) &&checked_frame_control YetI(arithmetic_reader 5)(YoE f) &&globals_check(strlit "evm_empty")(routine_keeps_global(strlit "evm_empty")3)(YoE f))YetH=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg73(child prev parent a:word 64):YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->parent_watch parent prev a ->w2n child+280<=w2n a.
Proof.
intros(Lp&Hp&_)Gc Gp W;change(w2n parent+280<=2965299200)in Hp.
destruct W as[([(off&L& ->)|Hi] &_)|(i&I& ->)].
- rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- lia.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia);lia.
Qed.
  Theorem Yg74 {F}(fin x z:state 64 F)f args body ls rt r cur child parent prev:YdB YetH f=true ->mapped x ->YF x cur ->(cur=child \/cur=parent) ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->YNh fin x parent prev ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YNh fin z parent prev.
Proof.
intros Pick M Ev Which FrC FrP Gc Gp(W&Em)Enter Run Flow.
apply existsb_exists in Pick as(g&In&Same);apply bool_decide_spec in Same;subst g.
pose proof(proj1(forallb_forall _ _)helpers_watch_checked f In)as Static.
repeat rewrite andb_true_iff in Static.
destruct Static as((((Quiet&Active) &Avoid) &Checked) &EmptyK).
pose proof(YEW x f args body ls rt(proj1 M)Enter)as Name;rewrite<-Name in Avoid,Checked,EmptyK.
destruct(YcN x z f args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv& ->).
set(en:=set_locals ls(dec_clock x))in*.
split.
- intros a A;rewrite<-(W a A);change(memory z a=memory en a).
set(P:=fun u:state 64 F=>memory u a=memory en a).
refine(Y1c body en P(proj1 M)YetI(arithmetic_reader 5)_ _ body Checked en z _(lr0 _ _)Run Logic.I eq_refl).
+intros q u name actual p locals sh At Here Read(vs&Args&Look&Tick)t v Body Word.
pose proof(Ydb body en q u(proj1 M)At)as Cu;rewrite Cu in Look.
pose proof(Yb3 5 name Read vs p locals sh Look(set_locals locals(dec_clock u))t _ Cu Body)as Data.
exact(eq_trans(f_equal(fun d=>fst d a)Data)Word).
+intros q Good u t o At E End Word;destruct q;cbn[YetI]in Good;try discriminate Good.
destruct(Yj6 e)as[k|]eqn:Off in Good;[|discriminate Good].
destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&mem&Dst&Val&Write& ->)];[exact Word|].
refine(eq_trans _ Word);refine(YDA _ _ _ _ _ _ _ Write).
pose proof(proj1 active_writer_table)as Closed.
pose proof(YBv _ _ Closed _ _ _ _ _ _(proj1 M)Enter Active)as Keep.
pose proof(proj2(Yai _ _ Closed body en _ _(proj1 M)Keep(Yaa _ _ _ _ At)))as G.
rewrite(Yd9H u e k cur dst Off(eq_trans G Ev)Dst).
destruct(Yg71 body en u(params f)e e0 k val Avoid(QyK.entry_sok x f args body ls rt(proj1 M)Enter)At Off Val)as(Fit&Av).
rewrite LENGTH_length in Fit,Av.
destruct Which as[-> | ->].
*apply(YcMM child a(w2n k)(flatten val)FrC Fit);right;exact(Yg73 child prev parent a FrP Gc Gp A).
*destruct A as[Obs|(i&I& ->)].
-- apply(YcMM parent a(w2n k)(flatten val)FrP Fit);exact(Ydz6 parent prev a Gp(proj1 Obs)).
-- apply(Yg72 parent(w2n k)i(flatten val)FrP Fit);[destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia|exact(Av i I)].
- pose proof(globals_check_sound(strlit "evm_empty")_(YuO(strlit "evm_empty")3)body EmptyK en z _(proj1 M)Run)as Ge.
destruct Em as(w&Ew);exists w;rewrite Ge;exact Ew.
Qed.
End QbRE.
Module QbRF.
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
Import Qbw QJ QN QT Qao Qb9 QQ ProtectedGlobal QfP QdK QcF Qko SiteTracker QaU QAr.
Import panSem.
Import Qko Qdu QG QpN.
Import QRU QOP QQ2 QaU QN QT QQ ProtectedGlobal Qas Qb9 Qab Qao.
Import Qb5d Q9P QaP Q9F Qb5e Qb5f QaM QfP QcF Q2I QJ.
Import SiteTracker QsL QCJ.
Import lemmas.
Import QT QN Qao Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qb9 RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QfP QaU Qbw SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import alist.
Import QG QT QN QQ QfG QaH QJ Qa4 QaR Qab.
Import Qao FrameIterationWork.
Import Qex Qcu QaU QjJ QcB Qbs Q2I QQ2 Qb9 QcF QOP.
Import QdK.
Import extra.
Import QOP SiteTracker.
Import Qub.
Import Qwe QQ2 QAr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yg75 {F}(fin x z:state 64 F)f args body ls rt r parent prev:YetK f=true ->mapped x ->YNh fin x parent prev ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YNh fin z parent prev.
Proof.
intros R M(W&Em)Enter Run Flow.
assert(Release:exists key,Yb5q f key/\key<>strlit "evm_empty" /\YeZ f=true).
{ apply orb_true_iff in R as[R|R];apply bool_decide_spec in R;subst f.
- exists(strlit "scratch_ptr");split;[exact scratch_release_decl|split;[intro E;injection E as E;discriminate E|reflexivity]].
- exists(strlit "frame_mem_ptr");split;[exact frame_release_decl|split;[intro E;injection E as E;discriminate E|reflexivity]]. }
destruct Release as(key&Decl&Away&Quiet).
destruct(YcN x z f args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv& ->).
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Decl Look)as(mark& -> &Arg& ->).
destruct(Yb5o key(set_locals ls(dec_clock x))z mark rv Arg Run)as(G&Mem).
split.
- intros a A;rewrite Mem;exact(W a A).
- destruct Em as(w&Ew);exists w;rewrite G,FLOOKUP_UPDATE.
destruct(decide(key=strlit "evm_empty"))as[E|_];[contradiction|exact Ew].
Qed.
  Definition finish_rest f:=finish_allow f=true/\YdB YetH f<>true/\YetK f<>true/\f<>strlit "frame_exception".
End QbRF.
Module QbRG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa2 QbA Qbd QaP Qao QZ Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import QZ.
Import Qa2 RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 Qad SiteTracker Qam Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb Qv3 QpC CoreSites3 Qa1 QaD Qut QbA Qey Qcs QvG.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN QU Qa2 QbA Qbd QaP Qao QZ Qex QaH FrameIterationWork QJ Qab.
Import QpC SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw Qi7 CoreSites2 Qow CoreSites3 Qut Qbb.
Import QnA.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition Yg76(ev a:word 64):=forall k,144<=k ->k+8<=232 ->a<>(ev+n2w k)%w.
Lemma Yg77 {F} k ve(s t:state 64 F)r(ev a:word 64):evaluate(panLang.Store(YfH(strlit "ev")k)ve,s)=(r,t) ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->(forall v,eval s ve=Some v ->exists w,v=ValWord w) ->144<=k ->k+8<=232 ->YH ev ->Yg76 ev a -> (r=Some Error \/r=None) /\memory t a=memory s a/\locals t=locals s/\globals t=globals s/\code t=code s.
Proof.
intros E Ev Vw K1 K2 Fr Ha;destruct(store_step _ _ _ _ _ E)as[(-> & ->)|(-> &dst&v&m&D&V&M& ->)]; [split;[left;reflexivity|repeat split]|].
split;[right;reflexivity|].
rewrite(YdJ s _ ev k Ev)in D;injection D as<-.
destruct(Vw v V)as(w& ->).
cbn[memory set_memory locals globals code];repeat split;try reflexivity.
refine(YDA _ _ _ _ _ _ _ M);cbn;split;[exact(Ha k K1 K2)|exact Logic.I].
Qed.
  Theorem Yg78 {F}(s t:state 64 F)(ev rec nv rd cp hp ew:word 64)ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord nv) ->w2n nv+40<dimword 64 ->Yl s ev 144=panSem.Word rd ->Yl s ev 216=panSem.Word cp ->(w2n cp=0 \/w2n rd+w2n cp<=w2n rec) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->scratchStart<=w2n rec ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->YH ev ->w2n rec+104<=w2n ev ->evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,w2n rec<=w2n a ->Yg76 ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Nfit R144 R216 Old Hp Hpl Fl Emp Fr B E a Up Ha.
pose proof(w2n_lt rec)as Rlt.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
unfold Yh in E;cbn[guestFn_set_retdata body]in E.
destruct(YM6 _ _ _ _ _ E)as[E1|(m&E1&E2)].
-   apply YcIa in E1.
destruct(YM6 _ _ _ _ _ E1)as[Es|(m1&Es&E1')]; [destruct(Yg77 144 _ _ _ _ _ a Es Ev(Ydh2 _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yg77 144 _ _ _ _ _ a Es Ev(Ydh2 _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_&M1&_&G1&_).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(YM6 _ _ _ _ _ E1')as[Es2|(m2&Es2&E2')]; [destruct(Yg77 152 _ _ _ _ _ a Es2 Ev1(YXL _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yg77 152 _ _ _ _ _ a Es2 Ev1(YXL _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_&M2&_&G2&_).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(YM6 _ _ _ _ _ E2')as[Es3|(m3&Es3&E3')]; [destruct(Yg77 216 _ _ _ _ _ a Es3 Ev2(YXL _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yg77 216 _ _ _ _ _ a Es3 Ev2(YXL _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_&M3&_&_&_).
destruct(Ydh0 _ _ _ _ E3')as(Mt&_);rewrite Mt,M3,M2,M1;reflexivity.
- destruct(YdO2 _ _ _ _ E1)as(g1&G1& [(_&Ex)|(Z1& ->)]).
{ exfalso;destruct(seq_none _ _ _ _ Ex)as(x1&_&Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2&_&Ex2);destruct(seq_none _ _ _ _ Ex2)as(x3&_&Ex3);destruct(Ydh0 _ _ _ _ Ex3)as(_&N);exact(N eq_refl). }
assert(Nz:w2n nv<>0).
{ intro Z0;assert(Nv:nv=n2w 0)by(rewrite<-(n2w_w2n nv),Z0;reflexivity);subst nv.
cbn[eval]in G1;rewrite Ln in G1;cbn in G1;injection G1 as G1;subst g1;vm_compute in Z1;discriminate Z1. }
destruct(returned_decl _ _ _ _ _ _ _ E2)as(cv&u1&Ecv&E3& ->).
pose proof(ev_load _ ev 216 _ cp Ev Ecv R216)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(dv&u2&Edv&E4& ->).
assert(Ev1:FLOOKUP(globals(set_var(strlit "cap")(ValWord cp)s))(strlit "ev")=Some(ValWord ev))by exact Ev.
pose proof(ev_load _ ev 144 _ rd Ev1 Edv R144)as ->.
cbn[memory set_locals].
set(x2:=set_var(strlit "dst")(ValWord rd)(set_var(strlit "cap")(ValWord cp)s))in E4.
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nv))by(unfold x2;rewrite !Yua by discriminate;exact Ln).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cp))by(unfold x2;rewrite Yua by discriminate;exact(YoU _ _ _)).
assert(Ld2:FLOOKUP(locals x2)(strlit "dst")=Some(ValWord rd))by exact(YoU _ _ _).
assert(Ev2:FLOOKUP(globals x2)(strlit "ev")=Some(ValWord ev))by exact Ev.
assert(C2:code x2=Yi)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply YaE in E4;[|vm_compute;reflexivity];destruct E4 as(w&E5&E6).
assert(Inv:memory w a=memory s a/\code w=Yi/\FLOOKUP(globals w)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(locals w)(strlit "n")=Some(ValWord nv) /\exists d,FLOOKUP(locals w)(strlit "dst")=Some(ValWord d) /\w2n d+w2n nv<=w2n rec).
{ destruct(YdO2 _ _ _ _ E5)as(g2&G2& [(Nz2&Et)|(Z2& ->)]);rewrite(cmp_eval _ _ _ _ cp nv Lc2 Ln2)in G2;injection G2 as G2.
- destruct(seq_none _ _ _ _ Et)as(m1&Eac&Est).
destruct(Ydgz _ _ _ _ _ Eac)as(ba&lsa&rta&va&za&Ena&Eba& ->).
assert(Ar:extra.OPT_MMAP(eval x2)[Op asm.Add[Var Local(strlit "n");Const(n2w 8)]]=Some[ValWord(nv+n2w 8)%w]).
{ cbn[extra.OPT_MMAP eval];rewrite Ln2;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. }
destruct(YdMu x2 za _ ba lsa rta(nv+n2w 8)%w va C2 Ena Ar(ex_intro _ hp(conj Hp2 Hpl))Eba)as(pp& -> &Bd).
assert(Dal:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(Yoy x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>destruct(YdX en za(nv+n2w 8)%w(ValWord pp)(C2:code en=Yi)ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)as(hq&_&_&_&_&Mza&Gza)end.
rewrite wadd in Bd by(change(w2n(n2w 8:word 64))with 8;lia);change(w2n(n2w 8:word 64))with 8 in Bd.
set(m1:=set_var(strlit "dst")(ValWord pp)(set_locals(locals x2)za))in Est.
assert(Lm1:FLOOKUP(locals m1)(strlit "n")=Some(ValWord nv))by(unfold m1;rewrite Yua by discriminate;exact Ln2).
assert(Ldm:FLOOKUP(locals m1)(strlit "dst")=Some(ValWord pp))by exact(YoU _ _ _).
assert(Evm:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(unfold m1;cbn[globals set_var set_locals];rewrite Gza;exact Ev2).
assert(Mm1:memory m1=memory x2)by(unfold m1;cbn[memory set_var set_locals];exact Mza).
assert(Cm1:code m1=Yi)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Est)as(m2&Es1&Es2).
destruct(Yg77 144 _ _ _ _ _ a Es1 Evm(Ydh1 _ _ _ Ldm)ltac:(lia)ltac:(lia)Fr Ha)as(_&M2&L2&G2' &C2').
assert(Evm2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2';exact Evm).
destruct(Yg77 216 _ _ _ _ _ a Es2 Evm2(Ydh1 _ _ _ ltac:(rewrite L2;exact Lm1))ltac:(lia)ltac:(lia)Fr Ha)as(_&M3&L3&G3&C3).
split;[rewrite M3,M2,Mm1;reflexivity|].
split;[rewrite C3,C2';exact Cm1|].
split;[rewrite G3;exact Evm2|].
split;[rewrite L3,L2;exact Lm1|].
exists pp;split;[rewrite L3,L2;exact Ldm|change scratchStart with 2952790016 in*;lia].
- pose proof(YdO4 asm.Lower cp nv g2 G2 Z2)as Fq;cbn[asm.word_cmp]in Fq.
assert(Le:w2n nv<=w2n cp).
{ destruct(N.le_gt_cases(w2n nv)(w2n cp))as[L|Lt];[exact L|apply(proj2(WORD_LO cp nv))in Lt;rewrite Lt in Fq;discriminate Fq]. }
split;[reflexivity|split;[exact C2|split;[exact Ev2|split;[exact Ln2|exists rd;split;[exact Ld2|lia]]]]]. }
destruct Inv as(Mw&Cw&Evw&Lnw&d&Ldw&Bdw).
eapply YaE in E6;[|vm_compute;reflexivity];destruct E6 as(w2&Em&E7).
destruct(call_none _ _ _ _ Em)as(bm&lsm&rtm&vm&zm&Enm&Ebm& ->).
assert(Av:YdMr w[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")]a).
{ intros d0 s0 n0 A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1&_&A3).
cbn[eval]in A1,A3;rewrite Ldw in A1;rewrite Lnw in A3;injection A1 as<-;injection A3 as<-.
rewrite Dw in*;split;[lia|split;[lia|right;lia]]. }
pose proof(YdO5 w zm _ bm lsm rtm _ a Cw Enm Av Ebm)as Mz.
set(w2:=set_locals(locals w)zm)in E7.
assert(Pk:preserves_key(strlit "ev")7(strlit "memcpy")=true)by(vm_compute;reflexivity).
assert(Evw2:FLOOKUP(globals w2)(strlit "ev")=Some(ValWord ev)).
{ unfold w2;cbn[globals set_locals].
pose proof Enm as(vsm&_&Lkm&_);rewrite Cw in Lkm.
rewrite(YbK(strlit "ev")7(strlit "memcpy")Pk vsm _ _ _ Lkm(set_locals lsm(dec_clock w))zm _ Cw Ebm);exact Evw. }
assert(Lnw2:FLOOKUP(locals w2)(strlit "n")=Some(ValWord nv))by(unfold w2;cbn[locals set_locals];exact Lnw).
destruct(YM6 _ _ _ _ _ E7)as[Es|(m4&Es&Er)]; [destruct(Yg77 152 _ _ _ _ _ a Es Evw2(Ydh1 _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yg77 152 _ _ _ _ _ a Es Evw2(Ydh1 _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as(_&M4&_).
destruct(Ydh0 _ _ _ _ Er)as(Mt&_);rewrite Mt,M4;unfold w2;cbn[memory set_locals];rewrite Mz;exact Mw.
Qed.
  Theorem Yg79 {F}(x z:state 64 F)args p ls rt o(ev rec d src n:word 64):code x=Yi ->entry_call x(strlit "memcpy")args p ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->w2n n+32<dimword 64 ->w2n d+w2n n<=dimword 64 ->evaluate(p,set_locals ls(dec_clock x))=(o,z) ->forall a,w2n d+w2n n<=w2n a ->memory z a=memory x a.
Proof.
intros C En A Nb Db Run a Up.
assert(Av:YdMr x args a).
{ intros d' src' n' A';rewrite A in A';injection A' as<- <- <-;split;[exact Nb|split;[exact Db|right;lia]]. }
exact(YhE p(set_locals ls(dec_clock x))a C(YdMs x args p ls rt a C En Av)(p,set_locals ls(dec_clock x))(reached_root _ _)(QbA.checked_callee _ _ _ _ _ _ C En)o z Run).
Qed.
End QbRG.
Module QbRH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QbK.
Import QaU QmL QdM.
Import QeU Quw PlacedSites.
Import QgP Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import QZ Qeg.
Import Classical.
Import Qlp QbL Qkm Qo3.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qg7.
Import Qau QDN.
Import Qit QSM QaT QjN QCF QRz.
Import Qko Qdu QpN QRU Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import QmL QdM.
Import QgP RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QbK QZ QfG QaH QJ Qa4 QaR Qab.
Import Qao FrameIterationWork QeU.
Import Qex Qcu QaU QjJ QcB Qbs Q2I QQ2 QcF.
Import QbK SiteTracker.
Import Qub QQ2.
Import Qwe QmL QgP QeU QdM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Example push_empty_checked:globals_check(strlit "evm_empty")(routine_keeps_global(strlit "evm_empty")6)(Yh guestFn_stack_push)=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma Yg7A {F}(fin x z:state 64 F)args body ls rt r cur base sp cap parent prev:mapped x ->YH cur ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord cur) ->Yl x cur 8=panSem.Word base ->Yl x cur 16=panSem.Word sp ->Yl x cur 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n sp+32<dimword 64 -> (forall a,parent_watch parent prev a ->YmA(w2n base+32*w2n sp)32 a/\a<>(cur+n2w 16)%w) ->YNh fin x parent prev ->QJ.entry_call x(strlit "stack_push")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YNh fin z parent prev.
Proof.
intros M Fr Ev Base Sp Cap Room Lim Fit Sep(W&Em)Enter Run Flow.
destruct(YEj x args body ls rt(proj1 M)Enter)as(-> &Width).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(globals_check_sound _ _(YuO _ 6)_ push_empty_checked en z _(proj1 M)Run)as Ge.
assert(Ez:empty_word z)by(destruct Em as(w&Ew);exists w;rewrite Ge;exact Ew).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- split;[|exact Ez];intros a A;destruct(Sep a A)as(O&N16);rewrite<-(W a A).
exact(Y0z en z cur base cap sp rv M Fr Ev Base Sp Cap Room Lim Fit Width Run a O N16).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YRt en z cur sp cap exn M Fr Ev Sp Cap ltac:(lia)Lim Run)as(_&_&Eq).
split;[|exact Ez];intros a A;rewrite<-(W a A);now rewrite(f_equal fst Eq:memory z=memory en).
Qed.
End QbRH.
Module Qw2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa2 QaP Qao Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ Qaa QbK.
Import Qa2 RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QaU SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN Qa2 QaP Qao Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import QpC SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw Qi7 CoreSites2 Qow CoreSites3 Qbb QaU.
Import asm.
Import Qko QkC.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN Qa2 QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QbK.
Import QaU.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import QZ Qeg Qa2.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qv8 Qo7 QDD Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qg7.
Import Qau QDN.
Import Qit QSM QaT QjN QCF QRz.
Import Qko Qdu QpN.
Import QRU ProtectedGlobal Qas.
Import Qb5d Q9P QaP Q9F Qb5e Qb5f QaM.
Import SiteTracker QsL QCJ.
Import QG QT QN QQ QbK QZ QfG QaH QJ Qa4 QaR Qab.
Import Qao Qaa FrameIterationWork.
Import QaZ Qex Qcu QaU QjJ QcB Qbs Q2I QQ2 QcF.
Import QbK SiteTracker.
Import Qub QQ2 QT QN QZ Qao QaZ QQ Qbb Qa2 QbZ QuX QFg.
Import QbRG Qwe QUm QbEg Qq0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Example retdata_empty_checked:preserves_key(strlit "evm_empty")12(strlit "set_retdata")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg7B(parent prev a:word 64):YH parent ->w2n prev+104<=w2n parent ->parent_watch parent prev a ->w2n prev<=w2n a/\Yg76 parent a.
Proof.
intros(Lp&Hp&_)Gp W;change(w2n parent+280<=2965299200)in Hp.
destruct W as[([(off&L& ->)|Hi] &_)|(i&I& ->)].
- assert(Po:w2n(prev+n2w off)%w=w2n prev+off)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[lia|intros k K1 K2 E;apply(f_equal(@w2n 64))in E;rewrite Po,Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia].
- split;[lia|intros k K1 K2 E;subst a;rewrite Yo in Hi by(change(dimword 64)with 18446744073709551616;lia);lia].
- assert(Pi:w2n(parent+n2w i)%w=w2n parent+i)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia);reflexivity).
split;[rewrite Pi;lia|intros k K1 K2 E;apply(f_equal(@w2n 64))in E;rewrite Pi,Yo in E by(change(dimword 64)with 18446744073709551616;lia);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia].
Qed.
  Lemma Yg7C {F}(fin x z:state 64 F)args body ls rt r parent prev rd cp hp:mapped x ->YH parent ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord parent) ->Yl x parent 144=panSem.Word rd ->Yl x parent 216=panSem.Word cp ->(w2n cp=0 \/w2n rd+w2n cp<=w2n prev) ->FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->YNh fin x parent prev ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YNh fin z parent prev.
Proof.
intros M Fr Gp Low Ev R144 R216 Old Hp Hpl(W& (ew&Emp))Enter Run Flow.
pose proof Enter as(vs&_&Lk&_);rewrite(proj1 M)in Lk.
pose proof(YbK(strlit "evm_empty")12(strlit "set_retdata")retdata_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
destruct(YfVB x args body ls rt(proj1 M)Enter)as(p&nv&_& -> &Ln).
set(en:=set_locals ls(dec_clock x))in*.
assert(Ez:empty_word z)by(exists ew;rewrite Ge;exact Emp).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- pose proof(Ydf4 en z nv rv M Ln Run)as Lb.
assert(He:heapEnd<=4611686018427387904)by(apply N.leb_le;vm_compute;reflexivity).
assert(Nfit:w2n nv+40<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split;[|exact Ez];intros a A;rewrite<-(W a A).
destruct(Yg7B parent prev a Fr Gp A)as(Up&Off).
exact(Yg78 en z parent prev nv rd cp hp ew rv(proj1 M)Ev Ln Nfit R144 R216 Old Hp Hpl Low Emp Fr Gp Run a Up Off).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yk6 _(YkF 4)(Yh guestFn_set_retdata)ltac:(vm_compute;reflexivity)en z _(proj1 M)Run).
Qed.
End Qw2.
Module Qjp.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ Qa4 FrameIterationWork Qbq Qcu Qoz Qkt Qab QT QaX QaH QZ QaR.
Import alignment.
Import Qao Qgv Qvy QbW Qc5.
Import lemmas.
Import Qej QCf Quv QDb Qa3 Qbz.
Import QT QaP Qao QZ Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import QZ Qej Qa6 QDC Qub QbW Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QaR Qa4.
Import SourceSemantics.
Import QDb QCf Quv.
Import panSem.
Import Quv QCf Qbz QcQ Qej Qao QZ Qa3 Qab QT QdL.
Import asm.
Import Qqo.
Import Qmk.
Import Qj4 QfR.
Import QsL QE6 Qtb Qcu.
Import QP8 Qej.
Import FrameIterationWork.
Import QzF.
Import Qa3 Qoa QJ Qau Qa8 QLu QaM QIL QCI.
Import QDb QbE Qc5 QG5.
Import Q4M QT QZ Qa6 Qao.
Import QcQ ProtectedGlobal Qab.
Import QPr QD7.
Import ffi.
Import Qzk QvO.
Import ProtectedGlobal.
Import Qc5 QPr QnJ QD7.
Import QDC Qwi Qbz Qa3 Qkt Qa4 Qgz Qub.
Import QT Qao QZ Qex QaH FrameIterationWork QJ Qab.
Import QcQ RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import list.
Import alist.
Import QpC SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw Qi7 CoreSites2 Qow CoreSites3 Qbb.
Import Qko QkC.
Import Base.
Import QT QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qej Quw PlacedSites.
Import QcQ Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC Qc5 QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import QZ Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qv8 Qo7 QDD Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qg7.
Import Qau.
Import Qit QSM QaT QjN QCF QRz.
Import Qko Qdu QpN.
Import QRU Qzt ProtectedGlobal Qas.
Import Qb5d Q9P QaP Q9F Qb5e Qb5f QaM.
Import SiteTracker QsL QCJ.
Import QT QZ QfG QaH QJ Qa4 QaR Qab.
Import Qao FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF.
Import SiteTracker.
Import Qub QQ2 QT QZ Qao Qbb QbZ QuX QFg Qwe Q1q QcI QbW Qw2 QcQ Quv QCf.
Open Scope N_scope.
  Lemma Yg7D {F}(s:state 64 F)root stack child rec tail:nested_frames root stack((child,rec)::tail) ->spill_chain s child rec((child,rec)::tail) ->parked_banks(memory s)tail=true ->Yl s rec 16<>Word(n2w 0) ->exists parent prev kind msg rest,tail=(parent,prev)::rest/\Yjk s rec parent prev kind msg/\ kind<>n2w 0/\ YH child/\w2n rec+104<=w2n child/\ w2n child+280<=w2n prev/\YH parent/\w2n prev+104<=w2n parent/\YfE1(memory s)parent prev rest=true.
Proof.
intros N Chain Park K;inversion Chain as[ev0 rec0 Z|ev0 rec0 parent prev kind msg tail0 Nk Link Up];subst;[contradiction|].
destruct(spill_head s parent prev tail Up)as(rest& ->).
inversion N as[|root0 stack0 parent0 prev0 tail2 child0 rec1 Np Fc Gap Ord];subst.
destruct(YfSJ root stack0 parent prev rest Np)as(Fp&Op).
apply andb_true_iff in Park as[P _];exists parent,prev,kind,msg,rest;auto 12.
Qed.
Theorem Yg7E {F}(x:state 64 F)child rec tail root stack fp:YaC x child rec ->nested_frames root stack((child,rec)::tail) ->spill_chain x child rec((child,rec)::tail) ->parked_banks(memory x)tail=true ->FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->parked_buffers(memory x)fp((child,rec)::tail)=true ->Yl x rec 16<>Word(n2w 0) ->exists parent prev rest(base sp cap:word 64),tail=(parent,prev)::rest/\ (forall a,parent_watch parent prev a ->Yeq(w2n a)(globals x)) /\ FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\ memory x rec=Word parent/\Yl x rec 8=panSem.Word prev/\Yl x rec 0=panSem.Word parent/\ YH child/\YH parent/\w2n child+280<=w2n prev/\w2n prev+104<=w2n parent/\scratchStart<=w2n prev/\ Yg8 x parent/\ Yl x parent 8=panSem.Word base/\Yl x parent 16=panSem.Word sp/\Yl x parent 232=panSem.Word cap/\ w2n sp<w2n cap/\w2n cap<=1024/\w2n base+32*w2n cap<=w2n parent/\(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) /\ Yae x parent/\w2n fp<=w2n prev/\scratchStart<=w2n rec/\w2n rec+104<=scratchEnd.
Proof.
intros((Act&Cur&Emp&Pl) &Bank&Rec)N Chain Park Fm Buf K.
destruct(Yg7D x root stack child rec tail N Chain Park K)as(parent&prev&kind&msg&rest& -> &Link&Nk&Fc&Ord&Gap&Fp&Gp&Pk).
assert(Le:w2n child<=w2n parent)by lia.
pose proof(proj1(YfSK x x child parent prev rest Pl Le Pk(fun _ _=>eq_refl)(fun _ _=>eq_refl)))as PlP.
pose proof Pk as Pk';unfold YfE1 in Pk';apply Bool.andb_true_iff in Pk' as[PkS _].
destruct(proj1(YcNo x parent prev rest)PkS)as[(base&sp&cap&B&S&C&_&Stop&End)Fit].
unfold Yi5,Ybn in Fit;rewrite S,C in Fit.
pose proof(YfzF x fp child rec parent prev rest Fm Buf)as PB.
destruct Pl as(b0&s0&c0&fp0&top&_&_&_&_&_&_&_&T&F0&Lo&Fo&Hi).
rewrite Fm in F0;injection F0 as<-.
destruct Rec as(ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi1&_).
assert(E1:rec1=rec)by(rewrite Cur in Cur1;injection Cur1 as ->;reflexivity);subst rec1.
pose proof Fc as(FcL&FcH&_).
exists parent,prev,rest,base,sp,cap;split;[reflexivity|].
split.
{ intros a A;pose proof(proj1(Yg7B parent prev a Fp Gp A))as Up.
exists fp,top;split;[exact Fm|split;[exact T|lia]]. }
split;[exact Act|split;[exact Cur|]].
split;[exact(proj1 Link)|split;[exact(proj1(proj2 Link))|split;[unfold Yl;rewrite(proj1 WORD_ADD_0);exact(proj1 Link)|]]].
split;[exact Fc|].
split;[exact Fp|split;[exact Gap|split;[exact Gp|split;[lia|]]]].
split;[exact PlP|split;[exact B|split;[exact S|split;[exact C|]]]].
split;[lia|split;[lia|split;[exact Stop|split;[exact End|]]]].
split;[exact PB|split;[lia|split;[exact Rlo|lia]]].
Qed.
End Qjp.
Module QbRI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QPP QTK SiteTracker QFg QeL QsL QjD QuO QzF Qmo QC5 QZ Qao QaG Qaq Qej QQ Qae QN QT QJ Qac Qab.
Import QSi Q4t QtH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yg7F {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->Yg8 e parent ->Yl e parent 144=panSem.Word rd ->Yl e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yn e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yeo ds ->memory ds=memory e ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yeo ds ->memory ds=memory e ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yeo ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/YF u parent/\Yl u parent 16=Yl e parent 16.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(Yfs6 e u q args Site Here)as[Creation|(ds&Pds&Mem&EvF&Keys&Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Yg8 ds parent)by(apply(Yfs7 e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(R144d:Yl ds parent 144=panSem.Word rd)by(unfold Yl;rewrite Mem;exact R144).
assert(R216d:Yl ds parent 216=panSem.Word cp)by(unfold Yl;rewrite Mem;exact R216).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&Ea&Ex)].
- assert(Acc:evaluate(YoR,a)=(None,c)).
{ unfold YoR;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yn ds hp)by(unfold Yn;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YfS5 ds a c u parent prev rd cp hp ew Ms Evds Fr R144d R216d Old Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea)Acc Ex)as(W&K).
split;[exact(YJj _ _ _ K Evds)|unfold Yl;rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity].
- destruct(Merge ds a Pds Mem Ea)as(Pa&hp' &Hp' &Hpl').
destruct(YfS6 ds a u parent prev rd cp hp' ew Ms Evds Fr R144d R216d Old Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W&K).
split;[exact(YJj _ _ _ K Evds)|unfold Yl;rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity].
Qed.
Theorem Yg7G {F}(e u:state 64 F)q args(rec parent prev ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall sn mid,lreach(Yh guestFn_finish_child)e YcE sn ->Yj sn=Yj e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrW mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl e parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yeo ds ->evaluate(Yiw,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yeo ds ->evaluate(Ydm,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yeo ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->YF u parent/\Yl u parent 16=Yl e parent 16.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(Yg6A e u q args Site Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8&Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid&Room& (hp&Hp&Hpl) &Hmid).
set(x:=set_var(strlit "empty")v ds)in*.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YF x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:Yg8 x parent)by(apply(Yfs7 mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:YrW x parent prev)by exact(YfSF mid x parent prev Memx Room).
assert(Csn:code sn=Yi)by(change(code(Yj sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Yg6H sn mid None Csn F4);change(FLOOKUP(globals(Yj sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yn x hp)by(unfold Yn;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&y&cargs&body&ls&rt&val&z&Ea&Ey&En&Run& ->)].
- assert(Acc:evaluate(YoR,a)=(None,c)).
{ unfold YoR;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YfSB x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea)Acc Ex)as(W&K).
split;[exact(YJj _ _ _ K Evx)|unfold Yl;rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid].
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys Ydm _ _ _(proj1 Mx)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YI _ _ _ _ Ea Mx)as Ma.
destruct(Yg6E a y parent ew(proj1 Ma)(YJj _ _ _ Ka Evx)Fr(YfS4 _ _ _ Ka Empx)Ey)as(Wy&Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(Yg6D y z cargs body ls rt val Cy En Run)as(Mz&Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:YfRi x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(YfRo _ _ _ _(YfRm _ _ _ Pa)Wy a0 H0). }
assert(K:YOz x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(YfS3 _ _ _ Ka Ky k I). }
split;[exact(YJj _ _ _ K Evx)|unfold Yl;rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid].
Qed.
Theorem Yg7H {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->Yg8 e parent ->Yl e parent 144=panSem.Word rd ->Yl e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yn e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yeo ds ->memory ds=memory e ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yeo ds ->memory ds=memory e ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)e YcE sn ->Yj sn=Yj e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrW mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl e parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yeo ds ->evaluate(Yiw,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yeo ds ->evaluate(Ydm,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->YF u parent/\Yl u parent 16=Yl e parent 16.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(Yg7F e u q args rec parent prev rd cp hp ew M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here)as[Kind|Done];[|exact Done].
pose proof(proj1 M)as _;exact(Yg7G e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End QbRI.
Module QbRJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qaa QZ QaG Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QaU QdM.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import QZ Qeg.
Import Classical.
Import QbL Qkm Qo3.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qg7.
Import Qau QDN.
Import Qit QSM QaT QjN QCF QRz.
Import Qko Qdu QpN QRU Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import QdM.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QZ QfG QaG QaH QJ Qa4 QaR Qab.
Import Qao Qaa FrameIterationWork.
Import QaZ Qex Qcu QaU QjJ QcB Qbs Q2I QQ2 QcF.
Import SiteTracker.
Import Qub QQ2.
Import QbRH Qwe QdM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yg7I {F}(fin x z:state 64 F)args body ls rt r parent prev base sp cap:mapped x ->YH parent ->w2n prev+104<=w2n parent ->Yl fin parent 8=panSem.Word base ->Yl fin parent 16=panSem.Word sp ->Yl fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) ->YF x parent ->Yl x parent 16=Yl fin parent 16 ->YNh fin x parent prev ->QJ.entry_call x(strlit "stack_push")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YNh fin z parent prev.
Proof.
intros M Fr Gp B0 S0 C0 Room Lim Below Side Act H16 Wk Enter Run Flow.
pose proof Fr as(Lp&Hp&_);change(w2n parent+280<=2965299200)in Hp.
assert(Cell:forall i,List.In i[8;24;32;40;232;112] ->Yl x parent i=Yl fin parent i).
{ intros i I;unfold Yl;exact(proj1 Wk _(or_intror(ex_intro _ i(conj I eq_refl)))). }
assert(Bx:Yl x parent 8=panSem.Word base)by(rewrite(Cell 8)by(cbn;tauto);exact B0).
assert(Cx:Yl x parent 232=panSem.Word cap)by(rewrite(Cell 232)by(cbn;tauto);exact C0).
assert(Sx:Yl x parent 16=panSem.Word sp)by(rewrite H16;exact S0).
refine(Yg7A fin x z args body ls rt r parent base sp cap parent prev M Fr Act Bx Sx Cx Room Lim _ _ Wk Enter Run Flow).
- change(dimword 64)with 18446744073709551616;lia.
- intros a A.
assert(P16:w2n(parent+n2w 16)%w=w2n parent+16)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct A as[([(off&L& ->)|Hi] &_)|(i&I& ->)].
+assert(Po:w2n(prev+n2w off)%w=w2n prev+off)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[unfold YmA;rewrite Po;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite Po,P16 in E;lia].
+split;[unfold YmA;right;lia|intro E;subst a;rewrite P16 in Hi;lia].
+assert(Pi:w2n(parent+n2w i)%w=w2n parent+i)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia);reflexivity).
split;[unfold YmA;rewrite Pi;right;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite Pi,P16 in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia].
Qed.
End QbRJ.
Module QbRK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa2 QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qa2 RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QaU SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN Qa2 QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import QpC SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw Qi7 CoreSites2 Qow CoreSites3 Qbb QaU.
Import asm.
Import Qko QkC.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN Qa2 QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QaU.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qym QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg Qa2.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qv8 Qo7 QDD Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qg7.
Import Qau QDN.
Import Qit QSM QaT QjN QCF QRz.
Import Qko Qdu QpN.
Import QRU ProtectedGlobal Qas.
Import Qb5d Q9P QaP Q9F Qb5e Qb5f QaM.
Import SiteTracker QsL QCJ.
Import QG QT QN QQ QfG QaH QJ Qa4 QaR Qab.
Import Qao FrameIterationWork.
Import Qex Qcu QaU QjJ QcB Qbs Q2I QQ2 QcF.
Import Qub QQ2 QT QN Qao QQ Qa2 QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 QaU SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import Qym QIB LinDom LinRel.
Import Qw2 QbRG Qwe QEw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yg7J {F}(x:state 64 F)args p ls rt:code x=Yi ->QJ.entry_call x(strlit "memcpy")args p ls rt ->exists d src n,extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n].
Proof.
intros C(vs&Args&Look&_);rewrite C in Look.
assert(D:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite D in Look;destruct(_&&_)%bool eqn:A in Look;[|discriminate Look].
apply Bool.andb_true_iff in A as[_ Shape];apply bool_decide_spec in Shape.
inversion Shape as[|p1 v1 ps1 vs1 E1 T1];subst.
inversion T1 as[|p2 v2 ps2 vs2 E2 T2];subst.
inversion T2 as[|p3 v3 ps3 vs3 E3 T3];subst.
inversion T3;subst.
destruct(YeQP v1(eq_sym E1))as(d& ->);destruct(YeQP v2(eq_sym E2))as(src& ->);destruct(YeQP v3(eq_sym E3))as(n& ->).
exists d,src,n;exact Args.
Qed.
Example memcpy_empty_checked:preserves_key(strlit "evm_empty")12(strlit "memcpy")=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma Yg7K {F}(fin x z:state 64 F)args body ls rt r parent prev:mapped x ->YH parent ->w2n prev+104<=w2n parent -> (forall d src n,extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->w2n d+w2n n<=w2n prev/\w2n n+32<dimword 64/\w2n d+w2n n<=dimword 64) ->YNh fin x parent prev ->QJ.entry_call x(strlit "memcpy")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YNh fin z parent prev.
Proof.
intros M Fr Gp Site(W& (ew&Emp))Enter Run Flow.
pose proof Enter as(vs&_&Lk&_);rewrite(proj1 M)in Lk.
pose proof(YbK(strlit "evm_empty")12(strlit "memcpy")memcpy_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
destruct(Yg7J x args body ls rt(proj1 M)Enter)as(d&src&n&Av).
destruct(Site d src n Av)as(B&Nb&Db).
split;[|exists ew;rewrite Ge;exact Emp].
intros a A;rewrite<-(W a A).
apply(Yg79 x z args body ls rt r prev prev d src n(proj1 M)Enter Av Nb Db Run a).
pose proof(proj1(Yg7B parent prev a Fr Gp A))as Up;lia.
Qed.
End QbRK.
Module QbRL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QPP QsL Qyh Qta QaG Qaa Qao Qbm QZ SiteTracker QbQz QJ QQ QT QN Qaq Qac Qbu Qcl Qc2 QuO QzF Qag ProtectedGlobal Qck.
Import QaP.
Import QJ3 QbE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yg7L {F}(en u:state 64 F)q args(rec parent prev fp:word 64):mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->memory en rec=panSem.Word parent ->YH parent ->let base:=Y8(memory en)parent 24 in let off:=Y8(memory en)rec 72 in let size:=Y8(memory en)rec 80 in(0<w2n size ->scratchStart<=w2n base/\ w2n base+w2n off<dimword 64) ->holds(suspended_output parent rec)(memory en) ->Yae en parent ->FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev ->w2n prev+104<=w2n parent -> (forall ds arm s len,lreach(Yh guestFn_finish_child)en Yeo ds ->memory ds=memory en ->YF ds parent -> (arm=Ykj \/arm=YlU) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)en Ytj s ->eval s(YlD 128)=Some(ValWord len) ->0<w2n len ->0<w2n size ->Yl s parent 24=Yl ds parent 24) ->lreach(Yh guestFn_finish_child)en q u ->YN q(strlit "memcpy")args ->forall d src n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord src;ValWord n] ->w2n d+w2n n<=w2n prev/\w2n n+32<dimword 64/\w2n d+w2n n<=dimword 64.
Proof.
intros M Cur Parent Fr base off size Fits Sus Buf Fpe FpP Gp Keep Site Here d src n Av.
destruct(Yfs1 en u q args Site Here)as(ds&arm&s&Dispatch&Mem&Active&Which&Run&Scope&Copy).
assert(Word:Yl en rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Parent).
pose proof(Active rec parent Cur Word)as Ev.
destruct(Yg5y en s rec off size Cur(Ybt _ _ _) (Ybt _ _ _)Scope)as(Off&Size).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Scope))as Ms.
destruct(Yfrv s u q args size(proj1 Ms)Size Copy Here d src n Av)as(len&Len&Min&Pos&Dst).
assert(Sz:0<w2n size)by lia;assert(Ln:0<w2n len)by lia.
pose proof(Keep ds arm s len Dispatch Mem Ev Which Run Scope Len Ln Sz)as Same.
assert(Es:YF s parent).
{ assert(K:keeps_key(strlit "ev")Ynj arm=true)by(destruct Which as[->| ->];vm_compute;reflexivity).
unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(arm,ds) (Ydb _ _ _ _(proj1 M)Dispatch)K None s Run);exact Ev. }
assert(Cell:Yl s parent 24=panSem.Word base).
{ rewrite Same;unfold Yl;rewrite Mem;apply(Ybt en parent 24). }
pose proof(Ye4 s parent 24 base Es(Ycn s parent 24 Ms Fr ltac:(lia)eq_refl)Cell)as Base.
rewrite(Dst base off Base Off);destruct(Fits Sz)as(Low&Fit).
destruct Sus as(_&_& [Z|Win]);[exfalso;unfold size in Sz;rewrite Z in Sz;cbn in Sz;lia|].
unfold Yae in Buf;cbv zeta in Buf;destruct Buf as(fp' &Fp' &Lo&Lc&Bc).
rewrite Fpe in Fp';injection Fp' as<-.
assert(Dw:w2n(base+off)%w=w2n base+w2n off)by(rewrite<-(n2w_w2n off)at 1;rewrite(Yo base(w2n off)Fit);reflexivity).
change(w2n(Y8(memory en)rec 72)+w2n(Y8(memory en)rec 80)<=w2n(Y8(memory en)parent 32))in Win.
assert(Nl:w2n n<=w2n size)by(rewrite Min;apply N.le_min_l).
pose proof(w2n_lt fp)as Fl;pose proof(w2n_lt prev)as Pl.
rewrite Dw;change(dimword 64)with 18446744073709551616 in*.
unfold base,off,size in*.
pose proof Fr as(_&Hp&_);change(w2n parent+280<=2965299200)in Hp.
repeat split;lia.
Qed.
End QbRL.
Module QbRM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbu QsL QuO QzF QC5 Qau.
Import QT QN Qao QaG Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QaU SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import list.
Import alist.
Import QT QN QaP Qao QaG Qex QaH FrameIterationWork QJ Qab.
Import QpC SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw Qi7 CoreSites2 Qow CoreSites3 Qbb QaU.
Import asm.
Import Qko QkC.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import QaG Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import QaU.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa Qcl.
Import QCC Qj0 LowCells QJK.
Import Qbu QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qv8 Qo7 QDD Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qg7.
Import Qau QDN.
Import Qit QSM QaT QjN QCF QRz.
Import Qko Qdu QpN.
Import QRU ProtectedGlobal Qas.
Import Qb5d Q9P QaP Qbu Q9F Qb5e Qb5f QaM.
Import SiteTracker QsL QCJ.
Import QG QT QN QQ QfG QaG QaH QJ Qa4 QaR Qab.
Import Qao FrameIterationWork.
Import Qex Qcu QaU QjJ QcB Qbs Qae Q2I QQ2 QcF.
Import SiteTracker.
Import Qub QQ2 QT QN Qao QaG QQ Qbb QbZ QuX QFg.
Import QtH Qw2 Qwe Qcl Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yg7M {F}(ds a c:state 64 F)(parent prev hp ew:word 64):mapped ds ->YF ds parent ->YH parent ->YrW ds parent prev ->Yn ds hp ->FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew) ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent ->evaluate(YoR,a)=(None,c) ->mapped c/\YF c parent/\YrW c parent prev/\Yn c hp/\FLOOKUP(globals c)(strlit "evm_empty")=Some(ValWord ew).
Proof.
intros M Ev Fr Room Hp Emp Roll Pa Acc.
pose proof(YI _ _ _ _ Roll M)as Ma;pose proof(YI _ _ _ _ Acc Ma)as Mc.
pose proof(pre_keys Yiw _ _ _(proj1 M)ltac:(cbn;tauto)Roll)as Ka.
pose proof(pre_keys YoR _ _ _(proj1 Ma)ltac:(cbn;tauto)Acc)as Kc.
pose proof(YfRq a c parent None(proj1 Ma)(YJj _ _ _ Ka Ev)Fr Acc)as Pc.
pose proof(YfRn _ _ _ _ Pa Pc)as Pac.
split;[exact Mc|split;[exact(YJj _ _ _(YfS3 _ _ _ Ka Kc)Ev)|split;[exact(YfRu _ _ _ _ Pac Room)|split]]].
- unfold Yn;rewrite(YfS2 YoR _ _ _(proj1 Ma)(or_intror eq_refl)Acc),(YfS2 Yiw _ _ _(proj1 M)(or_introl eq_refl)Roll);exact Hp.
- exact(YfS4 _ _ _(YfS3 _ _ _ Ka Kc)Emp).
Qed.
  Lemma Yg7N {F}(fin x z:state 64 F)args body ls rt r parent prev hp:mapped x ->YH parent ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord parent) ->YrW x parent prev ->Yn x hp ->w2n hp<=scratchStart ->YNh fin x parent prev ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YNh fin z parent prev.
Proof.
intros M Fr Gp Low Ev Room Hp Hpl Wk Enter Run Flow.
destruct Room as[Z|(rd&cp&A&B&C)].
- exact(Yg7C fin x z args body ls rt r parent prev(Y8(memory x)parent 144)(n2w 0)hp M Fr Gp Low Ev(Ybt _ _ _)Z(or_introl eq_refl)Hp Hpl Wk Enter Run Flow).
- exact(Yg7C fin x z args body ls rt r parent prev rd cp hp M Fr Gp Low Ev A B(or_intror C)Hp Hpl Wk Enter Run Flow).
Qed.
End QbRM.
Module QbRN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa2 QaP Qao Qaa Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qaa QbK.
Import Qa2 RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QaU SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qey QvG.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN Qa2 QaP Qao Qaa Qex QaH FrameIterationWork QJ Qab.
Import QpC SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw Qi7 CoreSites2 Qow CoreSites3 Qbb QaU.
Import QnA.
Import asm.
Import Qko QkC.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN Qa2 QaP Qao.
Import Qaa Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QbK.
Import QaU.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qey QvG QnA Qc7 QG QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qey Qj0.
Import Qeg Qa2.
Import Classical.
Import QbL Qkm QeL Qey Qo3.
Import Qv8 Qo7 QDD Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qg7.
Import Qau QDN.
Import Qit QSM QaT QjN QCF QRz.
Import Qko Qdu QpN.
Import QRU ProtectedGlobal Qas.
Import Qb5d Q9P QaP Q9F Qb5e Qb5f QaM.
Import SiteTracker QsL QCJ.
Import QG QT QN QQ QbK QfG QaH QJ Qa4 QaR Qab.
Import Qao Qaa FrameIterationWork.
Import Qex Qcu QaU QjJ QcB Qbs Q2I QQ2 QnA QcF.
Import QbK SiteTracker.
Import Qub QQ2 QT QN Qao QQ Qbb Qa2 QbZ QuX QFg QnA.
Import Qw2 QbRG QbRE Qwe QbEg Qq0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yg7O {F}(s t:state 64 F)(ev ew:word 64)ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord(n2w 0)) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->YH ev ->evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,Yg76 ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Emp Fr E a Ha.
unfold Yh in E;cbn[guestFn_set_retdata body]in E.
destruct(YM6 _ _ _ _ _ E)as[E1|(m&E1&E2)].
- apply YcIa in E1.
destruct(YM6 _ _ _ _ _ E1)as[Es|(m1&Es&E1')]; [destruct(Yg77 144 _ _ _ _ _ a Es Ev(Ydh2 _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yg77 144 _ _ _ _ _ a Es Ev(Ydh2 _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_&M1&_&G1&_).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(YM6 _ _ _ _ _ E1')as[Es2|(m2&Es2&E2')]; [destruct(Yg77 152 _ _ _ _ _ a Es2 Ev1(YXL _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yg77 152 _ _ _ _ _ a Es2 Ev1(YXL _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_&M2&_&G2&_).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(YM6 _ _ _ _ _ E2')as[Es3|(m3&Es3&E3')]; [destruct(Yg77 216 _ _ _ _ _ a Es3 Ev2(YXL _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yg77 216 _ _ _ _ _ a Es3 Ev2(YXL _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_&M3&_&_&_).
destruct(Ydh0 _ _ _ _ E3')as(Mt&_);rewrite Mt,M3,M2,M1;reflexivity.
- exfalso;destruct(YdO2 _ _ _ _ E1)as(g1&G1& [(_&Ex)|(Z&_)]).
+destruct(seq_none _ _ _ _ Ex)as(x1&_&Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2&_&Ex2);destruct(seq_none _ _ _ _ Ex2)as(x3&_&Ex3);destruct(Ydh0 _ _ _ _ Ex3)as(_&N);exact(N eq_refl).
+cbn[eval]in G1;rewrite Ln in G1;vm_compute in G1;injection G1 as<-;vm_compute in Z;discriminate Z.
Qed.
  Lemma Yg7P {F}(fin x z:state 64 F)body ls rt r cur child parent prev:mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord cur) ->(cur=child \/cur=parent) ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->YNh fin x parent prev ->QJ.entry_call x(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YNh fin z parent prev.
Proof.
intros M Ev Which FrC FrP Gc Gp(W& (ew&Emp))Enter Run Flow.
pose proof Enter as(vs&_&Lk&_);rewrite(proj1 M)in Lk.
pose proof(YbK(strlit "evm_empty")12(strlit "set_retdata")retdata_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
destruct(YfVB x _ body ls rt(proj1 M)Enter)as(p&nv&Am& -> &Ln).
assert(Nv:nv=n2w 0).
{ cbn in Am;destruct(FLOOKUP(locals x)(strlit "empty"))as[h|];cbn in Am;[injection Am as _ Nv;exact(eq_sym Nv)|discriminate Am]. }
subst nv;set(en:=set_locals ls(dec_clock x))in*.
assert(Ez:empty_word z)by(exists ew;rewrite Ge;exact Emp).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- split;[|exact Ez];intros a A;rewrite<-(W a A).
assert(Off:Yg76 cur a).
{ destruct Which as[-> | ->].
- pose proof(Yg73 child prev parent a FrP Gc Gp A)as Hi.
pose proof FrC as(Lc&Hc&_);change(w2n child+280<=2965299200)in Hc.
intros k K1 K2 E;apply(f_equal(@w2n 64))in E;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(proj2(Yg7B parent prev a FrP Gp A)). }
assert(Frc:YH cur)by(destruct Which as[-> | ->];assumption).
exact(Yg7O en z cur ew rv(proj1 M)Ev Ln Emp Frc Run a Off).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yk6 _(YkF 4)(Yh guestFn_set_retdata)ltac:(vm_compute;reflexivity)en z _(proj1 M)Run).
Qed.
End QbRN.
Module QbRO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QPP SiteTracker QFg QeL QEO Qey QsL QjD QzF QZ Qao Qaq QN QT QJ Qsy QU.
Import QTK Qh8 Qab.
Import QSi QuO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yg7Q {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "rollback_child_access")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yeo ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/exists ds,lreach(Yh guestFn_finish_child)e Yeo ds/\memory ds=memory e/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\ u=ds/\q=Yiw.
Proof.
intros R Here.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf2 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Rl2|(w3z&Arm&P3&R3)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf2 _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(Y1H _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y1H _ _ _ _ SetEv)as(Mev&Lev).
pose proof(Ymy(strlit "kind")YcE eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>pose proof(Yfry sn mid gwz Test Message Create)as Same end.
destruct(Yfs4 _ _ _ _ SetRec)as(_&Krec).
destruct(Yfs4 _ _ _ _ SetEv)as(_&Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(Yfs0 _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Yfrz e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
+destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here| |exfalso;pose proof(Yf2 _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->);split;[reflexivity|rewrite Eq;reflexivity].
+destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(Yf2 _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
Qed.
Lemma Yg7R {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "rollback_child_access")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yeo ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->exists sn mid ds v,lreach(Yh guestFn_finish_child)e YcE sn/\Yj sn=Yj e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcE,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e Yeo ds/\memory ds=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\ u=set_var(strlit "empty")v ds/\q=Yiw.
Proof.
intros R Here(ds0&w0z&D0&T0&C0).
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf2 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(YfsG e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as<-;rewrite C0 in Rb,Pb.
destruct(Y1H _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y1H _ _ _ _ SetEv)as(Mev&Lev).
destruct(Yfs4 _ _ _ _ SetRec)as(_&Krec).
destruct(Yfs4 _ _ _ _ SetEv)as(_&Kev).
pose proof(Ymy(strlit "parent")YcE eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>lazymatch type of P with lreach _ _ _ ?d=>assert(Front:lreach(Yh guestFn_finish_child)e YcE sn/\Yj sn=Yj e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcE,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e Yeo d/\memory d=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k)); [|destruct Front as(F1&F2&F3&F4&F5&F6&F7&F8);adv Pb Rb Here;lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(Yfs0 _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Yfrz e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here| |exfalso;pose proof(Yf2 _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->);split;[reflexivity|rewrite Eq;reflexivity].
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(Yf2 _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
Qed.
End QbRO.
Module QbRP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa2 QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qaz Qap.
Import Qa2 RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QaU Qbw SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN QU Qa2 QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import QpC SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw Qi7 CoreSites2 Qow CoreSites3 Qbb QaU.
Import asm.
Import Qko QkC.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qa2 QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qap Qaz QaU.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb Qbw SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg Qa2.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qv8 Qo7 QDD Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qg7.
Import Qau QDN.
Import Qit QSM QaT QjN QCF QRz.
Import Qbw Qko Qdu QpN.
Import QRU ProtectedGlobal Qas.
Import Qb5d Q9P QaP Q9F Qb5e Qb5f QCc QaM.
Import SiteTracker QsL QCJ.
Import QG QT QN QQ QfG QaH QJ Qa4 Qap Qaz QaR Qab QU.
Import Qao FrameIterationWork.
Import Qex Qcu QaU QjJ QcB Qbs Q2I QQ2 QcF.
Import Qub.
Import QQ2 Qbb QuX.
Import QPP SiteTracker QFg QeL QsL QzF.
Import QTK QG Qau Qa8 Qab QdL QaR Qap Qaz QfR Qqm QJ.
Import QbZ Qa2 QT QN QU Qj4 QbL QsC Qmk Qao Qa6.
Import MessageFields.
Import QG5 QQ.
Import QbRE Qwe Qh8 Q67 Qaz1 QCc Qbw Qq0 QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Example rollback_empty_checked:preserves_key(strlit "evm_empty")12(strlit "rollback_child_access")=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma Yg7S {F}(fin x z:state 64 F)args body ls rt r child parent prev:mapped x ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->extra.OPT_MMAP(eval x)args=Some[ValWord child] ->YqK x child ->YNh fin x parent prev ->QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YNh fin z parent prev.
Proof.
intros M FrC FrP Gc Gp Args Ready(W& (ew&Emp))Enter Run Flow.
pose proof Enter as(vs&A0&Lk&_);rewrite(proj1 M)in Lk.
pose proof(YbK(strlit "evm_empty")12(strlit "rollback_child_access")rollback_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
assert(Fn:FLOOKUP Yi(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm& ->).
rewrite A0 in Args;injection Args as Hm;subst m.
set(en:=set_locals ls(dec_clock x))in*.
assert(Ch:Ya en(strlit "child")child)by exact Lm.
pose proof(YfsM x en child eq_refl eq_refl eq_refl Ready)as Ready'.
pose proof(proj1(proj2 FrC))as HiC;change(w2n child+280<=2965299200)in HiC.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- split;[|exists ew;rewrite Ge;exact Emp].
intros a A;rewrite<-(W a A).
pose proof(Yg73 child prev parent a FrP Gc Gp A)as Hi.
destruct Ready' as[(A1&A2)|(hp&ac&st& (Ac&St&A20&S52&AR&SR&Away&_) &Floor)].
+destruct(YeWg en z child rv M Ch A1 A2 Run)as(_&Mem);exact(Mem a).
+destruct(YaB YE(Yh guestFn_rollback_child_access)en)as(k&Wk).
destruct(YeWX en z child hp ac st rv k M Ch Floor ltac:(change(dimword 64)with 18446744073709551616;lia)Ac St A20 S52 AR SR Away Run Wk)as(_&_&_&Wr).
apply Wr;intros[I|I].
*pose proof(YeWk en hp ac AR a I);lia.
*pose proof(YeWk en hp st SR a I);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yk6 _(YkF 4)(Yh guestFn_rollback_child_access)ltac:(vm_compute;reflexivity)en z _(proj1 M)Run).
Qed.
End QbRP.
Module QbRQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QPP SiteTracker QFg QeL QEO Qey QsL QjD QzF QZ Qao Qaq QN QT QJ Qsy QU.
Import QTK Qh8 Qab.
Import Qmo QSi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yg7T {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "incorporate_child_on_success")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yeo ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/exists ds,lreach(Yh guestFn_finish_child)e Yeo ds/\memory ds=memory e/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\ u=ds/\q=Ydm.
Proof.
intros R Here.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf2 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Rl2|(w3z&Arm&P3&R3)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf2 _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(Y1H _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y1H _ _ _ _ SetEv)as(Mev&Lev).
pose proof(Ymy(strlit "kind")YcE eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>pose proof(Yfry sn mid gwz Test Message Create)as Same end.
destruct(Yfs4 _ _ _ _ SetRec)as(_&Krec).
destruct(Yfs4 _ _ _ _ SetEv)as(_&Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(Yfs0 _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Yfrz e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
+destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(Yf2 _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
+destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here| |exfalso;pose proof(Yf2 _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->);split;[reflexivity|rewrite Eq;reflexivity].
Qed.
Lemma Yg7U {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "incorporate_child_on_success")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yeo ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->exists sn mid ds v,lreach(Yh guestFn_finish_child)e YcE sn/\Yj sn=Yj e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcE,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e Yeo ds/\memory ds=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\ u=set_var(strlit "empty")v ds/\q=Ydm.
Proof.
intros R Here(ds0&w0z&D0&T0&C0).
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf2 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(YfsG e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as<-;rewrite C0 in Rb,Pb.
destruct(Y1H _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y1H _ _ _ _ SetEv)as(Mev&Lev).
destruct(Yfs4 _ _ _ _ SetRec)as(_&Krec).
destruct(Yfs4 _ _ _ _ SetEv)as(_&Kev).
pose proof(Ymy(strlit "parent")YcE eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>lazymatch type of P with lreach _ _ _ ?d=>assert(Front:lreach(Yh guestFn_finish_child)e YcE sn/\Yj sn=Yj e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcE,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e Yeo d/\memory d=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k)); [|destruct Front as(F1&F2&F3&F4&F5&F6&F7&F8);adv Pb Rb Here;lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(Yfs0 _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Yfrz e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(Yf2 _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here| |exfalso;pose proof(Yf2 _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->);split;[reflexivity|rewrite Eq;reflexivity].
Qed.
End QbRQ.
Module QbRR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qad Qab QU Qaa QZ Qh7 Qhx.
Import lemmas.
Import QaD.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX Qaf Qac QbL Qbb Qg7 Qau Qa8 Qbs QaG QaP Qaz Qao QiF QPy QaMb Qmo Qad.
Import QB6 Qnc QdO Qag Qck ProtectedGlobal QY.
Import Qam Qap Q8U Qta QaMa Q4q Q9B QaD QaA Qlk QbAK QD7.
Import SourceSemantics Parameters.
Import QT QN QU QQ QdL.
Import asm.
Import Qqo Qap Qaz Qam Qa6 Qmk Qta.
Import QiF QZ Qa3 QJ QY Qao Qaa QaP QPy.
Import Qlk Qac Qbm QaMb ProtectedGlobal Qag Qck QaG Qmo.
Import Qae Qad Q8U QB6.
Import QRo QbAV.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition union_site:=match Yuh with panLang.Seq _(panLang.Seq p _)=>p|_=>panLang.Skip end.
Local Lemma discard_clock_live {F}(b z:state 64 F)f args:evaluate(panLang.Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.
  Theorem Yg7V {F}(start s t:state 64 F)parent hp rv(P:footprint):mapped start ->YH parent ->YF start parent ->Yn start hp ->w2n hp<=w2n Yy -> (forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->P(parent+n2w 88)%w -> (forall a,P a ->a<>(parent+n2w 96)%w) ->YvD start P ->reached Ydm start YWB s ->Yjl s parent P ->evaluate(YWB,s)=(Some(panSem.Return rv),t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Hi Band Pub Away Union At Own Run.
destruct(YbO2 _ _ _ _ _ _ _ _ _ At Run)as(v1&u1&_&A1&B1&Mt).
destruct(YbO2 _ _ _ _ _ _ _ _ _ A1 B1)as(v2&u2&_&A2&B2&M1).
destruct(YbO2 _ _ _ _ _ _ _ _ _ A2 B2)as(v3&u3&_&A3&B3&M2).
destruct(YbO2 _ _ _ _ _ _ _ _ _ A3 B3)as(v4&u4&_&A4&B4&M3).
lazymatch type of B4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq Yoc Yuh,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached Ydm start(Seq Yoc Yuh)entry)in A4.
destruct(YdA Yoc Yuh _ _ _ ltac:(intros a b v E;exact(YfF Yoc eq_refl a b _ E))B4)as(mid&Loop&Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.
destruct(Yf85 start entry mid parent hp P M Fr Ev Hp Hi Band Pub ALoop Own Loop)as(_&Keep).
pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(YcV _ _ _ _ _ _ Tail)as(b&Store&Next).
assert(Check:keeps_key(strlit "ev")Ynj Ydm=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check ATail))Ev)as Emid.
pose proof(YaL6 _ _ _ _ _ _(YdJ mid _ parent 96 Emid)Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(YaE union_site(panLang.Return(panLang.Const(n2w 0)))_ _ _ eq_refl Next)as(z&Call&End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply Yp5 in End;subst u4.
destruct(YaB YE union_site b)as(j&W).
destruct(YBE _ _ _ _ _ Call W)as(vs&fn&ls&sh&val&fin&k&Args&Look&Body&_& -> &_).
assert(Enter:QJ.entry_call b(strlit "htab_union_into") (match union_site with panLang.Call _ _ es=>es|_=>[]end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yh guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b(strlit "htab_union_into")(strlit "dst")(strlit "src")_ _ _ _ _ ltac:(discriminate)Fn(YJ _ _(proj1 M)_ _ AU)Enter)as(-> &dst&src&D&S).
set(en:=set_locals ls(dec_clock b))in*.
assert(AUbody:reached Ydm start(Yh guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).
assert(Words:forall a,P a ->memory fin a=memory en a).
{ destruct(Union en dst src AUbody D S)as[Empty|[Sets|[(ceiling&Record&Small&Region)|(okeys&onodes&oord&ocap&size&stride&Ready&Inside)]]].
- rewrite(YcMv en fin src val S Empty Body);auto.
- exact(YcND en fin dst val P(path_mapped _ _ _ _ M AUbody)D Sets Body).
- exact(Yf6z en fin src dst ceiling val P(path_mapped _ _ _ _ M AUbody)Record Small S D Region Body).
- intros a Pa;destruct(Inside a Pa)as(High&Ap).
destruct(Yf5v en fin dst okeys onodes oord ocap size stride val(path_mapped _ _ _ _ M AUbody)D Ready Body)as(_&_&Keep').
exact(Keep' a High Ap). }
intros a Read;rewrite Mt,M1,M2,M3;change(memory fin a=memory s a);rewrite(Words a Read);change(memory b a=memory s a);rewrite Cell by exact(Away a Read);exact(Keep a Read).
Qed.
Theorem Yg7W {F}(s en z:state 64 F)parent child hp rv(P:footprint):mapped s ->reached Ydm s(Yh guestFn_incorporate_child_on_success)en ->YH parent ->w2n child+280<=w2n parent ->YF s parent ->YF en parent ->Ya en(strlit "child")child ->Yn s hp ->w2n hp<=w2n Yy ->(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->P(parent+n2w 88)%w ->(forall a,P a ->YB9 parent a/\a<>(parent+n2w 96)%w) ->Yjl en parent P ->YvD s P ->evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->forall a,P a ->memory z a=memory en a.
Proof.
intros M Visit Fr Gap Ev Evc Ch Hp Hi Band Pub Away Own Union Call.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:YaLG parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YbNy en z parent child rv(proj1 Me)Evc Ch Sep)as(u&last&Cut&Back&Cu&Credit&At&Prefix).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(Ycn en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(Yf6h en u parent P Fr Prefix Own)as Owned.
pose proof(Yg7V s u last parent hp rv P M Fr Ev Hp Hi Band Pub(fun a I=>proj2(Away a I))Union(reached_trans _ _ _ _ _ _ Visit At)Owned Cut)as Keep.
intros a A;rewrite Back,(Keep a A),(Prefix a(proj1(Away a A)));reflexivity.
Qed.
End QbRR.
Module QbRS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qad Qab QU Qaa Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QbL Qbb Qg7 Qau Qa8 Qbs QaG QaP Qao QPy Qmo Qad.
Import QB6 QaU ProtectedGlobal.
Import QD7.
Import SourceSemantics Parameters.
Import QT QN QU QQ QaZ QdL.
Import asm.
Import Qqo Qmk.
Import Qa3 QPy Qmo QB6 QRo.
Import QT QN QU Qao QaG Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import Qaa.
Import Qa2 RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QaU Qad Qbw SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import list.
Import alist.
Import QT QN QU Qa2 QaP Qao Qaa QaG Qex QaH FrameIterationWork QJ Qab.
Import QpC SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw Qi7 CoreSites2 Qow CoreSites3 Qbb QaU.
Import Qko QkC.
Import panSem.
Import SourceSemantics.
Import Base.
Import QT QN QU Qa2 QaP Qao.
Import Qaa QaG Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import QaU.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb Qbw SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae Qeg Qa2.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qv8 Qo7 QDD Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qg7.
Import Qau QDN.
Import Qit QSM QaT QjN QCF QRz.
Import Qbw Qko Qdu QpN.
Import QRU ProtectedGlobal Qas.
Import Qb5d Q9P QaP Q9F Qb5e Qb5f QaM.
Import SiteTracker QsL QCJ.
Import QG QT QN QQ QfG QaG QaH QJ Qa4 QaR Qab QU.
Import Qao Qaa FrameIterationWork.
Import QaZ Qex Qcu QaU QjJ QcB Qbs Qae Qad Q2I QQ2 QcF.
Import Qub.
Import QQ2 Qbb QuX.
Import QPP SiteTracker QFg QeL QzF.
Import QTK QG Qae QaZ Qau Qa8 Qab QdL QaR Qqm QJ.
Import QbZ Qa2 QaG QT QN QU QbL QsC Qmk Qa6.
Import MessageFields.
Import QG5 QQ Qad Qh8 QaP Qaa Qj4 QfR Qao QsL.
Import QbRR Qw2 Qwe QPy Qmo QB6 QRo Qbw Qq0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YAj(parent prev a:word 64):=parent_watch parent prev a \/a=(parent+n2w 88)%w.
Lemma Yg7X(parent prev a:word 64):YH parent ->w2n prev+104<=w2n parent ->YAj parent prev a ->YB9 parent a/\a<>(parent+n2w 96)%w.
Proof.
intros(Lp&Hp&_)Gp W;change(w2n parent+280<=2965299200)in Hp.
assert(Pj:forall j,j<=280 ->w2n(parent+n2w j)%w=w2n parent+j)by(intros j J;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct W as[[([(off&L& ->)|Hi] &_)|(i&I& ->)]| ->].
- assert(Po:w2n(prev+n2w off)%w=w2n prev+off)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[intros j J E|intro E];apply(f_equal(@w2n 64))in E;rewrite Po in E; [rewrite Pj in E by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia);destruct J as[<-|[<-|[<-|[<-|[]]]]];lia|rewrite Pj in E by lia;lia].
- split;[intros j J E|intro E];subst a;[rewrite Pj in Hi by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia);destruct J as[<-|[<-|[<-|[<-|[]]]]];lia|rewrite Pj in Hi by lia;lia].
- split;[intros j J E|intro E];apply(f_equal(@w2n 64))in E;rewrite !Pj in E by(try(destruct J as[<-|[<-|[<-|[<-|[]]]]]);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia);try(destruct J as[<-|[<-|[<-|[<-|[]]]]]);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia.
- split;[intros j J E|intro E];apply(f_equal(@w2n 64))in E;rewrite !Pj in E by(try(destruct J as[<-|[<-|[<-|[<-|[]]]]]);lia);try(destruct J as[<-|[<-|[<-|[<-|[]]]]]);lia.
Qed.
Example incorp_empty_checked:preserves_key(strlit "evm_empty")12(strlit "incorporate_child_on_success")=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma Yg7Y {F}(fin x z:state 64 F)args body ls rt r child parent prev hp:mapped x ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->YF x parent ->Yn x hp ->w2n hp<=w2n Yy ->extra.OPT_MMAP(eval x)args=Some[ValWord child] ->reached Ydm x(Yh guestFn_incorporate_child_on_success)(set_locals ls(dec_clock x)) ->Yjl(set_locals ls(dec_clock x))parent(YAj parent prev) ->YvD x(YAj parent prev) ->YNh fin x parent prev ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YNh fin z parent prev.
Proof.
intros M FrC FrP Gc Gp Low Act Hp Hl Args Reach Own Union(W& (ew&Emp))Enter Run Flow.
pose proof Enter as(vs&A0&Lk&_);rewrite(proj1 M)in Lk.
pose proof(YbK(strlit "evm_empty")12(strlit "incorporate_child_on_success")incorp_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm& ->).
rewrite A0 in Args;injection Args as Hm;subst m.
set(en:=set_locals ls(dec_clock x))in*.
assert(Ch:Ya en(strlit "child")child)by exact Lm.
pose proof FrP as(Lp&_&_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- split;[|exists ew;rewrite Ge;exact Emp].
intros a A;rewrite<-(W a A).
refine(Yg7W x en z parent child hp rv(YAj parent prev)M Reach FrP ltac:(lia)Act Act Ch Hp Hl _(or_intror eq_refl) (fun b B=>Yg7X parent prev b FrP Gp B)Own Union Run a(or_introl A)).
intros b[B| ->];right;[pose proof(proj1(Yg7B parent prev b FrP Gp B));lia|].
rewrite Yo by(pose proof(proj1(proj2 FrP));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yk6 _(YkF 8)(Yh guestFn_incorporate_child_on_success)ltac:(vm_compute;reflexivity)en z _(proj1 M)Run).
Qed.
End QbRS.
Module QbRT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaq QN QT QfX Qdu Qbc Qaj Qab QG QQ QJ QpN Qac.
Import Qxv Q9j QOP Qh8 QCF QfM SiteTracker.
Open Scope N_scope.
  Definition Yg7Z f:=finish_allow f&&negb(bool_decide(f=strlit "state_restore")) &&negb(bool_decide(f=strlit "create_finish")).
Definition Yg7a p:=Yeba Yebc p&&negb(YZU(strlit "create_finish")p).
Example suffix_checked:Ye8 Yg7a(YF1 Yg7Z)YNy=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Section SuffixEffects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,Yj y=Yj x ->P x ->P y.
Local Lemma lexical_handled_call f args tag key h:tag=strlit "EvmErr" ->YhW root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args)f args ->ProofBatch0063.QfM.Yxz root start P h ->ProofBatch0063.QfM.Yxz root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args).
Proof.
intros Tg Fn Hp s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag' exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I)as Before;injection E as<- <-;match goal with|-P ?z=>exact(framed u z eq_refl Before)end.
- destruct(bool_decide(tag'=tag))eqn:Tq in E.
+apply bool_decide_spec in Tq;subst tag'.
destruct(FLOOKUP(eshapes s)tag)as[sh|]eqn:Sh in E;[|injection E as<- <-;contradiction].
match type of E with context[if ?c then _ else _]=>destruct c eqn:V in E end;[|injection E as<- <-;contradiction].
apply andb_true_iff in V as(V1&V2);apply bool_decide_spec in V1.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Tg)as Before.
refine(Hp _ _ _ _ _ E Flow).
*eapply lrs;[exact At|exact(l_handler None tag key h f args s b ls rt exn u sh Enter B Sh V1 V2)].
*match goal with|-P ?z=>exact(framed u z eq_refl Before)end.
+injection E as<- <-;cbn in Flow.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Flow)as Before.
match goal with|-P ?z=>exact(framed u z eq_refl Before)end.
Qed.
Hypothesis global:forall k e,k=strlit "ev" \/k=strlit "cur_cont" ->ProofBatch0063.QfM.Yxz root start P(Assign Global k e).
Hypothesis store:forall de dv,Yebb(panLang.Store de dv)=true ->ProofBatch0063.QfM.Yxz root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,Yg7Z f=true ->YN site f args ->YhW root start P site f args.
Local Lemma checked_finish_phrase leaf q: (forall p,leaf p=true ->ProofBatch0063.QfM.Yxz root start P p) ->Ye8 leaf(YF1 Yg7Z)q=true ->ProofBatch0063.QfM.Yxz root start P q.
Proof.
intros Leaves Check s r z Route Live E Flow.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Route))as Ms.
refine(YEz q s P leaf(YF1 Yg7Z)Ms(fun x y _=>transfer x y)_ _ Check r z Live E Flow).
- intros p H x o t At;apply(Leaves p H x o t(Yqa _ _ _ _ _ _ Route At)).
- intros site f args Ok Here x body ls rt o t At Own En R Fin.
pose proof(Yqa _ _ _ _ _ _ Route At)as Path.
apply orb_true_iff in Ok as[Read|Write];[|exact(calls site f args Write Here x body ls rt o t Path Own En R Fin)].
pose proof(proj1(path_mapped _ _ _ _ M(Yaa _ _ _ _ Path)))as C.
destruct En as(vs&_&Lookup&_);rewrite C in Lookup.
destruct(evaluate_invariants _ _ _ _ R)as(D&_&B&_).
exact(transfer x t(Yb3 5 f Read vs body ls rt Lookup(set_locals ls(dec_clock x))t o C R)D B Own).
Qed.
Local Lemma lexical_read p:base_leaf p=true ->ProofBatch0063.QfM.Yxz root start P p.
Proof.
intros Read x r z At L E _;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
apply(transfer x z);[|exact D|exact B|exact L].
exact(YdD _(Yb3 5)p Read x z r(proj1(path_mapped _ _ _ _ M(Yaa _ _ _ _ At)))E).
Qed.
Theorem Yg7b:ProofBatch0063.QfM.Yxz root start P YNy.
Proof.
refine(checked_finish_phrase Yg7a _ _ suffix_checked).
intros p Pass;unfold Yg7a in Pass;apply andb_true_iff in Pass as(Test&NC).
destruct(Yebd Yebc p Test)as[B|[(k&e& -> &K)|[(e& ->)|(tag&key&h&f&args& -> &Tg& -> &H)]]].
- exact(lexical_read p B).
- exact(global k e K).
- intros x r z At L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;match goal with|-P ?z=>exact(framed x z eq_refl L)end.
- exfalso;cbn[YZU]in NC;rewrite bd_true in NC by reflexivity;discriminate NC.
Qed.
End SuffixEffects.
End QbRT.
Module Q7S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbq QaX Qcu Qeg.
Import ProtectedGlobal.
Section Deposit.
Context {F:Type}(start:state 64 F)(child:word 64)(out:result 64).
Let root:=Yh guestFn_create_finish.
Hypothesis M:mapped start.
Hypothesis Fr:YH child.
End Deposit.
End Q7S.
Module QbRU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import panLang.
Import Ast.
Import QN QT Qao Qbb Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qit Qa8 QJ Qab QbLl Qaxb.
Local Abbreviation direct_set off key value:=(panLang.Call(Some(None,None))(strlit "jset")[YeJq off;key;value]).
End QbRU.
Module QnN.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import QeF QaC Qbl Qas QZ QT QU QqS Qaa QaL QQ Qg7 QgT Qab QaK Qat Qau QaT Qae Qa0 QcN.
Import QXD Q7B.
Open Scope N_scope.
Definition Yfr {F}(s:state 64 F)base off bytes key:=exists hp row,Yn s hp/\Yao s base off(Yq row) /\ YaS s hp row/\Yau row=bytes/\YKg hp row key.
Lemma YoN {F}(s t:state 64 F)base off bytes key:Yj t=Yj s ->Yfr s base off bytes key ->Yfr t base off bytes key.
Proof.
intros Frame(hp&row&Ptr& (Domain&Slot) &Ready&Size&Query).
exists hp,row;split.
- change(Yn(Yj t)hp);rewrite Frame;exact Ptr.
- split.
+split.
*change(memaddrs(Yj t)(base+n2w off)%w);rewrite Frame;exact Domain.
*change(Yl(Yj t)base off=Word(Yq row));rewrite Frame;exact Slot.
+exact(conj(YiL s t hp row Frame Ready) (conj Size Query)).
Qed.
Section RuntimeMark.
Context {F}(s t en fin:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region) (msg fence first:word 64)(owner:message_table_owner)(spec:record_table) (record_bytes bytes:N)(key:word 64)(ret:panSem.v 64).
Local Abbreviation R:=(fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation base:=(owner_record owner bs tx msg).
Local Abbreviation Query:=(fun st=>Yfr st base(record_offset spec)bytes key).
Lemma Yg7c:List.In spec(owner_rows owner) ->YS bs pl rows n bo arr tx log builder fence first base record_bytes ->record_offset spec+8<=record_bytes ->mapped s ->R s ->Query s ->Yj en=Yj s ->Yj t=Yj fin -> (forall tab,Yao s base(record_offset spec)tab ->Ya en(strlit "t")tab) ->Ya en(strlit "key")key ->Ya en(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->R t/\Query t.
Proof.
intros Member Own FieldFit Map Tables Key Entry Exit T K V Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
assert(EnMap:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Map).
destruct(YoN s en base(record_offset spec)bytes key Entry Key)as(h&item&Heap&Slot&Ready&Width&Pos).
assert(PtrE:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
unfold Yn in PtrE,Heap;rewrite PtrE in Heap;injection Heap as<-.
assert(Tab:Ya en(strlit "t")(Yq item)).
{ apply T;change(Yao(Yj s)base(record_offset spec)(Yq item)).
rewrite<-Entry;exact Slot. }
destruct(Yf0r en fin bs pl rows n bo arr tx log builder msg fence first owner spec item hp key(n2w 1)ret(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member(proj2 Slot)Ready PtrE Al Limit Pos EnMap Tab K V Run)as(stop&target&Next&Span&Repeat&Address&Size&Done&TablesF&Keep).
split;[exact(Ycs fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit TablesF)|].
apply(YoN fin t base(record_offset spec)bytes key Exit).
exists stop,target;split;[exact Next|split;[split|exact(conj Done(conj(eq_trans Size Width)Repeat))]].
- rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot).
- rewrite Address;unfold Yl;rewrite(Keep base record_bytes _ Own);[exact(proj2 Slot)|].
unfold YC.
destruct(Bounds base record_bytes Own)as(_&_&End).
rewrite Yo by(pose proof(w2n_lt hp);lia).
lia.
Qed.
End RuntimeMark.
Theorem Yg7d {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec name bytes key:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in List.In spec tx_rows ->record_offset spec+8<=72 ->mapped s ->R s ->Yfr s tx(record_offset spec)bytes key ->Ya s(strlit name)key ->evaluate(Yec(record_offset spec)name,s)=(None,t) ->R t/\Yfr t tx(record_offset spec)bytes key.
Proof.
intros R Member FieldFit Map Tables Key Addr Run.
destruct(Key)as(hp&row&Ptr&Slot&Ready&Size&Query).
pose proof Tables as(h&old&fresh&warm&H&Al&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&Rest).
destruct(Yl4 s t(record_offset spec)name tx(Yq row)key(proj1 Map)Ts Slot Addr Run)as(en&fin&ret&T&K&V&Entry&Body&Exit).
refine(Yg7c s t en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields spec 72 bytes key ret Member _ FieldFit Map Tables _ Entry Exit _ K V Body).
- left;right;split;reflexivity.
- exists hp,row;exact(conj Ptr(conj Slot(conj Ready(conj Size Query)))).
- intros tab Other;change(Yao s tx(record_offset spec)tab)in Other.
pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-;exact T.
Qed.
Theorem Yg7e {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t/\Yfr t bs 72 20 key.
Proof.
intros R Map Tables Query Addr Run.
destruct(Query)as(hp&row&Ptr&Slot&Ready&Size&Key).
pose proof Tables as(h&old&fresh&warm&H&Al&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Rest).
destruct(YpW s t bs(Yq row)ret(proj1 Map)Bs Slot Run)as(en&fin&value&target&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
refine(Yg7c s t en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaJ 80 20 key value Member _ ltac:(vm_compute;discriminate)Map Tables _ Entry Exit _ K V Body).
- left;left;left;split;reflexivity.
- exists hp,row;exact(conj Ptr(conj Slot(conj Ready(conj Size Key)))).
- intros tab Other;change(Yao s bs 72 tab)in Other.
pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-;exact T.
Qed.
Lemma Yg7f {F}(s:state 64 F)base off bytes key hp item:Yn s hp ->Yao s base off(Yq item) ->YaS s hp item ->Yau item=bytes ->alignment.aligned 3 key ->bytes<=24 ->w2n key+24<=w2n hp ->Yav(fun b len=>b=key/\len=24)item ->Yfr s base off bytes key.
Proof.
intros Ptr Slot Row Size Align Width Room Apart.
exists hp,item;refine(conj Ptr(conj Slot(conj Row(conj Size _)))).
exact(YecI hp item key 3 Align ltac:(rewrite Size;exact Width)Room Apart).
Qed.
End QnN.
Module QbRV.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qas QeF QaD QcX QT QU QQ Qn9 QQf QgT QJ Qab QaK QN QaT QaC QnN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_tail:=(YnI(Yh guestFn_get_account_optional)).
Import Q7M QjM Qb0 Qajc QAs QgT Qao.
Section OptionalRows.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:builder_region.
Variables msg fence first child:word 64.
Local Abbreviation RT:=(fun s:state 64 F=>Yam s bs pl rows n bo arr tx log builder msg fence first).
Definition Yg7g(s:state 64 F):=RT s/\Ybh s child msg/\YD6 s child.
Lemma Yg7h(s t:state 64 F):Yj t=Yj s ->Yg7g s ->Yg7g t.
Proof.
intros Frame(R&Links&Rows);split;[exact(Ycs s t _ _ _ _ _ _ _ _ _ _ _ _ Frame R)|split].
- exact(Yox s t _ _(f_equal(@memory _ _)Frame)Links).
- exact(YVM s t child(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)Rows).
Qed.
Lemma Yg7i(s:state 64 F):Yg7g s ->Yf1d s child/\YD6 s child.
Proof.
intros(R&Links&Warm);split;[|exact Warm]. unfold Yf1d;exists bs,tx,msg,fence,first,(YS bs pl rows n bo arr tx log builder fence first).
exact(conj R Links).
Qed.
Definition Yg7j(s:state 64 F)key:=account_key_phase true s tx key \/Yfr s tx 8 20 key.
Lemma Yg7k phase(s t:state 64 F)key:YH child ->mapped s ->Yg7g s ->(account_key_phase phase s tx key \/Yfr s tx 8 20 key) ->Ya s(strlit "addr")key ->evaluate(Yec 8 "addr",s)=(None,t) ->Yg7g t/\(phase=true ->account_key_phase false t tx key \/Yfr t tx 8 20 key).
Proof.
intros Fr M(R&Links&floor&a&b&Room&Warm)Phase Key Mark.
assert(Step:RT t/\(phase=true ->account_key_phase false t tx key \/Yfr t tx 8 20 key)).
{ destruct Phase as[Old|Resident].
- destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key R Old M Key Mark)as(Rt&Next);split;[exact Rt|intro E;left;exact(Next E)].
- destruct(Yg7d s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" 20 key(or_introl eq_refl)ltac:(vm_compute;discriminate)M R Resident Key Mark)as(Rt&Post).
split;[exact Rt|intro;right;exact Post]. }
destruct Step as(Rt&Next).
destruct(YFI s bs pl rows n bo arr tx log builder msg fence first child floor a b R Warm(proj1 Links)(proj2 Links))as(h&H&Al&Fit&At).
set(row:=Build_record_table 8 20 24 32).
pose proof(YdBW s t bs pl rows n bo arr tx log builder msg fence first h child a b row key "addr" M R H Fr At(proj1 Links)(proj2 Links)(or_introl eq_refl)Key Mark)as W.
pose proof(YdcO s t bs pl rows n bo arr tx log builder msg fence first row "addr" key child R(or_introl eq_refl)M Key Mark Fr Links)as L.
split;[split;[exact Rt|split;[exact L|exists h,a,b;auto]]|exact Next].
Qed.
Theorem Yg7l(Q:state 64 F->Prop)(s t:state 64 F)key rv: (forall u v,Yj v=Yj u ->Q u ->Q v) -> (forall u v,mapped u ->Yg7g u ->Ya u(strlit "addr")key ->evaluate(Yec 8 "addr",u)=(None,v) ->Q u ->Q v) ->Q s ->YH child ->mapped s ->Yg7g s ->Yg7j s key ->Ya s(strlit "addr")key -> (forall en last v,reached(Yh guestFn_get_account_optional)s block_lookup_tail en ->Q en ->Ya en(strlit "addr")key ->Yg7g en ->evaluate(block_lookup_tail,en)=(Some(panSem.Return v),last) ->Yg7g last) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->Yg7g t.
Proof.
intros FrameQ MarkQ Qs Fr M Tables Phase Key Block Run.
pose proof(reached_root(Yh guestFn_get_account_optional)s)as At.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaE(Yec 8 "addr")optional_tail s t rv eq_refl Run)as(u&Mark&Tail).
destruct(Yg7k true s u key Fr M Tables Phase Key Mark)as(Ru&Next).
pose proof(YEQ s u key Key Mark)as Ku.
assert(Visit:reached(Yh guestFn_get_account_optional)s optional_tail u).
{ eapply reached_child;[exact At|apply(seq_right_run(Yec 8 "addr")optional_tail s u Mark)]. }
destruct(Yze _ _ u t key rv Visit(proj1(YI _ _ _ _ Mark M))Ku Tail)as[Same|(m&z&last&v&Km&Frame&Again&Site&Ev&End)].
- exact(Yg7h u t Same Ru).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact(YI _ _ _ _ Mark M)).
assert(Pm:account_key_phase false m tx key \/Yfr m tx 8 20 key).
{ destruct(Next eq_refl)as[Old|Resident];[left;exact(account_key_phase_frame false u m tx key Frame Old)|right;exact(YoN u m tx 8 20 key Frame Resident)]. }
destruct(Yg7k false m z key Fr Mm(Yg7h u m Frame Ru)Pm Km Again)as(Rz&_).
pose proof(MarkQ m z Mm(Yg7h u m Frame Ru)Km Again(FrameQ u m Frame(MarkQ s u M Tables Key Mark Qs)))as Qz.
exact(Yg7h last t End(Block z last v Site Qz(YEQ m z key Km Again)Rz Ev)).
Qed.
End OptionalRows.
End QbRV.
Module QbRW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QQf QcX Qj9 QeF QJ Qab QaT QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition optional_tail:=YnI(Yh guestFn_get_account_optional).
Import Qn9 QbRV.
End QbRW.
Module QbRX.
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
Import Qbw QaG QJ QN QT Qao Qb9 QQ ProtectedGlobal QcF Qko SiteTracker Qaq QZ.
Import panSem.
Import Qko Qdu QG QfM QpN Qbj.
Import QRU QOP QQ2 QaG QN QT Qac QQ QZ ProtectedGlobal Qaq Qas Qb9 Qae Qad Qab Qao.
Import Qb5d Q9P QaP Qbu Q9F Qb5e Qb5f QaM QcF Q2I QJ.
Import SiteTracker QsL QjD QCJ.
Import lemmas.
Import QT QN Qao QaG Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import QZ Qaq Qbj Qac Qej.
Import Qb9 RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 Qad Qbw SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import alist.
Import QG QT QN QQ QZ QfG QaG QaH QJ Qa4 QaR Qab.
Import Qao FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Qae Qad Q2I QQ2 Qb9 QcF QOP Qac Qaq Qbj.
Import extra.
Import QOP QfM Qub.
Import QbRE QR5 Qwe QQ2 QzL.
Import QPP QTK SiteTracker QFg QeL QsL QjD QuO QzF Qmo QC5 QZ Qta Qao QaG Qaq Qej QQ Qae QN QT QJ Qac Qbu Qab.
Import Q4t QtH Qko QkC.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN Qb9 QaP Qao.
Import QZ QaG Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qaq Qbj Qac.
Import Qej Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb Qbw SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qbu QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qy9 Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QbL Qkm Qo3.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau QDN.
Import Qit QSM QaT QjN QCF QRz QRU QcF Qdu Qbs Qae.
Import Qb9 Qex QaH FrameIterationWork Qab.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qad Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw.
Import QPP QsL Qyh Qta QaG Qao QZ SiteTracker QbQz QJ QQ QT QN Qaq Qac Qbu QzF ProtectedGlobal.
Import QaP QJ3 QbE QbRI QbRJ QbRK QbRL QbR2 QbRM QbRN QzL QtH Q4t QbRO QbRP QH5 QuO Qbw QbRQ QbRS Qmo QB6 QRo.
Import QbRT Qwe QbRF Qh8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition Yg7m f:=Yg7Z f=true/\YdB YetH f<>true/\YetK f<>true/\f<>strlit "frame_exception".
Theorem Yg7n {F}(fin:state 64 F)child rec parent prev:mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent -> (forall site f args,Yg7Z f=true ->YN site f args ->YhW(Yh guestFn_finish_child)fin(fun z=>YNh fin z parent prev)site f args) ->ProofBatch0063.QfM.Yxz(Yh guestFn_finish_child)fin(fun z=>YNh fin z parent prev)YNy.
Proof.
intros M Ev Cur Mp FrC FrP Gc Gp Calls.
apply(Yg7b(Yh guestFn_finish_child)fin(fun z=>YNh fin z parent prev)M).
- intros x y E _ _(W&Em);split.
+intros a A;rewrite(f_equal fst E:memory y=memory x);exact(W a A).
+destruct Em as(w&Ew);exists w;rewrite(f_equal snd E:globals y=globals x);exact Ew.
- intros x y E(W&Em);split.
+intros a A;change(memory(Yj y)a=memory fin a);rewrite E;exact(W a A).
+destruct Em as(w&Ew);exists w;change(FLOOKUP(globals(Yj y))(strlit "evm_empty")=Some(ValWord w));rewrite E;exact Ew.
- intros k e K x r z At(W&Em)E Flow.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|contradiction].
split;[exact W|].
destruct Em as(w&Ew);exists w;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=strlit "evm_empty"))as[E1|_];[|exact Ew].
destruct K as[-> | ->];injection E1 as E1;discriminate E1.
- exact Calls.
Qed.
Theorem Yg7o {F}(fin:state 64 F)child rec parent prev:mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent -> (forall site f args,Yg7m f ->YN site f args ->YhW(Yh guestFn_finish_child)fin(fun z=>YNh fin z parent prev)site f args) ->ProofBatch0063.QfM.Yxz(Yh guestFn_finish_child)fin(fun z=>YNh fin z parent prev)YNy.
Proof.
intros M Ev Cur Mp FrC FrP Gc Gp Rest.
apply(Yg7n fin child rec parent prev M Ev Cur Mp FrC FrP Gc Gp).
intros site f args Pick Here x body ls rt r z At Px Enter Run Flow.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct(classic(YdB YetH f=true))as[H|NH].
{ destruct(YfQM fin x _ child rec parent(proj1 M)Ev Cur Mp At)as[Ex|Ex].
- exact(Yg74 fin x z f args body ls rt r child child parent prev H Mx Ex(or_introl eq_refl)FrC FrP Gc Gp Px Enter Run Flow).
- exact(Yg74 fin x z f args body ls rt r parent child parent prev H Mx Ex(or_intror eq_refl)FrC FrP Gc Gp Px Enter Run Flow). }
destruct(classic(YetK f=true))as[Rl|NR].
{ exact(Yg75 fin x z f args body ls rt r parent prev Rl Mx Px Enter Run Flow). }
destruct(classic(f=strlit "frame_exception"))as[->|NE].
{ exfalso;exact(YfsD fin x site args At Here). }
exact(Rest site f args(conj Pick(conj NH(conj NR NE)))Here x body ls rt r z At Px Enter Run Flow).
Qed.
Theorem Yg7p {F}(fin:state 64 F)child rec parent prev rd cp hp ew base sp cap fp:mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->Yl fin rec 0=panSem.Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->Yg8 fin parent ->Yl fin parent 144=panSem.Word rd ->Yl fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->Yl fin parent 8=panSem.Word base ->Yl fin parent 16=panSem.Word sp ->Yl fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) -> (0<w2n(Y8(memory fin)rec 80) ->scratchStart<=w2n(Y8(memory fin)parent 24) /\ w2n(Y8(memory fin)parent 24)+w2n(Y8(memory fin)rec 72)<dimword 64) ->holds(suspended_output parent rec)(memory fin) ->Yae fin parent ->FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev -> (forall ds arm s len,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->YF ds parent -> (arm=Ykj \/arm=YlU) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin Ytj s ->eval s(YlD 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Y8(memory fin)rec 80) ->Yl s parent 24=Yl ds parent 24) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrW mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yeo ds ->evaluate(Yiw,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yeo ds ->evaluate(Ydm,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall site f args,Yg7m f ->f<>strlit "stack_push" ->f<>strlit "memcpy" ->YN site f args ->YhW(Yh guestFn_finish_child)fin(fun z=>YNh fin z parent prev)site f args) ->ProofBatch0063.QfM.Yxz(Yh guestFn_finish_child)fin(fun z=>YNh fin z parent prev)YNy.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge Rest.
apply(Yg7o fin child rec parent prev M Ev Cur Mp FrC FrP Gc Gp).
intros site f args(Allow&NH&NR&NE)Here x body ls rt r z At Px Enter Run Flow.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct(classic(f=strlit "stack_push"))as[->|NP].
{ destruct(Yg7H fin x site args rec parent prev rd cp hp ew M Cur Word FrP Placed R144 R216 Old Low Gp Hp Hpl Emp Roll Merge Creation CRoll CMerge At Here)as(Act&H16).
exact(Yg7I fin x z args body ls rt r parent prev base sp cap Mx FrP Gp B0 S0 C0 Room Lim Below Side Act H16 Px Enter Run Flow). }
destruct(classic(f=strlit "memcpy"))as[->|NM].
{ exact(Yg7K fin x z args body ls rt r parent prev Mx FrP Gp(Yg7L fin x site args rec parent prev fp M Cur Mp FrP Fits Sus Buf Fpe FpP Gp Keep At Here)Px Enter Run Flow). }
exact(Rest site f args(conj Allow(conj NH(conj NR NE)))NP NM Here x body ls rt r z At Px Enter Run Flow).
Qed.
Theorem Yg7q {F}(fin:state 64 F)child rec parent prev rd cp hp ew base sp cap fp:mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->Yl fin rec 0=panSem.Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->Yg8 fin parent ->Yl fin parent 144=panSem.Word rd ->Yl fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->Yl fin parent 8=panSem.Word base ->Yl fin parent 16=panSem.Word sp ->Yl fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) -> (0<w2n(Y8(memory fin)rec 80) ->scratchStart<=w2n(Y8(memory fin)parent 24) /\ w2n(Y8(memory fin)parent 24)+w2n(Y8(memory fin)rec 72)<dimword 64) ->holds(suspended_output parent rec)(memory fin) ->Yae fin parent ->FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev -> (forall ds arm s len,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->YF ds parent -> (arm=Ykj \/arm=YlU) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin Ytj s ->eval s(YlD 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Y8(memory fin)rec 80) ->Yl s parent 24=Yl ds parent 24) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrW mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yeo ds ->evaluate(Yiw,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yeo ds ->evaluate(Ydm,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall site f args,Yg7m f ->f<>strlit "stack_push" ->f<>strlit "memcpy" ->f<>strlit "set_retdata" ->YN site f args ->YhW(Yh guestFn_finish_child)fin(fun z=>YNh fin z parent prev)site f args) ->ProofBatch0063.QfM.Yxz(Yh guestFn_finish_child)fin(fun z=>YNh fin z parent prev)YNy.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge Rest.
assert(Rf:YrW fin parent prev)by(destruct Old as[->|L];[left;exact R216|right;exists rd,cp;auto]).
apply(Yg7p fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge).
intros site f args Fr0 NP NM Here x body ls rt r z At Px Enter Run Flow.
destruct(classic(f=strlit "set_retdata"))as[->|NR];[|exact(Rest site f args Fr0 NP NM NR Here x body ls rt r z At Px Enter Run Flow)].
destruct(Yg6L fin x site args At Here)as[Kind|(ds&Pds&Mem&EvF&Keys&Pre)].
- destruct(Yg6N fin x site args At Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8&Pre).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid&Roommid& (hpm&Hpm&Hplm) &_).
set(xs:=set_var(strlit "empty")v ds)in*.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ F5))as Ms.
assert(Mxs:mapped xs)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YF xs parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals xs)k=FLOOKUP(globals mid)k)by exact F8.
assert(Roomx:YrW xs parent prev)by exact(YfSF mid xs parent prev F6 Roommid).
assert(Csn:code sn=Yi)by(change(code(Yj sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals xs)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Yg6H sn mid None Csn F4);change(FLOOKUP(globals(Yj sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yn xs hpm)by(unfold Yn;rewrite Kx;[exact Hpm| |];intro X;vm_compute in X;discriminate X).
destruct Pre as[(a&b&c&Ea&Eb&Ec& -> &Hq)|(a&Ea& -> &Hq)].
+assert(Acc:evaluate(YoR,a)=(None,c)).
{ unfold YoR;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(Yg7M xs a c parent prev hpm ew Mxs Evx FrP Roomx Hpx Empx Ea(CRoll ds v a F5 Ea)Acc)as(Mc&Evc&Rc&Hc&_).
exact(Yg7N fin c z args body ls rt r parent prev hpm Mc FrP Gp Low Evc Rc Hc Hplm Px Enter Run Flow).
+rewrite Hq,creation_set_retdata_shape in Here;destruct Here as(_& <-).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Ma.
destruct(YfQM fin a site child rec parent(proj1 M)Ev Cur Mp At)as[Ea'|Ea'].
*exact(Yg7P fin a z body ls rt r child child parent prev Ma Ea'(or_introl eq_refl)FrC FrP Gc Gp Px Enter Run Flow).
*exact(Yg7P fin a z body ls rt r parent child parent prev Ma Ea'(or_intror eq_refl)FrC FrP Gc Gp Px Enter Run Flow).
- pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Pds))as Mds.
assert(Evds:YF ds parent)by exact(EvF rec parent Cur Word).
assert(Rds:YrW ds parent prev)by exact(YfSF fin ds parent prev Mem Rf).
assert(Hds:Yn ds hp)by(unfold Yn;rewrite Keys;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Eds:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Keys;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Pre as[(a&b&c&Ea&Eb&Ec& -> &Hq)|(a&Ea&Pa& -> &Hq)].
+assert(Acc:evaluate(YoR,a)=(None,c)).
{ unfold YoR;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(Yg7M ds a c parent prev hp ew Mds Evds FrP Rds Hds Eds Ea(Roll ds a Pds Mem Ea)Acc)as(Mc&Evc&Rc&Hc&_).
exact(Yg7N fin c z args body ls rt r parent prev hp Mc FrP Gp Low Evc Rc Hc Hpl Px Enter Run Flow).
+destruct(Merge ds a Pds Mem Ea)as(Pa' &hp' &Hp' &Hpl').
pose proof(pre_keys Ydm _ _ _(proj1 Mds)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YI _ _ _ _ Ea Mds)as Ma.
exact(Yg7N fin a z args body ls rt r parent prev hp' Ma FrP Gp Low(YJj _ _ _ Ka Evds)(YfRu _ _ _ _ Pa' Rds)Hp' Hpl' Px Enter Run Flow).
Qed.
Theorem Yg7r {F}(fin:state 64 F)child rec parent prev rd cp hp ew base sp cap fp:mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->Yl fin rec 0=panSem.Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->Yg8 fin parent ->Yl fin parent 144=panSem.Word rd ->Yl fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->Yl fin parent 8=panSem.Word base ->Yl fin parent 16=panSem.Word sp ->Yl fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) -> (0<w2n(Y8(memory fin)rec 80) ->scratchStart<=w2n(Y8(memory fin)parent 24) /\ w2n(Y8(memory fin)parent 24)+w2n(Y8(memory fin)rec 72)<dimword 64) ->holds(suspended_output parent rec)(memory fin) ->Yae fin parent ->FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev -> (forall ds arm s len,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->YF ds parent -> (arm=Ykj \/arm=YlU) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin Ytj s ->eval s(YlD 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Y8(memory fin)rec 80) ->Yl s parent 24=Yl ds parent 24) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrW mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yeo ds ->evaluate(Yiw,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yeo ds ->evaluate(Ydm,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->YqK fin child -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->evaluate(YcE,sn)=(None,mid) ->YqK mid child) -> (forall site f args,Yg7m f ->f<>strlit "stack_push" ->f<>strlit "memcpy" ->f<>strlit "set_retdata" ->f<>strlit "rollback_child_access" ->YN site f args ->YhW(Yh guestFn_finish_child)fin(fun z=>YNh fin z parent prev)site f args) ->ProofBatch0063.QfM.Yxz(Yh guestFn_finish_child)fin(fun z=>YNh fin z parent prev)YNy.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC Rest.
apply(Yg7q fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge).
intros site f args Fr0 NP NM NRd Here x body ls rt r z At Px Enter Run Flow.
destruct(classic(f=strlit "rollback_child_access"))as[->|NRb];[|exact(Rest site f args Fr0 NP NM NRd NRb Here x body ls rt r z At Px Enter Run Flow)].
destruct(Yg7Q fin x site args At Here)as[Kind|(ds&Pds&Mem&EvF&Keys& -> &Hq)].
- destruct(Yg7R fin x site args At Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8& -> &Hq).
rewrite Hq in Here;unfold Yiw,Y6Y in Here;destruct Here as(_& <-).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ F5))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:FLOOKUP(locals(set_var(strlit "empty")v ds))(strlit "child")=Some(ValWord child)).
{ cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YVn fin ds F5);exact Ev. }
assert(Args:extra.OPT_MMAP(eval(set_var(strlit "empty")v ds))[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite Chx;reflexivity).
assert(Csn:code sn=Yi)by(change(code(Yj sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Rx:YqK(set_var(strlit "empty")v ds)child).
{ apply(YfsM mid _ child).
- exact F6.
- assert(Msn:mapped sn)by(split;[exact Csn|change(memaddrs(Yj sn)=ordinaryDomain);rewrite F2;exact(proj2 M)]).
change(memaddrs ds=memaddrs mid);rewrite(proj2 Md),(proj2(YI _ _ _ _ F4 Msn));reflexivity.
- change(be ds=be mid);rewrite(reached_byte_order _ _ _ _(Yaa _ _ _ _ F5)),(evaluated_byte_order _ _ _ _ F4).
change(be fin=be(Yj sn));rewrite F2;reflexivity.
- exact(ReadyC sn mid F1 F2 F4). }
exact(Yg7S fin _ z _ body ls rt r child parent prev Mx FrC FrP Gc Gp Args Rx Px Enter Run Flow).
- rewrite Hq in Here;unfold Yiw,Y6Y in Here;destruct Here as(_& <-).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Pds))as Md.
assert(Args:extra.OPT_MMAP(eval ds)[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite(YVn fin ds Pds),Ev;reflexivity).
assert(Rd:YqK ds child)by(apply(YfsM fin ds child Mem);[exact(eq_trans(proj2 Md)(eq_sym(proj2 M)))|exact(reached_byte_order _ _ _ _(Yaa _ _ _ _ Pds))|exact ReadyFin]).
exact(Yg7S fin ds z _ body ls rt r child parent prev Md FrC FrP Gc Gp Args Rd Px Enter Run Flow).
Qed.
Theorem Yg7s {F}(fin:state 64 F)child rec parent prev rd cp hp ew base sp cap fp:mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->Yl fin rec 0=panSem.Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->Yg8 fin parent ->Yl fin parent 144=panSem.Word rd ->Yl fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->Yl fin parent 8=panSem.Word base ->Yl fin parent 16=panSem.Word sp ->Yl fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) -> (0<w2n(Y8(memory fin)rec 80) ->scratchStart<=w2n(Y8(memory fin)parent 24) /\ w2n(Y8(memory fin)parent 24)+w2n(Y8(memory fin)rec 72)<dimword 64) ->holds(suspended_output parent rec)(memory fin) ->Yae fin parent ->FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev -> (forall ds arm s len,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->YF ds parent -> (arm=Ykj \/arm=YlU) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin Ytj s ->eval s(YlD 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Y8(memory fin)rec 80) ->Yl s parent 24=Yl ds parent 24) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrW mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yeo ds ->evaluate(Yiw,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yeo ds ->evaluate(Ydm,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->YqK fin child -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->evaluate(YcE,sn)=(None,mid) ->YqK mid child) -> (forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Ydm x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->Yjl(set_locals ls(dec_clock x))parent(YAj parent prev) /\YvD x(YAj parent prev)) -> (forall site f args,Yg7m f ->f<>strlit "stack_push" ->f<>strlit "memcpy" ->f<>strlit "set_retdata" ->f<>strlit "rollback_child_access" ->f<>strlit "incorporate_child_on_success" ->YN site f args ->YhW(Yh guestFn_finish_child)fin(fun z=>YNh fin z parent prev)site f args) ->ProofBatch0063.QfM.Yxz(Yh guestFn_finish_child)fin(fun z=>YNh fin z parent prev)YNy.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB Rest.
apply(Yg7r fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC).
intros site f args Fr0 NP NM NRd NRb Here x body ls rt r z At Px Enter Run Flow.
destruct(classic(f=strlit "incorporate_child_on_success"))as[->|NI];[|exact(Rest site f args Fr0 NP NM NRd NRb NI Here x body ls rt r z At Px Enter Run Flow)].
assert(HlL:w2n Yy=scratchStart)by reflexivity.
destruct(Yg7T fin x site args At Here)as[Kind|(ds&Pds&Mem&EvF&Keys& -> &Hq)].
- destruct(Yg7U fin x site args At Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8& -> &Hq).
destruct(Creation sn mid F1 F2 F3 F4)as(_&_& (hpm&Hpm&Hplm) &_).
rewrite Hq in At,Here;unfold Ydm in Here;destruct Here as(_& <-).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ F5))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:FLOOKUP(locals(set_var(strlit "empty")v ds))(strlit "child")=Some(ValWord child)).
{ cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YVn fin ds F5);exact Ev. }
assert(Args:extra.OPT_MMAP(eval(set_var(strlit "empty")v ds))[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite Chx;reflexivity).
assert(Hpx:Yn(set_var(strlit "empty")v ds)hpm)by(unfold Yn;rewrite F8;[exact Hpm| |];intro X;vm_compute in X;discriminate X).
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs0&_&Lk0&_);rewrite(proj1 Mx)in Lk0;destruct(Yeb _ _ _ _ _ _ _ _ Fn Lk0)as(m0&_&_&Hb);subst body.
destruct(IncCB _ _ _ ls rt At Enter)as(Own&Union).
exact(Yg7Y fin _ z _ _ ls rt r child parent prev hpm Mx FrC FrP Gc Gp Low(F7 rec parent Cur Word)Hpx ltac:(rewrite HlL;exact Hplm)Args(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ Enter))Own Union Px Enter Run Flow).
- rewrite Hq in At,Here;unfold Ydm in Here;destruct Here as(_& <-).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Pds))as Md.
assert(Args:extra.OPT_MMAP(eval ds)[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite(YVn fin ds Pds),Ev;reflexivity).
assert(Hds:Yn ds hp)by(unfold Yn;rewrite Keys;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs0&_&Lk0&_);rewrite(proj1 Md)in Lk0;destruct(Yeb _ _ _ _ _ _ _ _ Fn Lk0)as(m0&_&_&Hb);subst body.
destruct(IncCB _ _ _ ls rt At Enter)as(Own&Union).
exact(Yg7Y fin ds z _ _ ls rt r child parent prev hp Md FrC FrP Gc Gp Low(EvF rec parent Cur Word)Hds ltac:(rewrite HlL;exact Hpl)Args(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ Enter))Own Union Px Enter Run Flow).
Qed.
  Theorem Yg7t {F}(fin:state 64 F)child rec parent prev rd cp hp ew base sp cap fp:mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->Yl fin rec 0=panSem.Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->Yg8 fin parent ->Yl fin parent 144=panSem.Word rd ->Yl fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->Yl fin parent 8=panSem.Word base ->Yl fin parent 16=panSem.Word sp ->Yl fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) -> (0<w2n(Y8(memory fin)rec 80) ->scratchStart<=w2n(Y8(memory fin)parent 24) /\ w2n(Y8(memory fin)parent 24)+w2n(Y8(memory fin)rec 72)<dimword 64) ->holds(suspended_output parent rec)(memory fin) ->Yae fin parent ->FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev -> (forall ds arm s len,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->YF ds parent -> (arm=Ykj \/arm=YlU) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin Ytj s ->eval s(YlD 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Y8(memory fin)rec 80) ->Yl s parent 24=Yl ds parent 24) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrW mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yeo ds ->evaluate(Yiw,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yeo ds ->evaluate(Ydm,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->YqK fin child -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->evaluate(YcE,sn)=(None,mid) ->YqK mid child) -> (forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Ydm x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->Yjl(set_locals ls(dec_clock x))parent(YAj parent prev) /\YvD x(YAj parent prev)) ->ProofBatch0063.QfM.Yxz(Yh guestFn_finish_child)fin(fun z=>YNh fin z parent prev)YNy.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB.
apply(Yg7s fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB).
intros site f args(Allow&NH&NR&NE)NP NM NRd NRb NI Here.
exfalso;unfold Yg7Z,finish_allow in Allow.
apply andb_true_iff in Allow as(Allow&Nc);apply andb_true_iff in Allow as(Allow&Ns).
apply existsb_exists in Allow as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn in In;repeat destruct In as[<-|In];try contradiction;first[apply NH;vm_compute;reflexivity|apply NR;vm_compute;reflexivity|vm_compute in Ns;discriminate Ns|vm_compute in Nc;discriminate Nc].
Qed.
End QbRX.
Module QbRY.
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
Import QT QN QU QdL.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qqo Qa1 Qa6 Qmk.
Local Opaque evaluate.
Import QZ Qj4 QfR.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qc5 QsL QE6 QjD Qsy Qtb QJ QaA Qcu Q9B Qaj.
Lemma Yg7u {F} root(start:state 64 F)key sh e q(s t:state 64 F)ret:reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return ret),t) ->exists x u,eval s e=Some x/\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return ret),u) /\Yx t=Yx u.
Proof.
intros At Run;destruct(YbO2 _ _ _ _ _ _ _ _ _ At Run)as(x&u&X&Visit&B&M).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(y&v&Y&Body& ->);rewrite X in Y;injection Y as<-;rewrite B in Body;injection Body as<-;exists x,u;auto.
Qed.
Theorem Yg7v {F} (s t:state 64 F)child rec parent previous msg ret:code s=Yi ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->Yjk s rec parent previous(n2w 2)msg -> (forall en mid,reached finish_body s YcE en ->memory en=memory s ->globals en=globals s ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->evaluate(YcE,en)=(None,mid) ->Yl mid rec 8=panSem.Word previous) ->evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->exists en mid u last,reached finish_body s YcE en/\ memory en=memory s/\globals en=globals s/\ Ya en(strlit "kind")(n2w 2) /\Ya en(strlit "child")child/\ evaluate(YcE,en)=(None,mid) /\reached finish_body s Yeo u/\ FLOOKUP(globals u) (strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord previous) /\ Ya u(strlit "child")child/\ Ya u(strlit "kind")(n2w 2) /\memory u=memory mid/\ evaluate(Yeo,u)=(Some(panSem.Return ret),last) /\ Yx last=Yx t/\code u=code s/\memaddrs u=memaddrs s/\ FLOOKUP(globals u)(strlit "evm_empty")=FLOOKUP(globals mid)(strlit "evm_empty").
Proof.
intros Code Rec Child(Parent&Prev&Kind&Msg)Space E.
pose proof(reached_root finish_body s)as Path.
destruct(Yg7u _ _ _ _ _ _ _ _ _ Path E)as(r&z&R&Step&Body&M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(Yg7u _ _ _ _ _ _ _ _ _ Path Body)as(c&z' &C&Step&Body' &M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yl s rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(Yg7u _ _ _ _ _ _ _ _ _ site E)as(val&z&V&Step&T&Mem);clear site;rename Step into site;lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YFJ st rec i _ val H cell V)as Eq;subst val;clear H V end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path. restore_binding rec Body' 16 Kind Path. restore_binding rec Body' 40 Msg Path.
destruct(Yg7u _ _ _ _ _ _ _ _ _ Path Body')as(refund&rz&ReadRefund&Step&RefundBody&RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yl s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YFJ st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(Yg7u _ _ _ _ _ _ _ _ _ Path Body')as(val&z&_&Step&T&Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\ Ya entry(strlit "kind") (n2w 2) /\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) =_=>change q with YcE in Body';destruct(YdA YcE rest entry _ _(YbMd _ creation_prefix_returns)Body')as(mid&Pre&After);pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run _ _ _ _ Pre))as Visit end.
assert(Site:reached finish_body s YcE entry)by(exact(reached_child _ _ _ _ _ _ Path(seq_left_run _ _ _))).
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Ymy(strlit "rec")YcE eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ymy(strlit "parent")YcE eq_refl _ _ _ Pre I);exact P).
assert(Cm:Ya mid(strlit "child")child)by(unfold Ya;rewrite(Ymy(strlit "child")YcE eq_refl _ _ _ Pre I);exact Ch).
assert(Km:Ya mid(strlit "kind")(n2w 2))by(unfold Ya;rewrite(Ymy(strlit "kind")YcE eq_refl _ _ _ Pre I);exact K).
assert(Mid:Yl mid rec 8=panSem.Word previous).
{ exact(Space entry mid Site eq_refl eq_refl K Ch Pre). }
pose proof(evaluate_code_invariant _ _ _ _ Pre)as Cod;change(code mid=code s)in Cod.
pose proof(proj1(evaluate_invariants _ _ _ _ Pre))as Dom;change(memaddrs mid=memaddrs s)in Dom.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(YdA q rest mid _ _(YbMd q eq_refl)After)as(u&SetEv&Next);pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ SetEv))as V1 end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite Pm in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as<-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(YdA q rest ps _ _(YbMd q eq_refl)Next)as(d&SetRec&Dispatch);pose proof(reached_child _ _ _ _ _ _ V1(seq_right_run _ _ _ _ SetRec))as V2 end.
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e)as[v|]eqn:Read in SetRec end;[|discriminate SetRec].
pose proof(YFJ _ rec 8 previous v Rm Mid Read)as ->.
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as<-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists entry,mid,ds,z end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
Qed.
End QbRY.
Module QbRZ.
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
Import QJ QN QT Qao ProtectedGlobal QcF Qko SiteTracker.
Import panSem.
Import Qko Qdu QpN.
Import QRU QQ2 Qzt QN QT ProtectedGlobal Qas Qab Qao.
Import Qb5d Q9P QaP Q9F Qb5e Qb5f QaM QcF Q2I QJ.
Import SiteTracker QsL QjD QCJ.
Import lemmas.
Import QT QN Qao Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import alist.
Import QT QN QfG QaH QJ Qa4 QaR Qab QaA.
Import Qao FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF.
Import extra.
Import Qub.
Import QQ2.
Import QPP QTK SiteTracker QFg QeL QsL QjD QzF Qao QN QT QJ Qab QaA.
Import Qko QkC.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QaA QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel QHc LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import Qkm Qo3.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau QDN.
Import Qit QSM QaT QjN QCF QRz QRU QcF Qdu Qbs.
Import Qex QaH FrameIterationWork Qab.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qko.
Import QIB LinDom LinRel QHc.
Import QEw QPP QbQz QzF QaP QRo QsC QDU.
Import Qw5 Qow Qr0 QDy QHa ProtectedGlobal.
Import QPa QPO Qoz QbL QBG.
Import QT QN QdL Qqo Qa6 Qmk.
Import Qj4 QfR Qao QsL QE6 Qtb QJ QaA Qcu.
Import QCC QjD QbRY Qh8 SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yg7w {F} name sh e p(s t last:state 64 F)value:evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->memory last=memory t/\clock last=clock t/\globals last=globals t ->exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\ (memory last=memory u/\clock last=clock u/\globals last=globals u).
Proof.
intros E H;destruct(YdGG _ _ _ _ _ _ _ E)as(v&u&Ev&Sh&Run& ->).
exists v,u;exact(conj Ev(conj Sh(conj Run H))).
Qed.
Ltac peel_decl P E Out:=let v:=fresh "v" in let u:=fresh "u" in let Ev:=fresh "Ev" in let Sh:=fresh "Sh" in let E2:=fresh "E" in let Out2:=fresh "Out" in destruct(Yg7w _ _ _ _ _ _ _ _ E Out)as(v&u&Ev&Sh&E2&Out2);clear Out;rename Out2 into Out;let P2:=fresh "P" in pose proof(lrs _ _ _ _ _ _ P(l_dec _ _ _ _ _ _ Ev Sh))as P2;clear P E;rename P2 into P;rename E2 into E.
  Lemma Yg7x {F}(fin t:state 64 F)rv:evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->exists sn mid u,lreach(Yh guestFn_finish_child)fin YcE sn/\memory sn=memory fin/\globals sn=globals fin/\ Yj sn=Yj fin/\FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") /\ evaluate(YcE,sn)=(None,mid) /\lreach(Yh guestFn_finish_child)fin YNy mid/\ evaluate(YNy,mid)=(Some(panSem.Return rv),u) /\memory t=memory u/\clock t=clock u/\globals t=globals u.
Proof.
intros E.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)fin)as P.
unfold Yh in E;cbn[guestFn_finish_child body]in E.
match type of E with evaluate(?bd,_)=_=>change(lreach(Yh guestFn_finish_child)fin bd fin)in P end.
assert(Exit:memory t=memory t/\clock t=clock t/\globals t=globals t)by exact(conj eq_refl(conj eq_refl eq_refl)).
do 11 peel_decl P E Exit.
destruct Exit as(MExit&CExit&GExit).
lazymatch type of E with evaluate(Seq ?q ?r,?st)=_=>change q with YcE in E,P;change r with YNy in E,P end.
destruct(YdA YcE YNy _ _ _(YbMd _ creation_prefix_returns)E)as(mid&Pre&After).
lazymatch type of Pre with evaluate(_,?st)=_=>exists st,mid end.
eexists;split;[exact(lrs _ _ _ _ _ _ P(l_seql _ _ _))|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|split;[exact Pre|split;[exact(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Pre))|split;[exact After|split;[exact MExit|split;[exact CExit|exact GExit]]]]]]]]]].
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals fin)(strlit "ev"));change(FLOOKUP(globals fin)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
Qed.
End QbRZ.
Module QbRa.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN QJ Qo3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QuM QAp Qaf QaMd QzF.
Definition Yg7y {F} root(start:state 64 F)(p:prog 64):=forall s,reached root start p s ->forall t exn,evaluate(p,s)<>(Some(Exception(strlit "EvmErr")exn),t).
Lemma Yg7z {F} root(start:state 64 F)p:code start=Yi ->@YEo F p ->Yg7y root start p.
Proof. intros Code Safe s At t x;exact(Safe s t x(YJ _ _ Code _ _ At)). Qed.
Lemma Yg80 {F} root(start:state 64 F)p q:Yg7y root start p ->Yg7y root start q ->Yg7y root start(Seq p q).
Proof.
intros A B s At t x E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]u]eqn:Run.
- injection E as -> ->;exact(A s(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))_ _ Run).
- exact(B u(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Run))_ _ E).
Qed.
Lemma Yg81 {F} root(start:state 64 F)g p q:Yg7y root start p ->Yg7y root start q ->Yg7y root start(If g p q).
Proof.
intros A B s At t x E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Site.
destruct(negb _)eqn:T in E;rewrite T in Site;[exact(A _ Site _ _ E)|exact(B _ Site _ _ E)].
Qed.
Lemma Yg82 {F} root(start:state 64 F)key sh exp p:Yg7y root start p ->Yg7y root start(Dec key sh exp p).
Proof. intros H s At t x E;destruct(YcNM _ _ _ _ _ _ _ _ _ At E)as(v&u&_&Site&B);exact(H _ Site _ _ B). Qed.
Lemma Yg83 {F} root(start:state 64 F)name key sh args q:code start=Yi ->@YbOB F name ->Yg7y root start q ->Yg7y root start(DecCall key sh name args q).
Proof.
intros Code Fn H s At t x E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s name args b ls rt)by(exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Tick]]).
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_&&_)%bool eqn:Sh in E;[|discriminate E];apply andb_true_iff in Sh as[S R];apply bool_decide_spec in S,R.
destruct(evaluate(q,_))as[o u]eqn:Q in E;injection E as ->_.
exact(H _(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S R))_ _ Q).
- injection E as -> ->_;pose proof(YJ _ _ Code _ _ At)as C;rewrite C in L;exact(Fn _ _ _ _ L(set_locals ls(dec_clock s))_ _ C B).
Qed.
End QbRa.
Module QAx.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN QJ Qo3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QlW Qaf QaMd QzF QbRa QPW QWx Qcu QQ Qao QAf Qba QaY Qa3.
Definition Yg84:list(exp 64):=[YZ3 0;YZ3 1;Var Local(strlit "av")].
Definition Yg85 {F}(s:state 64 F):=forall arg u,List.In arg Yg84 ->reached finish_body s(discard "stack_push"[arg])u ->exists ev,FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\YH ev/\YcMj u ev/\Ybn u ev 16<1024.
Theorem Yg86 {F}(s t:state 64 F)exn:mapped s ->Yg85 s ->evaluate(finish_body,s)<>(Some(Exception(strlit "EvmErr")exn),t).
Proof.
intros M Room;assert(C:code s=Yi)by exact(proj1 M).
assert(Push:forall arg,List.In arg Yg84 ->Yg7y finish_body s(discard "stack_push"[arg])).
{ intros arg I u At last err E;destruct(Room arg u I At)as(ev&Ev&Geo&Bound&Free).
assert(Mu:mapped u)by(split;[exact(YJ _ _ C _ _ At)|rewrite(YbJ _ _ _ _ At);exact(proj2 M)]).
destruct(YcMk u last _ ev err Mu Geo Ev Bound E)as(Full&_);lia. }
enough(All:Yg7y finish_body s finish_body)by exact(All s(reached_root _ _)t exn).
unfold finish_body at 2;cbn[Yh guestFn_finish_child body].
Ltac finish_safe F C Push:=first[solve[apply Yg7z;[exact C|apply Yf1c]] |solve[apply Push;cbv[Yg84 List.In YZ3];tauto] |apply Yg82;finish_safe F C Push|apply Yg80;[finish_safe F C Push|finish_safe F C Push] |apply Yg81;[finish_safe F C Push|finish_safe F C Push] |apply Yg83;[exact C|apply(@Yn2 F 16);vm_compute;reflexivity|finish_safe F C Push] |apply Yg7z;[exact C|apply(YBb _(@Yn2 F 16));vm_compute;reflexivity]].
finish_safe F C Push.
Qed.
End QAx.
Module Qg3.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Open Scope N_scope.
Import asm.
Import QPa QG QPO Qoz Qtb QbL QaB Qao Qak QBG.
Import list.
Import QsL Qkt QU5 QE6 QadW.
Import FrameIterationWork Qa4 QcR Qab Qcu QaB QdE Qcp Qih Qex QJ QN QG QbT Qap Qaz QT.
Import QrA QNB QaZ QaX QfW QRc QlE QfK Qgj QJ2.
  Lemma Yg87 {F}(s mid ep last:state 64 F):evaluate(YeC,YaX s)=(None,mid) ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybo,mid)=(None,last) ->~Ya last(strlit "go")(n2w 0) ->evaluate(QdE.epilogue_call,mid)=(None,ep) ->follows_route Yw7 YR s YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep).
Proof.
intros Sel Dn E Again Epi.
assert(On:eval mid YAh=Some(ValWord(n2w 1)))by(cbn[YAh Ybo YR Yh guestFn_run_frames body eval];rewrite Dn;reflexivity).
pose proof(branch_run YAh YHV panLang.Skip mid _ On)as Arm1.
change(evaluate(If YAh YHV panLang.Skip,mid)=(None,last))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite On in E;change(evaluate(YHV,mid)=(None,last))in E.
rewrite choose_child_shape in E;destruct(Ya2 _ _ _ _ E)as(z&Sk&Work);pose proof Sk as S0;rewrite evaluate_eqn in S0;injection S0 as<-.
destruct(Ya2 _ _ _ _ Work)as(ep' &Epi' &Do).
assert(Eq:ep'=ep)by(change(evaluate(QdE.epilogue_call,mid)=(None,ep'))in Epi';congruence);subst ep'.
assert(K:exists w,eval ep YlL=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=false).
{ change(evaluate(If YlL YoT Ygg,ep)=(None,last))in Do.
rewrite evaluate_eqn in Do;cbn[evaluate_body]in Do.
destruct(eval ep YlL)as[[[w]| | ]|]eqn:G;try discriminate Do.
exists w;split;[reflexivity|].
destruct(negb(bool_decide(w=n2w 0)))eqn:B;[exfalso;apply Again;exact(YbMr _ _ Do)|reflexivity]. }
destruct K as(w&G&B).
pose proof(branch_run YlL YoT Ygg ep w G)as Arm;rewrite B in Arm.
cbn[follows_route Yw7].
exists(Seq YeC Ybo),(YaX s);split;[reflexivity|split;[apply dec_run with(val:=ValWord(n2w 0));reflexivity|]].
exists Ybo,mid;split;[reflexivity|split;[apply seq_right_run;exact Sel|]].
exists YHV,mid;split;[reflexivity|split;[exact Arm1|]].
exists(Seq QdE.epilogue_call YWQ),mid;split;[reflexivity|split;[apply seq_right_run;rewrite evaluate_eqn;reflexivity|]].
exists YWQ,ep;split;[reflexivity|split;[apply seq_right_run;exact Epi|]].
exists Ygg,ep;split;[reflexivity|split;[exact Arm|]].
exists YHQ,(set_var(strlit "err2")(ValWord(n2w 0))ep);split;[reflexivity|split;[apply dec_run;reflexivity|]].
split;reflexivity.
Qed.
  Lemma Yg88 {F} root(start s t:state 64 F):code s=Yi ->reached root start YHQ s ->evaluate(YHQ,s)=(None,t) ->exists en,reached root start finish_body en/\child_run YHQ s finish_body en/\Yj en=Yj s/\ ((exists rv z,evaluate(finish_body,en)=(Some(panSem.Return rv),z) /\Yj t=Yj z/\clock t=clock z) \/ (exists exn z,evaluate(finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\YdCW root start z t exn/\clock t<=clock z)).
Proof.
intros C At E;rewrite evaluate_eqn in E;cbn[YHQ evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate E].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
pose proof(Yak _ _ _ _ _ _ _ _ _ C finish_decl L)as ->.
assert(Enter:QJ.entry_call s(strlit "finish_child")[]finish_body ls rt)by(exists[];auto).
set(en:=set_locals ls(dec_clock s))in*;exists en;split;[eapply reached_child;[exact At|eapply called_run;exact Enter]|split;[eapply called_run;exact Enter|split;[reflexivity|]]].
destruct(evaluate(finish_body,en))as[[res|]u]eqn:R in E;[destruct res as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _)in E;[discriminate E|injection E as<-];left;exists v,u;split;[exact R|split;reflexivity].
- destruct(bool_decide _)eqn:Tag in E;[apply bool_decide_spec in Tag;subst tag|discriminate E].
destruct(FLOOKUP(eshapes s)(strlit "EvmErr"))as[sh|]eqn:Sh in E;[|discriminate E].
destruct(_&&_)%bool eqn:Valid in E;[|discriminate E].
apply Bool.andb_true_iff in Valid as[V S];apply bool_decide_spec in V.
right;exists exn,u;split;[exact R|].
set(h:=set_var(strlit "err2")exn(set_locals(locals s)u))in*.
split;[exists h,t|exact(evaluate_clock _ _ _ _ E)].
split;[eapply reached_child;[exact At|eapply handler_run;[exact Enter|exact R|exact Sh|exact V|exact S]]|].
split;[reflexivity|split;[unfold h;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|auto]].
Qed.
Theorem Yg89 {F}(s t:state 64 F)k:code s=Yi ->evaluate(YR,s)=(None,t) ->YmD t ->YbH s t k ->exists mid ep en,reached YR s Ybo mid/\Yj mid=Yj s/\evaluate(YeC,YaX s)=(None,mid) /\ evaluate(QdE.epilogue_call,mid)=(None,ep) /\ follows_route Yw7 YR s YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep) /\ child_run YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en/\ reached YR s finish_body en/\Yj en=Yj ep/\ ((exists rv z,evaluate(finish_body,en)=(Some(panSem.Return rv),z) /\Yj t=Yj z/\clock t=clock z) \/ (exists exn z,evaluate(finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\YdCW YR s z t exn/\clock t<=clock z)).
Proof.
intros C Run On(mid&fin&j&Sel&Done&Frame&Finish&_&_).
destruct(YaB YE YR s)as(w&W).
destruct(Yahw _ _ _ _ _ _ _ Run W)as(v&last&b& [= <-] &Body&BW&End&_).
destruct(YPR _ _ _ _ _ Body BW)as(actual&jj&hh&Select&J&Fin&_).
change(evaluate(YeC,YaX s)=(None,actual))in Select;rewrite Sel in Select;injection Select as<-.
change(evaluate(Ybo,mid)=(None,last))in Fin;rewrite Finish in Fin;injection Fin as<-.
assert(At:reached YR s Ybo mid)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run with(val:=ValWord(n2w 0));reflexivity]|apply seq_right_run;exact Sel]).
assert(Again:~Ya fin(strlit "go")(n2w 0)).
{ intro G;destruct On as(a&Test&Nonzero);rewrite End in Test;pose proof(Ycy s fin(strlit "done") (strlit "go")_ ltac:(discriminate)G)as Bad;cbn[Yar eval]in Test;rewrite Bad in Test;injection Test as<-;contradiction. }
destruct(YbMy _ _ _ _ At Done Finish Again)as(ep&u&Epi&Hit&Call&Z).
assert(Cm:code mid=Yi)by(change(code(Yj mid)=Yi);rewrite Frame;exact C).
assert(Ce:code ep=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Epi)Cm)).
destruct(Yg88 _ _(set_var(strlit "err2")(ValWord(n2w 0))ep)u Ce Hit Call)as(en&Visit&Edge&Before&Result).
exists mid,ep,en;split;[exact At|split;[exact Frame|split;[exact Sel|split;[exact Epi|split;[exact(Yg87 s mid ep fin Sel Done Finish Again Epi)|split;[exact Edge|split;[exact Visit|split;[exact Before|]]]]]]]].
destruct Result as[(rv&z&Eval&Eq&Ck)|(exn&z&Raised& (h&last&CatchSite&He&Hlocal&Catch&Et) &Ck)].
- left;exists rv,z;split;[exact Eval|split;[rewrite End,Z;exact Eq|rewrite End,Z;exact Ck]].
- right;exists exn,z;split;[exact Raised|split;[exists h,last;split;[exact CatchSite|split;[exact He|split;[exact Hlocal|split;[exact Catch|rewrite End,Z;exact Et]]]]|rewrite End,Z;exact Ck]].
Qed.
End Qg3.
Module QZc.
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
Import QaG QJ QN QT Qao QQ ProtectedGlobal QcF Qko Qd2 SiteTracker Qaq QZ.
Import panSem.
Import Qko Qdu QpN.
Import QRU QQ2 QaG QN QT QQ QZ ProtectedGlobal Qaq Qas Qab Qao.
Import Qb5d Q9P QaP Q9F Qb5e Qb5f QaM Qd2 Qcf QcF Q2I QJ.
Import SiteTracker QsL QCJ.
Import lemmas.
Import QT QN Qao QaG Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QZ Qaq.
Import RunInvCont.
Import SiteEm QiP Qd2 PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaY QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import alist.
Import QT QN QQ QZ QfG QaG QaH QJ Qa4 QaR Qab.
Import Qao FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF Qaq.
Import extra.
Import Qub.
Import QQ2.
Import QPP QTK SiteTracker QFg QeL QsL QzF QZ Qao QaG Qaq QQ QN QT QJ Qab Qd2.
Import Qko QkC.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import QZ QaG Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qaq.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP Qd2.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC QaY Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu Qxv QCJ QHP.
Import Qko SiteTracker Qj0.
Import QZ Qeg Qd2.
Import Classical.
Import QbL Qkm Qo3.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows Qcf QnJ Qas Qg7.
Import Qau.
Import Qit QSM QaT QjN QCF QRz QRU QcF Qdu Qxv Qbs.
Import Qex QaH FrameIterationWork Qab.
Import QbZ QuX QFg.
Import SiteEm QiP Qd2 PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaY Qo7 Qbb QpC CoreSites3 Qr0 Qko Qf2.
Import QIB LinDom LinRel.
Import QEw.
Import QPP QsL QaG Qao QZ SiteTracker QbQz QJ QQ QT QN QzF ProtectedGlobal.
Import QaP QRo Qh8 Qbq Qaq QaX Qeg.
Import Q7S QbRZ Qcu.
Import ffi.
Import QT QN QJ Qo3 QaMd QzF QQ Qao Qa3 QZ.
Import Qcf QCF Qcu QAx QAf Qxv QaY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Fixpoint close(n:nat)(acc:list funname):list funname:=match n with O=>acc|S m=>close m(fold_left(fun a g=>fold_left(fun b f=>if existsb(fun h=>bool_decide(h=f))b then b else f::b)(callees(bodyof g))a)acc acc)end.
Definition finC:=close 12(callees finish_body).
Example finC_root_check:forallb(fun f=>existsb(fun h=>bool_decide(h=f))finC)(callees finish_body)=true.
Proof. vm_compute;reflexivity. Qed.
Example finC_closed_check:forallb(fun g=>forallb(fun f=>existsb(fun h=>bool_decide(h=f))finC)(callees(bodyof g)))finC=true.
Proof. vm_compute;reflexivity. Qed.
Example finC_nopush_check:forallb(fun g=>forallb(fun q=>negb(YZU(strlit "stack_push")q))(subs(bodyof g)))finC=true.
Proof. vm_compute;reflexivity. Qed.
Lemma in_finC f:existsb(fun h=>bool_decide(h=f))finC=true ->In f finC.
Proof. intros E;apply existsb_exists in E as(h&I&B);apply bool_decide_spec in B;subst h;exact I. Qed.
Lemma finC_root f:In f(callees finish_body) ->In f finC.
Proof. intros I;apply in_finC;exact(proj1(forallb_forall _ _)finC_root_check f I). Qed.
Lemma finC_closed g f:In g finC ->In f(callees(bodyof g)) ->In f finC.
Proof. intros Ig If;apply in_finC;exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)finC_closed_check g Ig)f If). Qed.
Lemma Yg8A(q:prog 64)f args:YN q f args ->YZU f q=true.
Proof. destruct q;cbn[YN YZU];try contradiction;intros[->_];apply bd_true;reflexivity. Qed.
  Lemma Yg8B {F}(s u:state 64 F)q args:code s=Yi ->reached finish_body s q u ->YN q(strlit "stack_push")args ->lreach finish_body s q u.
Proof.
intros Cs R Here;destruct(YdiB finish_body s finC Cs finC_root finC_closed q u R)as[L|(g&Ig&Iq)];[exact L|exfalso].
pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)finC_nopush_check g Ig)q Iq)as N.
cbv beta in N;rewrite(Yg8A q _ _ Here)in N;discriminate N.
Qed.
Theorem Yg8C {F}(fin:state 64 F)parent sp cap:mapped fin ->YH parent ->Yl fin parent 16=panSem.Word sp ->Yl fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 -> (forall q u args,lreach finish_body fin q u ->YN q(strlit "stack_push")args ->YF u parent/\Yl u parent 16=Yl fin parent 16/\Yl u parent 232=Yl fin parent 232) ->Yg85 fin.
Proof.
intros M Fr S0 C0 Room Lim Sites arg u I R.
assert(Here:YN(discard "stack_push"[arg])(strlit "stack_push")[arg])by(split;reflexivity).
destruct(Sites _ u[arg](Yg8B fin u _[arg](proj1 M)R Here)Here)as(Act&H16&H232).
exists parent;split;[exact Act|split;[exact Fr|split]].
- unfold YcMj,Ybn;rewrite H16,H232,S0,C0;lia.
- unfold Ybn;rewrite H16,S0;lia.
Qed.
End QZc.
Module QBP.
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
Import QJ QN QT Qao ProtectedGlobal QcF Qko Qck SiteTracker QZ.
Import panSem.
Import Qko Qdu QpN.
Import QRU QQ2 Qzt QU QN QT QZ ProtectedGlobal Qas Qab Qao.
Import Qb5d Q9P QaP Q9F Qb5e Qb5f QaM QcF Q2I QJ.
Import SiteTracker QsL QjD QCJ.
Import lemmas.
Import QT QN QU Qao Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import QZ.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import alist.
Import QT QN QZ QfG QaH QJ Qa4 QaR Qab QaA QU.
Import Qao FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF.
Import extra.
Import Qub.
Import QQ2.
Import QPP QTK SiteTracker QFg QeL QsL QjD QzF QZ Qao QN QT QJ QU Qab QaA.
Import Qko QkC.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QaA QKL QbL QsC Qc5 Qck QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel QHc LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import QZ Qeg.
Import Classical.
Import Qkm Qo3.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau QDN.
Import Qit QSM QaT QjN QCF QRz QRU QcF Qdu Qbs.
Import Qex QaH FrameIterationWork Qab.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qko.
Import QIB LinDom LinRel QHc.
Import QEw QPP QbQz QzF QaP QRo QsC QDU.
Import Qw5 Qow Qr0 QDy QHa ProtectedGlobal.
Import QPa QPO Qoz QbL QBG.
Import QT QN QU QdL Qqo Qa6 Qmk.
Import QZ Qj4 QfR Qao Qc5.
Import QE6 Qtb QJ QaA.
Import QCC QbRY Qh8 SiteTracker.
Import Qbq QaX Qcu Qeg Qck QjD.
Import Q7S QbRZ QU5 QsL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yg8D {F}(fin t:state 64 F)rv rec parent:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->Yl fin rec 0=panSem.Word parent ->evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->exists sn mid u,lreach(Yh guestFn_finish_child)fin YcE sn/\memory sn=memory fin/\globals sn=globals fin/\ Yj sn=Yj fin/\FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") /\ evaluate(YcE,sn)=(None,mid) /\lreach(Yh guestFn_finish_child)fin YNy mid/\ evaluate(YNy,mid)=(Some(panSem.Return rv),u) /\memory t=memory u/\clock t=clock u/\globals t=globals u/\ Ya sn(strlit "rec")rec/\Ya sn(strlit "parent")parent.
Proof.
intros Cur P0 E.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)fin)as P.
unfold Yh in E;cbn[guestFn_finish_child body]in E.
match type of E with evaluate(?bd,_)=_=>change(lreach(Yh guestFn_finish_child)fin bd fin)in P end.
assert(Exit:memory t=memory t/\clock t=clock t/\globals t=globals t)by exact(conj eq_refl(conj eq_refl eq_refl)).
do 11 peel_decl P E Exit.
destruct Exit as(MExit&CExit&GExit).
lazymatch type of E with evaluate(Seq ?q ?r,?st)=_=>change q with YcE in E,P;change r with YNy in E,P end.
destruct(YdA YcE YNy _ _ _(YbMd _ creation_prefix_returns)E)as(mid&Pre&After).
cbn[eval]in Ev;change(FLOOKUP(globals fin)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
lazymatch type of Ev1 with eval ?st _=Some _=>assert(Hst:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YFJ st rec 0 parent v1 Hst P0 Ev1)as ->;clear Hst end.
lazymatch type of Pre with evaluate(_,?st)=_=>exists st,mid end.
eexists;split;[exact(lrs _ _ _ _ _ _ P(l_seql _ _ _))|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|split;[exact Pre|split;[exact(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Pre))|split;[exact After|split;[exact MExit|split;[exact CExit|split;[exact GExit|split]]]]]]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals fin)(strlit "ev"));change(FLOOKUP(globals fin)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
  Theorem Yg8E {F}(mid u:state 64 F)rec parent previous ret:code mid=Yi ->Ya mid(strlit "rec")rec ->Ya mid(strlit "parent")parent ->Yl mid rec 8=panSem.Word previous ->evaluate(YNy,mid)=(Some(panSem.Return ret),u) ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Cm Rm Pm Mid Body'.
apply(YaXY _ _ _ mid _ _ _ Pm)in Body'.
set(pstate:=set_global(strlit "ev")(ValWord parent)mid)in*.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body';cbn[evaluate_body]in Body'.
lazymatch type of Body' with context[eval ?a ?e]=>destruct(eval a e)as[v|]eqn:Read in Body' end;[|discriminate Body'].
pose proof(YFJ pstate rec 8 previous v Rm Mid Read)as ->.
destruct(is_valid_value _ _ _ _)in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>destruct(Yb6i st last _ Cm Body')as(Gev&Gcur);rewrite Gev,Gcur end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
  End QBP.
Module QBK.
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
Import QT QN QU Qj4 QbL QsC QJ QDU QCl.
Import Qao Qw5 Qow Qr0 QDy QHa Qcl QdF QcV ProtectedGlobal QaA.
Import Parameters.
Import alignment.
Import QCC Qcl Qbu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque YuI YxP YIu YdGL strip_decs ld Y5C YYj.
  Local Lemma direct_decl_frame {F} name sh e p(s t:state 64 F)value:evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\ memory t=memory u/\ globals t=globals u.
Proof.
intros E;destruct(YdGG _ _ _ _ _ _ _ E)as(v&u&V&S&Run& ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.
Theorem Yg8F {F}(s t:state 64 F)rec ret:code s=Yi ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory s)rec 56)) /\ FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord(Y8(memory s)rec 48)).
Proof.
intros C Cc E.
destruct finish_fragments as(Fp&Dp&Xp&Np&Kr&Kp&Km&Kmm&Fq&Dq&Xq&Nq&Km' &Kmm' &Ft&Dt&Xt&Tail).
pose proof(Ybt s rec 48)as M48;pose proof(Ybt s rec 56)as M56.
set(m48:=Y8(memory s)rec 48)in*;set(m56:=Y8(memory s)rec 56)in*.
rewrite finish_body_shape in E.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as Hd2;destruct Hd2 as(v1&u1&V1&S1&E1&Dm1&Dg1);clear E.
cbn[eval]in V1;rewrite Cc in V1;injection V1 as<-.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as Hd3;destruct Hd3 as(v2&u2&V2&S2&E2&Dm2&Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as Hd4;destruct Hd4 as(v3&u3&V3&S3&E3&Dm3&Dg3);clear E2.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as Hd5;destruct Hd5 as(v4&u4&V4&S4&E4&Dm4&Dg4);clear E3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as Hd6;destruct Hd6 as(v5&u5&V5&S5&E5&Dm5&Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as Hd7;destruct Hd7 as(v6&u6&V6&S6&E6&Dm6&Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as Hd8;destruct Hd8 as(v7&u7&V7&S7&E7&Dm7&Dg7);clear E6.
lazymatch type of V7 with eval ?st _=_=>pose proof(YdGM st rec 48 v7 m48 ltac:(hw)V7 M48)as Eq7 end;subst v7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as Hd9;destruct Hd9 as(v8&u8&V8&S8&E8&Dm8&Dg8);clear E7.
lazymatch type of V8 with eval ?st _=_=>pose proof(YdGM st rec 56 v8 m56 ltac:(hw)V8 M56)as Eq8 end;subst v8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as Hd10;destruct Hd10 as(v9&u9&V9&S9&E9&Dm9&Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as Hd11;destruct Hd11 as(v10&u10&V10&S10&E10&Dm10&Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as Hd12;destruct Hd12 as(v11&u11&V11&S11&E11&Dm11&Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1(eq_trans Dm2(eq_trans Dm3(eq_trans Dm4(eq_trans Dm5(eq_trans Dm6(eq_trans Dm7(eq_trans Dm8(eq_trans Dm9(eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1(eq_trans Dg2(eq_trans Dg3(eq_trans Dg4(eq_trans Dg5(eq_trans Dg6(eq_trans Dg7(eq_trans Dg8(eq_trans Dg9(eq_trans Dg10 Dg11))))))))))).
rewrite Gend.
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Cw:code w=Yi)by exact C.
assert(Wcm:Ya w(strlit "child_mark")m48)by(unfold w;hw).
assert(Wcmm:Ya w(strlit "child_mem_mark")m56)by(unfold w;hw).
clearbody w.
assert(NRpre:forall(a b:state 64 F)x,evaluate(YuI,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(YuI,a)Np _ _ Bad x eq_refl)).
assert(NRev:forall(a b:state 64 F)x,evaluate(Y5C,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(Y5C,a)eq_refl _ _ Bad x eq_refl)).
assert(NRcont:forall(a b:state 64 F)x,evaluate(YYj,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(YYj,a)eq_refl _ _ Bad x eq_refl)).
assert(NRpost:forall(a b:state 64 F)x,evaluate(YxP,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(YxP,a)Nq _ _ Bad x eq_refl)).
pose proof(YdA YuI _ w _ _ NRpre E11)as Hd13;destruct Hd13 as(y1&A1&E12).
assert(Lk:forall key,keeps_local key YuI=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)by(intros key K;exact(YeN key(YuI,w)K None y1 A1(or_introl eq_refl))).
assert(Hcm:Ya y1(strlit "child_mark")m48)by(unfold Ya;rewrite(Lk _ Km);exact Wcm).
assert(Hcmm:Ya y1(strlit "child_mem_mark")m56)by(unfold Ya;rewrite(Lk _ Kmm);exact Wcmm).
pose proof(YdA Y5C _ y1 _ _ NRev E12)as Hd15;destruct Hd15 as(y2&A2&E13).
pose proof(YdA YYj _ y2 _ _ NRcont E13)as Hd16;destruct Hd16 as(y3&A3&E14).
pose proof(YcM1 _ _ _ _ A2)as Hd17;destruct Hd17 as(e2&_&Y2);pose proof(YcM1 _ _ _ _ A3)as Hd18;destruct Hd18 as(e3&_&Y3).
assert(Ly3:locals y3=locals y1)by(rewrite Y3,Y2;reflexivity).
pose proof(YdA YxP _ y3 _ _ NRpost E14)as Hd19;destruct Hd19 as(y4&A4&E15).
assert(Hcm4:Ya y4(strlit "child_mark")m48).
{ unfold Ya;rewrite(YeN _(YxP,y3)Km' None y4 A4(or_introl eq_refl));cbn[snd];rewrite Ly3;exact Hcm. }
assert(Hcmm4:Ya y4(strlit "child_mem_mark")m56).
{ unfold Ya;rewrite(YeN _(YxP,y3)Kmm' None y4 A4(or_introl eq_refl));cbn[snd];rewrite Ly3;exact Hcmm. }
assert(Cy4:code y4=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ A4)(eq_trans(evaluate_code_invariant _ _ _ _ A3)(eq_trans(evaluate_code_invariant _ _ _ _ A2)(eq_trans(evaluate_code_invariant _ _ _ _ A1)Cw)))).
pose proof E15 as E15'.
pose proof(Yrk _ _ _ _ _ _ E15)as Hd21;destruct Hd21 as(vs1&pc1&ls1&sh1&val1&z1&Ar1&Lr1&Cr1&E16).
pose proof(Yd9E _ _ _ _ _ _ _ _ _ _ _ _ E15' Ar1 Lr1 Cr1)as N1.
cbn[extra.OPT_MMAP eval]in Ar1;unfold Ya in Hcm4;rewrite Hcm4 in Ar1;injection Ar1 as<-.
rewrite Cy4 in Lr1;pose proof(YaCt pc1 ls1 sh1 y4 z1 m48 val1 Lr1 Cr1)as Hd22;destruct Hd22 as(Gz1&Mz1).
remember(set_locals(locals y4)z1)as y5 eqn:Y5.
assert(Cy5:code y5=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ N1)Cy4).
pose proof E16 as E16'.
pose proof(Yrk _ _ _ _ _ _ E16)as Hd23;destruct Hd23 as(vs2&pc2&ls2&sh2&val2&z2&Ar2&Lr2&Cr2&E17).
pose proof(Yd9E _ _ _ _ _ _ _ _ _ _ _ _ E16' Ar2 Lr2 Cr2)as N2.
cbn[extra.OPT_MMAP eval]in Ar2;rewrite Y5 in Ar2;cbn[set_locals locals]in Ar2;unfold Ya in Hcmm4;rewrite Hcmm4 in Ar2;injection Ar2 as<-.
rewrite Cy5 in Lr2;pose proof(YdGK pc2 ls2 sh2 y5 z2 m56 val2 Lr2 Cr2)as Hd24;destruct Hd24 as(Gz2&Mz2).
remember(set_locals(locals y5)z2)as y6 eqn:Y6.
assert(Cy6:code y6=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ N2)Cy5).
rewrite Tail in E17.
pose proof(Yrk _ _ _ _ _ _ E17)as Hd26;destruct Hd26 as(vs3&pc3&ls3&sh3&val3&z3&Ar3&Lr3&Cr3&E18).
rewrite Cy6 in Lr3;cbn[extra.OPT_MMAP eval]in Ar3;injection Ar3 as<-.
assert(Keeps:forall key,key=strlit "scratch_ptr" \/key=strlit "frame_mem_ptr" ->FLOOKUP(globals z3)key=FLOOKUP(globals y6)key).
{ intros key[->| ->];refine(YuO _ 6 _ _ _ _ ls3 sh3 Lr3(set_locals ls3(dec_clock y6))z3 _ Cy6 Cr3);vm_compute;reflexivity. }
rewrite evaluate_eqn in E18;cbn[evaluate_body eval]in E18;destruct(_<=?_)in E18;[injection E18 as _<-|discriminate E18].
cbn[globals set_locals empty_locals];split.
- rewrite(Keeps(strlit "frame_mem_ptr"))by auto;rewrite Y6;cbn[set_locals globals dec_clock set_clock];rewrite Gz2;rewrite FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[reflexivity|contradiction D;reflexivity].
- rewrite(Keeps(strlit "scratch_ptr"))by auto;rewrite Y6;cbn[set_locals globals dec_clock set_clock];rewrite Gz2;rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Y5;cbn[set_locals globals];rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[reflexivity|contradiction D;reflexivity].
Qed.
End QBK.
Module Qtp.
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
Import QaG QJ QT Qao QQ ProtectedGlobal QcF Qko SiteTracker QZ.
Import panSem.
Import Qko Qdu QG QpN.
Import QRU QQ2 QaG QT QQ QZ ProtectedGlobal Qas Qae Qab Qao.
Import Qb5d Q9P QaP Qbu Q9F Qb5e Qb5f QaM QcF Q2I QJ.
Import SiteTracker QsL QjD QCJ.
Import lemmas.
Import QT Qao QaG Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import QZ Qej.
Import QcQ RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import alist.
Import QG QT QQ QZ QfG QaG QaH QJ Qa4 QaR Qab.
Import Qao FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Qae Q2I QQ2 QcF.
Import extra.
Import Qub.
Import Qwe QQ2.
Import QPP QTK SiteTracker QFg QeL QsL QjD QuO QzF Qmo QZ Qta Qao QaG Qej QQ Qae QT QJ Qbu Qab.
Import QtH Qko QkC.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QaP Qao.
Import QZ QaG Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import Qej Quw PlacedSites.
Import QcQ Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qbu QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import Qkm Qo3.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau QDN.
Import Qit QSM QaT QjN QCF QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw.
Import QPP Qyh Qta SiteTracker QbQz Qbu QzF ProtectedGlobal.
Import QaP QJ3 QbE QtH QuO QbRS Qmo QB6 QRo Qwe Qh8.
Import Qeg.
Import Q7S Qae QcQ QbRZ Qbq QaR QaH Qbz Qa3 QaG QPa QPO Qoz Qtb QbL Qao QBG QQ.
Import QsL Qkt QU5 QjD QE6 QadW.
Import FrameIterationWork Qa4 QZ Qab Qcu Qex QJ QG QT.
Import QaX.
Import ffi.
Import QT QJ Qo3 QaMd QzF QQ Qao Qa3 QZ QjD QCF Qcu QAx QcQ Qbu.
Open Scope N_scope.
Local Opaque evaluate.
Definition YFp(fin:state 64 HostMemory.HostMemory)child rec parent prev:=exists(rd cp hp:word 64)(ew:word 64)(base sp cap fp:word 64), ((forall a,parent_watch parent prev a ->Yeq(w2n a)(globals fin))) /\ (mapped fin) /\ (FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child)) /\ (FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec)) /\ (memory fin rec=Word parent) /\ (Yl fin rec 0=panSem.Word parent) /\ (YH child) /\ (YH parent) /\ (w2n child+280<=w2n prev) /\ (w2n prev+104<=w2n parent) /\ (scratchStart<=w2n prev) /\ (Yg8 fin parent) /\ (Yl fin parent 144=panSem.Word rd) /\ (Yl fin parent 216=panSem.Word cp) /\ ((cp=n2w 0 \/w2n rd+w2n cp<=w2n prev)) /\ (Yn fin hp) /\ (w2n hp<=scratchStart) /\ (FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew)) /\ (Yl fin parent 8=panSem.Word base) /\ (Yl fin parent 16=panSem.Word sp) /\ (Yl fin parent 232=panSem.Word cap) /\ (w2n sp<w2n cap) /\ (w2n cap<=1024) /\ (w2n base+32*w2n cap<=w2n parent) /\ ((w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base)) /\ ((0<w2n(Y8(memory fin)rec 80) ->scratchStart<=w2n(Y8(memory fin)parent 24) /\ w2n(Y8(memory fin)parent 24)+w2n(Y8(memory fin)rec 72)<dimword 64)) /\ (holds(suspended_output parent rec)(memory fin)) /\ (Yae fin parent) /\ (FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp)) /\ (w2n fp<=w2n prev) /\ ((forall ds arm s len,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->YF ds parent -> (arm=Ykj \/arm=YlU) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin Ytj s ->eval s(YlD 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Y8(memory fin)rec 80) ->Yl s parent 24=Yl ds parent 24)) /\ ((forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent)) /\ ((forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart)) /\ ((forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrW mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16)) /\ ((forall ds v a,lreach(Yh guestFn_finish_child)fin Yeo ds ->evaluate(Yiw,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent)) /\ ((forall ds v a,lreach(Yh guestFn_finish_child)fin Yeo ds ->evaluate(Ydm,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent)) /\ (YqK fin child) /\ ((forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->evaluate(YcE,sn)=(None,mid) ->YqK mid child)) /\ ((forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Ydm x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->Yjl(set_locals ls(dec_clock x))parent(YAj parent prev) /\YvD x(YAj parent prev))).
  End Qtp.
Module QxK.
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
Import QJ QT Qao Qaa ProtectedGlobal QcF Qko SiteTracker QZ.
Import panSem.
Import Qko Qdu QpN.
Import QRU QQ2 QT QZ ProtectedGlobal Qas Qad Qab Qao.
Import Qb5d Q9P QaP Qbu Q9F Qb5e Qb5f QaM QcF Q2I QJ.
Import SiteTracker QsL QCJ.
Import lemmas.
Import QT Qao Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import QZ Qaa Qej.
Import QcQ RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 Qad SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import alist.
Import QT QZ QfG QaH QJ Qa4 QaR Qab.
Import Qao Qaa FrameIterationWork.
Import QaZ Qex Qcu QjJ QcB Qbs Qad Q2I QQ2 QcF.
Import extra.
Import Qub.
Import QQ2.
Import QPP QTK SiteTracker QFg QeL QsL QzF QZ Qao Qej QT QJ Qbu Qab.
Import Qko QkC.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qad.
Import Qej Quw PlacedSites.
Import QcQ Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qbu QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import QZ Qeg.
Import Classical.
Import Qkm Qo3.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau.
Import Qit QSM QaT QjN QCF QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz Qbu QzF ProtectedGlobal.
Import QaP QJ3 QbE QRo Qh8.
Import Qeg.
Import Q7S QcQ QbRZ Qad Qaa Qbq QaR QaH Qbz Qa3 QPa QPO Qoz Qtb QbL Qao QBG.
Import QsL Qkt QU5 QE6 QadW.
Import FrameIterationWork Qa4 QZ Qab Qcu Qex QJ QT.
Import QaZ QaX.
Import ffi.
Import Qo3 QaMd QzF QCF QAx Qgv Qdu QcF.
Import Qaqm Qw5 Qcu FrameIterationWork.
Import QaX QsL Qex Qa4.
Import QT QZ Qao Qa3 Qoa Qa6 QaZ Qbu QJ.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import Qaa QJ3 QbE Qej QcQ QaP.
Open Scope N_scope.
Section Cells.
Context {F:Type}(s t:state 64 F)(parent rec:word 64).
Hypothesis Hi:forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Hypothesis Keys:forall key,List.In key[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Hypothesis Fp:YH parent.
Hypothesis Rlo:scratchStart<=w2n rec.
Hypothesis Rhi:w2n rec+104<=scratchEnd.
Lemma Yg8G off:off<280 ->memory t(parent+n2w off)%w=memory s(parent+n2w off)%w.
Proof.
intros O;apply Hi;destruct Fp as(L&H&_).
assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;change(w2n Yy)with scratchStart;lia.
Qed.
Lemma Yg8H off:off<=104 ->memory t(rec+n2w off)%w=memory s(rec+n2w off)%w.
Proof.
intros O;apply Hi.
assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;change(w2n Yy)with scratchStart;lia.
Qed.
Lemma Yg8I:Yg8 s parent ->Yg8 t parent.
Proof.
intros(base&sp&cap&fp&top&R);exists base,sp,cap,fp,top;unfold Yl in*.
rewrite(Yg8G 8),(Yg8G 16),(Yg8G 232)by lia.
rewrite(Keys(strlit "scratch_ptr"))by(cbn;tauto);rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact R.
Qed.
Lemma Yg8J:Yae s parent ->Yae t parent.
Proof.
unfold Yae,Y8;intros R.
rewrite(Yg8G 24),(Yg8G 32),(Yg8G 40)by lia.
rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact R.
Qed.
Lemma Yg8K:holds(suspended_output parent rec)(memory s) ->holds(suspended_output parent rec)(memory t).
Proof.
apply holds_local;intros a C;destruct C as[(i&I& ->)|(i&I& ->)].
- apply Yg8G;destruct I as[<-|[<-|[]]];lia.
- apply Yg8H;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma Yg8L c:Yeq c(globals s) ->Yeq c(globals t).
Proof.
unfold Yeq;rewrite(Keys(strlit "scratch_ptr"))by(cbn;tauto);rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact(fun R=>R).
Qed.
End Cells.
End QxK.
Module QbRb.
Import QbQx QbQy QbQw QzJ QmN Qb97 QaQ Qae Qb4k Qb8g Qma QgC Q4y.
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
Import QN Qao QaP Qb0 Qos QbE QAc Qas Q97 Qc5 QLb QeC QfC QX4 Qcn.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qui Qab Qam QfK QaG QZ QJD Qjp Q1q QcI QxK Qad QbN Qaa Qbu QbQu QaK QnO.
Lemma Yg8M {F}(x s:state 64 F)child msg:YH child ->YkR x s -> (forall i,i=152 \/i=160 ->Yl s msg i=Yl x msg i) ->Ybh x child msg ->Ybh s child msg.
Proof.
intros Fr(Hi&_)Cells.
assert(E:forall i,i<=176 ->Yl s child i=Yl x child i).
{ intros i L;unfold Yl;apply Hi;change(w2n Yy)with scratchStart.
destruct Fr as(Lo&Top&_);assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia. }
unfold Ybh,Y8;unfold Yl in E,Cells;rewrite !E by lia;rewrite !Cells by auto;exact(fun H=>H).
Qed.
Import Qb3 QwD.
Lemma Yg8N {F}(x s:state 64 F)bs tx msg fence first p r:YkR x s ->Ycb x s bs tx msg fence first ->Ycx x bs tx msg fence first[(p,r)] ->YcF x p r ->Ykq x bs tx msg fence first p -> (forall a,Yev x p a ->w2n a<scratchStart ->memory s a=memory x a) ->Ycx s bs tx msg fence first[(p,r)] /\YcF s p r/\Ykq s bs tx msg fence first p.
Proof.
intros(High&_&D&Mono)Pres(owns&R&Seg)Full Log Low.
assert(K:forall a,Yev x p a ->memory s a=memory x a).
{ intros a A;destruct(N.lt_ge_cases(w2n a)scratchStart)as[L|H];[exact(Low a A L)|exact(High a H)]. }
split.
- exists owns;split;[exact(Pres owns R)|].
intros q u[Eq|[]]b len T;injection Eq as<- <-.
exact(Seg p r(or_introl eq_refl)b len(YfGq x s p r b len Full K T)).
- split;[exact(Yop x s p r Full D Mono K)|].
intros l data cap Slot Data Cap Small Heap.
destruct Full as(tab&keys&nodes&ord&max&size&stride&Tab&_).
assert(P:Yl x p 88=panSem.Word l).
{ rewrite<-Slot;unfold Yl;symmetry;apply K;left;exists tab;split;[exact Tab|now left]. }
assert(Hd:forall i,List.In i[0;8;16] ->Yl s l i=Yl x l i).
{ intros i I;unfold Yl;apply K;right;exists l;split;[exact P|exists i;auto]. }
rewrite Hd in Data,Cap by(cbn;auto).
destruct(Log l data cap P Data Cap Small Heap)as(B&X&T&O).
split;[exact B|exists X;exact(conj(Pres X T)O)].
Qed.
Section Parked.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let builder:=BuilderKeyBuffer buf.
Definition Yg8O(s:state 64 F):Prop:=Yfk bs pl rows n bo arr tx log builder msg fence first s/\ exists child rec parent previous kind message,Ya7 s child rec/\Yjk s rec parent previous kind message/\kind<>n2w 2/\ w2n child+280<=w2n parent/\YWm s parent/\YH parent/\ scratchStart<=w2n previous/\w2n previous+104<=w2n parent/\ Ybh s parent msg/\Yae s parent/\holds(suspended_output parent rec)(memory s) /\ Ycx s bs tx msg fence first[(parent,previous)] /\YcF s parent previous/\ YJ8 s parent bs pl rows n bo arr tx log builder msg fence first/\Yvl s parent fence/\ Ykq s bs tx msg fence first parent.
  Definition Yg8P(x:state 64 F):=forall owns,Y7 x bs tx msg fence first owns ->forall b len,owns b len ->YGK x tx log b len ->Yerc x log b len.
Definition Yg8Q(x:state 64 F):=Yfk bs pl rows n bo arr tx log builder msg fence first x/\ forall child rec parent previous kind message rest,YaH x child rec((parent,previous)::rest) ->Yjk x rec parent previous kind message ->kind<>n2w 2 ->Ybh x parent msg/\holds(suspended_output parent rec)(memory x) /\ Ykq x bs tx msg fence first parent/\ (forall b len,YeO x parent b len ->YGK x tx log b len \/Yf0j x tx log b len).
Definition Yg8R(x:state 64 F)address lo:=Yfk bs pl rows n bo arr tx log builder msg fence first x/\ forall child rec parent previous kind message rest,YaH x child rec((parent,previous)::rest) ->Yjk x rec parent previous kind message ->kind<>n2w 2 ->Ybh x parent msg/\holds(suspended_output parent rec)(memory x) /\ Ykq x bs tx msg fence first parent/\ (~packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->Yg5v x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->forall b len,YeO x parent b len ->YGK x tx log b len \/Yf0j x tx log b len).
Lemma Yg8S x address lo:Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->Yg8R x address lo ->Yg8Q x.
Proof.
intros Live(J&Fields);split;[exact J|].
intros child rec parent prev kind message rest Chain Link Kind.
destruct(Fields child rec parent prev kind message rest Chain Link Kind)as(L&O&R&Keep).
refine(conj L(conj O(conj R _))).
destruct(classic(packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo))as[Clear|Bad].
- intros b len Seg;left;exact(packet_journal x parent bs pl rows n bo arr tx log address builder msg fence first lo b len Clear(or_introl Seg)).
- apply(Keep Bad);destruct(Yg5w x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Live);tauto.
Qed.
Lemma Yg8T(start x s:state 64 F)child rec parent previous rest:Ywj start x bs tx msg fence first ->Yf0k x s bs tx msg fence first log ->YJW x s log ->Yg8P x ->YaH x child rec((parent,previous)::rest) ->YH parent ->scratchStart<=w2n previous -> (forall b len,YeO x parent b len ->YGK x tx log b len \/Yf0j x tx log b len) ->Ycx x bs tx msg fence first[(parent,previous)] /\YcF x parent previous/\ (forall a,Yev x parent a ->w2n a<scratchStart ->memory s a=memory x a).
Proof.
intros((_&X) &CR)Words Pass Seed Ch Fr Low Keep.
destruct(X child rec _ Ch)as((l&_& (_&Tl&_) &_) &_).
pose proof(Tl parent previous(or_introl eq_refl))as P.
pose proof(CR child rec _ Ch)as C.
split.
- apply(YfGx x bs tx msg fence first _ _ C).
intros q[Eq|[]];right;now left.
- split;[exact P|intros a A Small].
destruct C as(owns&Rt&Res).
pose proof Rt as(hp&os&fs&ws&H&_).
pose proof(Yfi x parent previous P)as Pair.
destruct(Yf8I x parent previous hp Pair H Fr a A)as[Bound|Bad];[|lia].
destruct(YK6 x parent previous hp a Pair Fr H A Bound)as(b&len&R&Cont).
destruct(Res parent previous(or_intror(or_introl eq_refl))b len R)as(Own&_).
destruct(Keep b len R)as[Sep|Clear];[|exact(Words owns Rt b len Own Clear a Cont)].
pose proof(Seed owns Rt b len Own Sep)as Gr.
destruct Rt as(h&old&fresh&warm&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds b len Own)as(Lo&Size&Fit).
refine(proj2(Pass b len(fun _=>False)Lo Size _ Gr)a Cont).
intros u Hu;unfold Yn in Ph,Hu;rewrite Ph in Hu;injection Hu as<-;exact Fit.
Qed.
Lemma Yg8U(start x ep s:state 64 F):YbZ start x ->Ywj start x bs tx msg fence first ->eval ep YlL=Some(ValWord(n2w 0)) ->Yj s=Yj ep ->YkR x s ->Ycb x s bs tx msg fence first ->YrV x s bs tx msg ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YbG s msg ->Yf0k x s bs tx msg fence first log ->YJW x s log ->Yg8P x ->Yg8Q x -> (Yg8O s/\ forall rc p,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rc) ->memory s rc=panSem.Word p -> (exists child prev rest,YaH x child rc((p,prev)::rest)) /\ forall b len,YcH s p b len ->YcH x p b len/\ exists owns,Y7 x bs tx msg fence first owns/\owns b len) \/exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Yl s rec 16=panSem.Word(n2w 2).
Proof.
intros(child&rec&tail&root&stack&Ex&N&Ch&Launch&Pk&ActiveBuf&fp&Fm&Buf)Head Test Same Protection Pres Replay Tables Order Words Pass Seed(Jx&Fields).
pose proof Protection as(Hi&Keys&_).
pose proof Ex as((Act&Cur& (ew&Empty) &Pl) &_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi&_)).
unfold YF in Act,Act1;rewrite Act in Act1;injection Act1 as<-;rewrite Cur in Cur1;injection Cur1 as<-.
assert(Keys4:forall k,List.In k[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->FLOOKUP(globals s)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
assert(Cs:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(cbn;tauto);exact Cur).
assert(Ce:FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec))by(change(FLOOKUP(globals(Yj ep))(strlit "cur_cont")=Some(ValWord rec));rewrite<-Same;exact Cs).
assert(Top:w2n rec+104<=scratchEnd)by(destruct Fr1 as(_&End&_);lia).
assert(R:forall i,i<=104 ->Yl s rec i=Yl x rec i).
{ intros i L;unfold Yl;apply Hi;change(w2n Yy)with scratchStart.
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite Yo by lia;lia. }
assert(Nz:Yl x rec 16<>panSem.Word(n2w 0)).
{ unfold YlL in Test;cbn[eval]in Test.
destruct(eval ep(Ybb(strlit "cur_cont")16))as[[[tag]| | ]|]eqn:L;try discriminate Test.
pose proof(YmF _ _ _ _(YdJ ep _ rec 16 Ce)L)as E.
change(Yl(Yj ep)rec 16=panSem.Word tag)in E;rewrite<-Same in E.
change(Yl s rec 16=panSem.Word tag)in E;rewrite R in E by lia.
intro Z;rewrite Z in E;injection E as<-;discriminate Test. }
destruct(Yg7D x root stack child rec tail N Ch Pk Nz)as(parent&prev&kind&message&rest& -> &Link&Nk&Fc&Ord&Gap&Fp&Gp&Bank).
destruct(classic(kind=n2w 2))as[Eq|Kind].
{ right;exists rec;split;[exact Cs|rewrite R by lia;rewrite<-Eq;exact(proj1(proj2(proj2 Link)))]. }
left.
destruct(Fields child rec parent prev kind message rest(conj Act(conj Cur Ch))Link Kind)as(ParentLinks&Out&Logx&Keep).
assert(Low:scratchStart<=w2n prev)by(destruct Fc as(L&_);lia).
destruct(Yg8T start x s child rec parent prev rest Head Words Pass Seed(conj Act(conj Cur Ch))Fp Low Keep)as(Cx&Fullx&LowKeep).
destruct(Yg8N x s bs tx msg fence first parent prev Protection Pres Cx Fullx Logx LowKeep)as(C&Full&Logs).
pose proof C as(owns& (hp&os&fs&ws&_&_&Limit&_&_&FM&MF&FH&_) &_).
assert(FS:w2n fence<=scratchStart)by(change(w2n hp<=scratchStart)in Limit;lia).
destruct(Yfz3 s bs pl rows n bo arr tx log builder msg fence first parent prev Fp Full FM FS Logs)as(Own&Floor).
pose proof(proj1(YfSK x x child parent prev rest Pl ltac:(lia)Bank(fun _ _=>eq_refl)(fun _ _=>eq_refl)))as PlP.
pose proof(YfzF x fp child rec parent prev rest Fm Buf)as PB.
assert(St:Ya7 s child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact Act|split;[exact Cs|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Yg8I x s child rec Hi Keys4 Fc Rlo Top Pl). }
assert(Lk:Yjk s rec parent prev kind message).
{ unfold Yjk;rewrite !R by lia;rewrite Hi by exact Rlo;exact Link. }
destruct(Replay(YRR x bs pl rows n bo arr tx log builder msg fence first Jx))as(Reads&Cells).
pose proof(Yg8M x s parent msg Fp Protection Cells ParentLinks)as Links.
assert(Active:Ybh x child msg).
{ destruct Jx as(_& (ev0&r0&a&b&_&_&_& (Ev&_) &_&_&ChildLinks) &_).
unfold YF in Ev;rewrite Act in Ev;now injection Ev as<-. }
pose proof(Yg5r s child rec bs pl rows n bo arr tx log builder msg fence first Tables Order Reads Fc Rlo Ord St(Yg8J x s child rec Hi Keys4 Fc Rlo Top ActiveBuf) (Yg8M x s child msg Fc Protection Cells Active))as Joint.
split.
2:{ intros rc p C0 P0;rewrite Cs in C0;injection C0 as<-.
rewrite(proj1 Lk)in P0;injection P0 as<-.
split;[exists child,prev,rest;exact(conj Act(conj Cur Ch))|intros b len Alloc].
assert(K:forall a,Yev x parent a ->memory s a=memory x a).
{ intros a A;destruct(N.lt_ge_cases(w2n a)scratchStart)as[L|H];[exact(LowKeep a A L)|exact(Hi a H)]. }
destruct Alloc as[T|(l&cap&Slot&Data&Cap&Small&Heap& ->)].
- pose proof(YfGq x s parent prev b len Fullx K T)as Old.
destruct Cx as(O&Rt&Seg);split;[now left|exists O;exact(conj Rt(proj1(Seg parent prev(or_introl eq_refl)b len Old)))].
- destruct Fullx as(tab&keys&nodes&ord&max&size&stride&Tab&_).
assert(P:Yl x parent 88=panSem.Word l).
{ rewrite<-Slot;unfold Yl;symmetry;apply K;left;exists tab;split;[exact Tab|now left]. }
assert(Hd:forall i,List.In i[0;8;16] ->Yl s l i=Yl x l i).
{ intros i I;unfold Yl;apply K;right;exists l;split;[exact P|exists i;auto]. }
rewrite Hd in Data,Cap by(cbn;auto).
split;[right;exists l,cap;auto 8|exact(proj2(Logx l b cap P Data Cap Small Heap))]. }
split;[exact Joint|exists child,rec,parent,prev,kind,message].
assert(Above:w2n child+280<=w2n parent)by lia.
refine(conj St(conj Lk(conj Kind(conj Above(conj _(conj Fp(conj Low(conj Gp(conj Links(conj _(conj _(conj C(conj Full(conj Own(conj Floor Logs))))))))))))))).
- apply Ydeu;exact(Yg8I x s parent rec Hi Keys4 Fp Rlo Top PlP).
- exact(Yg8J x s parent rec Hi Keys4 Fp Rlo Top PB).
- exact(Yg8K x s parent rec Hi Fp Rlo Top Out).
Qed.
End Parked.
End QbRb.
Module QbRc.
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
Import QT QN QU QQ QdL.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qqo Qa6 Qmk.
Local Opaque evaluate.
Import QZ Qj4 QfR.
Import alignment.
Local Opaque Yi.
Import Qao.
Import QsL QE6 Qtb QJ Qcu Qab QP8.
Import FrameIterationWork.
Import Qyh QqO QBm QzF QuO Qac Qmo QZ QbA4 QR7 QbA2 QVc QC5 QTD QbA3 QCc.
Theorem Yg8V {F} root(start s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first: (p=Ykj \/p=YlU) ->mapped s ->YH ev ->reached root start p s -> (forall f u,(f=Yiw \/f=Ydm) ->reached root start f s ->evaluate(f,s)=(None,u) ->(Yex u ev rec bs pl rows n bo arr tx log builder msg fence first/\ Yzp u ev bs pl rows n bo arr tx log builder msg fence first)) ->evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->exists q u,(q=YBc \/q=YuW) /\reached root start q u/\ (Yex u ev rec bs pl rows n bo arr tx log builder msg fence first/\ Yzp u ev bs pl rows n bo arr tx log builder msg fence first) /\evaluate(q,u)=(r,t).
Proof.
intros Which M Fr Site Keep Run Flow;destruct Which as[->| ->].
- rewrite failed_message_code in Run,Site.
destruct(Yqv Yiw _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as AtRoll.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Roll))as AfterRoll.
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqv YWO _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
pose proof(reached_child _ _ _ _ _ _ AfterRoll(seq_right_run _ _ _ _ Merge))as AfterMerge.
destruct(Yqv Yqz _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YoR,a)=(None,c)).
{ unfold YoR;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
exists YBc,c;split;[now left|split;[eapply reached_child;[exact AfterMerge|exact(seq_right_run _ _ _ _ Refund)]|split;[|exact End]]].
destruct(Keep _ a(or_introl eq_refl)AtRoll Roll)as(Ia&Va);split.
+exact(Ydf1 a c ev rec None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account).
+exact(Yf64 a c None ev _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account).
- destruct(Yqv Ydm _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Merge&End).
exists YuW,a;split;[now right|split;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Merge)]|split;[|exact End]]].
apply(Keep Ydm a(or_intror eq_refl));[eapply reached_child;[exact Site|apply seq_left_run]|exact Merge].
Qed.
Theorem Yg8W {F} root(start s t:state 64 F)p child ev rec r bs pl rows n bo arr tx log builder msg fence first: (p=Ykj \/p=YlU) ->mapped start ->mapped s ->YH ev ->Ya s(strlit "child")child ->reached root start p s ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yzp s ev bs pl rows n bo arr tx log builder msg fence first -> (forall f u,((f=Yiw/\ ~Yf66 s child) \/ (f=Ydm/\ ~Yf67 s child ev)) ->reached root start f s ->evaluate(f,s)=(None,u) ->Yex u ev rec bs pl rows n bo arr tx log builder msg fence first/\ Yzp u ev bs pl rows n bo arr tx log builder msg fence first) ->evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yex t ev rec bs pl rows n bo arr tx log builder msg fence first/\ Yzp t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Which M0 M Fr Ch At I V Changed Run Flow.
destruct(Yg8V root start s t p ev rec r bs pl rows n bo arr tx log builder msg fence first Which M Fr At)as(q&u&Q&Visit& [Iu Vu] &Result);try assumption.
{ intros f u[->| ->]Site E.
- destruct(classic(Yf66 s child))as[[A B]|No].
+split;[exact(YeWi s u child ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Ch A B I E)|exact(Yf68 s u ev child _ _ _ _ _ _ _ _ _ _ _ _ M Ch(conj A B)V E)].
+apply(Changed Yiw u);auto.
- destruct(classic(Yf67 s child ev))as[Empty|No].
+split;[destruct Empty as(Gap&logs&tab&L&T&LC&TC);exact(Yf65 s u child ev rec logs tab _ _ _ _ _ _ _ _ _ _ _ _ M Ch Fr Gap L T LC TC I E)|exact(Yf69 s u ev child _ _ _ _ _ _ _ _ _ _ _ _ M Fr(proj1(proj1 I))Ch Empty V E)].
+apply(Changed Ydm u);auto. }
exact(Yf61 u t q ev rec r _ _ _ _ _ _ _ _ _ _ _ _ Q(path_mapped _ _ _ _ M0 Visit)Fr Iu Vu Result Flow).
Qed.
End QbRc.
Module QbRd.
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
Import QU QQ Qc2 Qao Qa3 Qoa Qa6 QaZ QJ QaM Qbm.
Import alignment.
Import Qbu Qcl Qaa QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import QaG Qta Qaa QU QbE QSd Qcl Qej Qbm Qc2.
Lemma Yg8X {F}(s:state 64 F)parent size:mapped s ->YH parent ->YF s parent ->Yg8 s parent ->Ya s(strlit "out_size")size -> (size=n2w 0 \/eval s(YlD 128)=Some(ValWord(n2w 0)) \/ (Yae s parent/\exists off,Ya s(strlit "out_start")off/\ w2n off+w2n size<=w2n(Y8(memory s)parent 32))) ->YxU s scratchStart(w2n parent).
Proof.
intros M Fr Active Stack Size Cases;exists size;split;[exact Size|intros len Len].
destruct Cases as[->|[Zero|((fp&Fp&Low&Length&Capacity) &off&Off&Fit)]].
- left;apply N.min_0_l.
- rewrite Zero in Len;injection Len as<-;left;apply N.min_0_r.
- destruct Stack as(b&sp&cap&saved&top&_&_&_&_&_&_&_&_&Saved&_&Order&Roof).
rewrite Fp in Saved;injection Saved as<-.
set(base:=Y8(memory s)parent 24)in*.
right;exists base,off;split.
+exact(Ye4 s parent 24 base Active(Ycn s parent 24 M Fr ltac:(lia)eq_refl)(Ybt s parent 24)).
+split;[exact Off|].
assert(Add:w2n(base+off)%w=w2n base+w2n off).
{ rewrite<-(n2w_w2n off)at 1;apply Yo;pose proof(w2n_lt parent);lia. }
rewrite Add;lia.
Qed.
End QbRd.
Module QbRe.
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
Import QN QU Qao QQ QJ Qaa QaG QaP QuO Qb0 Qos QqO QbE QSd QzT QAc Qas.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbOU QbRc QbA9 QbRd QtH QdS QR7 QzF Qbu Qsy QZ QUX Qap Qaz QUD QB6 QRo Qmo Q8T.
Theorem Yg8Y {F}(head s u v:state 64 F)child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in Yfk bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybh s parent msg ->mapped u ->Ya u(strlit "child")child ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yae u parent ->holds(suspended_output parent rec)(memory s) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G u ->w2n child+280<=w2n parent -> (forall hp old fresh warm,YYq u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=Yfyz bs tx msg((old++fresh)++warm)parent fence in Yjl u parent P/\YvD u P) ->Ya u(strlit "out_start")(Y8(memory s)rec 72) ->Ya u(strlit "out_size")(Y8(memory s)rec 80) -> (p=Ykj \/p=YlU) ->evaluate(p,u)=(None,v) ->YxU v scratchStart(w2n parent).
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf SO View Pl Bo Gu Above Sites Hoff Hsize Which Arm.
pose proof View as View';injection View' as Mem Dom Be.
destruct SO as(Zero&_&Win).
assert(Valid:Yzp u parent bs pl rows n bo arr tx log builder msg fence first)by(left;unfold Yl;rewrite Mem;exact Zero).
assert(Prefix:forall f z,(f=Yiw \/f=Ydm) ->evaluate(f,u)=(None,z) ->Yex z parent previous bs pl rows n bo arr tx log builder msg fence first/\ Yzp z parent bs pl rows n bo arr tx log builder msg fence first/\Yf6N u z parent).
{ intros f z Case Run.
assert(Post:Yex z parent previous bs pl rows n bo arr tx log builder msg fence first/\ Yzp z parent bs pl rows n bo arr tx log builder msg fence first/\ (forall i,YnG i ->Yl z parent i=Yl u parent i)).
{ destruct Case as[->| ->].
- destruct(YaB YE Yiw u)as(k&W).
destruct(Yf6M s u z child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Run W)as(_&_&Iz&Vz&High&_).
split;[exact Iz|split;[exact Vz|]].
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
intros i Off;unfold Yl;rewrite Mem;apply High;destruct Off as[->|[->| ->]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Yfz0 head u z child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Fr Above Name Active Pl Bo Gu Sites Run)as(_&Iz&Fields).
split;[exact Iz|split].
+left;rewrite Fields by(unfold YBp;cbn;tauto);unfold Yl;rewrite Mem;exact Zero.
+intros i Off;apply Fields;destruct Off as[->|[->| ->]];unfold YBp;cbn;tauto. }
destruct Post as(Iz&Vz&B);split;[exact Iz|split;[exact Vz|split;[exact B|]]].
apply(Yjs u z parent);[|exact B].
exact(pre_keys f u z None(proj1 M)ltac:(destruct Case as[->| ->];cbn;tauto)Run _(or_introl eq_refl)). }
destruct(Yf6Q u v p parent previous None bs pl rows n bo arr tx log builder msg fence first Which M Fr Prefix Arm(or_introl eq_refl))as(Fields&Transfer).
assert(Pair:Yex v parent previous bs pl rows n bo arr tx log builder msg fence first/\Yzp v parent bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yg8W p u u v p child parent previous None bs pl rows n bo arr tx log builder msg fence first Which M M Fr Name(reached_root _ _)Active Valid _ Arm(or_introl eq_refl)).
intros f z Case _ Run;destruct(Prefix f z ltac:(tauto)Run)as(A&B&_);auto. }
destruct Pair as(((Ev&Cur&Emp&StackP) &Handles) &Vw).
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals u)key).
{ intros key Keys;refine(Ymy key p _ u v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
apply(Yg8X v parent(Y8(memory s)rec 80) (YI _ _ _ _ Arm M)Fr Ev StackP).
- unfold Ya;rewrite Words by auto;exact Hsize.
- destruct Win as[Z|Fit];[now left|right;right;split;[exact(Transfer Buf)|]].
exists(Y8(memory s)rec 72);split;[unfold Ya;rewrite Words by auto;exact Hoff|].
unfold Y8;unfold Yl in Fields;rewrite Fields by(unfold YnG;auto);rewrite Mem;exact Fit.
Qed.
End QbRe.
Module QbRf.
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
Import QT QN QU QdL.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qqo Qa6 Qmk.
Local Opaque evaluate.
Import QZ Qj4 QfR.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qc5 QsL QE6 QjD Qtb QJ Qcu Qab QP8 Qcl Qbu.
Theorem Yg8Z {F} (s t:state 64 F)child rec parent previous kind msg result:result<>Error ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->Yjk s rec parent previous kind msg ->kind<>n2w 2 ->evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->exists(u last:state 64 F),reached finish_body s Yeo u/\FLOOKUP(globals u) (strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord previous) /\ Ya u(strlit "child")child/\ Ya u(strlit "kind")kind/\ Ya u(strlit "msg")msg/\ Yj u=Yj(YfO s parent previous) /\ evaluate(Yeo,u)=(Some result,last) /\ Yj last=Yj t/\ code u=code s/\ memaddrs u=memaddrs s/\ Ya u(strlit "child_mark")(Y8(memory s)rec 48) /\ Ya u(strlit "child_mem_mark")(Y8(memory s)rec 56) /\ Ya u(strlit "out_start")(Y8(memory s)rec 72) /\ Ya u(strlit "out_size")(Y8(memory s)rec 80) /\ (forall flag,Yl s rec 64=panSem.Word flag ->Ya u(strlit "new_account_charged")flag).
Proof.
intros OK Rec Child(Parent&Prev&Kind&Msg)NotCreate E.
pose proof(reached_root finish_body s)as Path.
destruct(YbNz _ _ _ _ _ _ _ _ _ OK Path E)as(r&z&R&Step&Body&M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YbNz _ _ _ _ _ _ _ _ _ OK Path Body)as(c&z' &C&Step&Body' &M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yl s rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac read_saved_binding rec E i cell site ok:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YbNz _ _ _ _ _ _ _ _ _ ok site E)as(val&z&V&Step&T&Mem);clear site;rename Step into site;lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YFJ st rec i _ val H cell V)as Eq;subst val;clear H V end;clear E;rename T into E.
read_saved_binding rec Body' 0 P0 Path OK. read_saved_binding rec Body' 16 Kind Path OK. read_saved_binding rec Body' 40 Msg Path OK.
destruct(YbNz _ _ _ _ _ _ _ _ _ OK Path Body')as(refund&rz&ReadRefund&Step&RefundBody&RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yl s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YFJ st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
read_saved_binding rec Body' 48(Ybt s rec 48)Path OK.
read_saved_binding rec Body' 56(Ybt s rec 56)Path OK.
read_saved_binding rec Body' 72(Ybt s rec 72)Path OK.
read_saved_binding rec Body' 80(Ybt s rec 80)Path OK.
do 1(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YbNz _ _ _ _ _ _ _ _ _ OK Path Body')as(val&z&_&Step&T&Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\ Ya entry(strlit "kind")kind/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
assert(Skip:eval entry(Cmp Equal(Var Local(strlit "kind")) (Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
assert(Pre:evaluate(YcE,entry)=(None,entry)).
{ unfold YcE;cbn[drop_declarations Yh guestFn_finish_child body];rewrite evaluate_eqn;cbn[evaluate_body];rewrite Skip;change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity. }
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) =_=>change q with YcE in Body';pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run YcE rest entry entry Pre))as Visit end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,Pre in Body';rename Body' into After.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(YbO0 _ _ _ rest entry _ _ OK After)as(u&SetEv&Next);pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ SetEv))as V1 end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite P in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as<-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(YbO0 _ _ _ rest ps _ _ OK Next)as(d&SetRec&Dispatch);pose proof(reached_child _ _ _ _ _ _ V1(seq_right_run _ _ _ _ SetRec))as V2 end.
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e)as[v|]eqn:Read in SetRec end;[|discriminate SetRec].
pose proof(YFJ _ rec 8 previous v Re Prev Read)as ->.
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as<-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
all:try solve[unfold Ya;cbn[set_kvar set_global set_globals locals];unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
intros flag W;unfold Ya;cbn[set_kvar set_global set_globals locals];unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite(Refund flag W);reflexivity.
Qed.
End QbRf.
Module QbRg.
Import Qb8W Qb8V.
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
Import QN Qao QQ QaP Qb0 Qos QqO QbE QzT QAc Qas QbOU QdS QZ QT QbRe Q97 QbRf QP8 Qc5 QLb Qcu QeC QfC QX4 Qcn Qb8P Q2P QsB Qds Qb2.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Yg8a {F}(head s t:state 64 F)child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->Ya7 s child rec ->Yjk s rec parent previous kind message ->kind<>n2w 2 ->w2n child+280<=w2n parent ->YWm s parent ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybh s parent msg ->Yae s parent ->holds(suspended_output parent rec)(memory s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ycx s bs tx msg fence first[(parent,previous)] ->YcF s parent previous ->YJ8 s parent bs pl rows n bo arr tx log builder msg fence first ->Yvl s parent fence -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->G t.
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Run.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg8Z s t child rec parent previous kind message result OK(proj1(proj2 Stack))(proj1 Stack)Link Kind Run)as(u&last&At&Ev&Cur&Ch&Ki&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yjb) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yv2;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yex u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YR2 s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yae u parent).
{ apply(Yjs s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous));unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGm;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcF u parent previous).
{ apply(Yop s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvl u parent fence)by(unfold Yvl,Yl;rewrite Mem;exact Floor).
pose proof(Y9B u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Gl:G last).
{ refine(Yfz1 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop finish_body s s u last kind child parent previous rec result(w2n parent)Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Ev Iu Bu SO View Pl Bo Gu Ki Kind At ltac:(change(dimword 64)with 18446744073709551616;lia)_ Above Sites Flow Dispatch).
intros p v Which _ Arm.
exact(Yg8Y head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm). }
split.
- eapply Yezq;[exact(eq_sym End)|exact(proj1 Gl)].
- exact(Yf0H bs pl bo msg tx head last t(f_equal(@memory _ _) (eq_sym End))(proj2 Gl)).
Qed.
End QbRg.
Module QbRh.
Import QaE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QZ.
Import asm.
Import QQ Qae Qau Qat QZ.
Import alignment.
Import QoL Qb8b QbC Qdi QkJ QeG Qau Qat Qbh QaC Qbl Qa0 QZ QaT Qao.
Import Parameters.
Import Qvx QzJ Qb8c QP6.
Theorem Yg8b {F}(s t:state 64 F)child ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:mapped s ->Ya s(strlit "child")child ->YH child ->w2n log+YP<=w2n tx ->Ykf s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->Yky s msg 152 ->Yky s msg 160 ->Yl s child 168=Yl s msg 152 ->Yl s child 176=Yl s msg 160 ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->Ykf t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros M Ch Fr After Live L152 L160 C168 C176 Run.
pose proof Live as(_& (_&_&_&_&_&_&RT&_) &_).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len)by auto.
pose proof RT as(hp&old&fresh&warm&Hp&Al&Lim&BsTx&TxF&FM&MF&FH&Bs&Ts&Bo&Bf&Bw&G&U&OB).
unfold message_access_rows in Bw.
inversion Bw as[|xA wA lA wl RepA Bw2];subst.
inversion Bw2 as[|xK wK lK wl2 RepK Bw3];subst.
inversion Bw3;subst.
set(members:=(old++fresh)++[wA;wK])in*.
assert(Layout:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh[wA;wK]).
{ refine(conj Hp(conj Al(conj Lim(conj BsTx(conj TxF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bo(conj Bf(conj Bw(conj(Yf0W s hp _ _ _ Cover G)(conj U(fun b len X=>OB b len(Cover b len X))))))))))))))))). }
assert(IA:List.In wA members)by(apply in_or_app;right;left;reflexivity).
assert(IK:List.In wK members)by(apply in_or_app;right;right;left;reflexivity).
assert(Ne:Yq wA<>Yq wK)by exact(Yf0Z _ _ _ U).
pose proof RepA as((_&SA0) &_&_);pose proof RepK as((_&SK0) &_&_);cbn[record_offset]in SA0,SK0.
destruct(L152 hp Hp)as(r1&S1&T1).
assert(E1:r1=wA).
{ apply(Yf0Y members);[exact U| |exact IA|].
- exact(Yebs s bs pl rows n bo arr tx log _ msg fence first hp old fresh[wA;wK]msg 152 176 r1 Layout ltac:(cbn;tauto)S1(proj1 T1)).
- rewrite S1 in SA0;injection SA0 as E;exact E. }
subst r1.
destruct(L160 hp Hp)as(r2&S2&T2).
assert(E2:r2=wK).
{ apply(Yf0Y members);[exact U| |exact IK|].
- exact(Yebs s bs pl rows n bo arr tx log _ msg fence first hp old fresh[wA;wK]msg 160 176 r2 Layout ltac:(cbn;tauto)S2(proj1 T2)).
- rewrite S2 in SK0;injection SK0 as E;exact E. }
subst r2.
assert(SA:Yl s child 168=Word(Yq wA))by(rewrite C168;exact S1).
assert(SK:Yl s child 176=Word(Yq wK))by(rewrite C176;exact S2).
pose proof(Yf0b s hp wA child Fr(proj1 T1)Lim)as K176.
destruct(Yf0S s t child ret hp owns members wA wK M Ch G U IA IK Ne T1 T2 SA SK K176 Run)as(Gt&TAt&TKt&Dt&Bt&Keep&Keys).
pose proof(Yf0T s t child ret hp owns members wA wK M Ch G IA IK Ne T1 T2 SA SK K176 Run)as W.
assert(Hpt:Yn t hp)by(unfold Yn in*;rewrite Keys by(cbn;tauto);exact Hp).
assert(Bst:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Keys by(cbn;tauto);exact Bs).
assert(Tst:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Keys by(cbn;tauto);exact Ts).
assert(Ht0:forall hp0,Yn t hp0 ->hp0=hp)by(intros hp0 H0;unfold Yn in*;rewrite Hpt in H0;inversion H0;reflexivity).
assert(Fit80:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Fit72:w2n tx+72<=dimword 64)by(pose proof(w2n_lt fence);lia).
assert(Fit176:w2n msg+176<=dimword 64)by(pose proof(w2n_lt first);lia).
assert(OwnBs:owns bs 80)by(apply Cover;left;left;left;auto).
assert(OwnTx:owns tx 72)by(apply Cover;left;right;auto).
assert(OwnMsg:owns fence(w2n first-w2n fence))by(apply Cover;right;split;reflexivity).
assert(Fbs:YoL s t bs 80)by(split;[exact Dt|intros a C;exact(Keep bs 80 a OwnBs C)]).
assert(Ftx:YoL s t tx 72)by(split;[exact Dt|intros a C;exact(Keep tx 72 a OwnTx C)]).
assert(Fmsg:YoL s t msg 176).
{ split;[exact Dt|intros a C;apply(Keep fence(w2n first-w2n fence)a OwnMsg);unfold YC in*;lia]. }
assert(Bot:List.Forall2(YaV t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 Fit80);[|exact Fbs|exact Bo].
intros row Irow;apply in_app_or in Irow as[Old|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ Old)|reflexivity]. }
assert(Bft:List.Forall2(YaV t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 Fit72);[|exact Ftx|exact Bf].
intros row Irow;unfold tx_rows in Irow;cbn[List.In]in Irow;repeat destruct Irow as[<-|Irow];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Bwt:List.Forall2(YaV t msg)message_access_rows[wA;wK]).
{ apply(transfer_table_bindings s t msg _ _ 176 Fit176);[|exact Fmsg|exact Bw].
intros row Irow;cbn[message_access_rows List.In]in Irow;destruct Irow as[<-|[<-|[]]];cbn;lia. }
assert(New:Yg0 t bs pl rows n bo arr tx log builder msg fence first hp old fresh[wA;wK]).
{ exact(conj Hpt(conj Al(conj Lim(conj BsTx(conj TxF(conj FM(conj MF(conj FH(conj Bst(conj Tst(conj Bot(conj Bft(conj Bwt(conj Gt(conj U OB))))))))))))))). }
destruct Live as(prior& (rn&L&Live) &Floor).
refine(Yf2P s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh[wA;wK]L(ex_intro _ prior(conj(ex_intro _ rn Live)Floor))Layout New(N.le_refl _)After Dt Bt(fun k I=>Keys k ltac:(cbn in I|-*;tauto)) (fun a=>Keep tx 72 a OwnTx) (fun a=>Keep log YP a ltac:(apply Cover;left;left;right;right;right;left;right;split;reflexivity))_).
intro Ext.
destruct(Ext hp old fresh[wA;wK]Layout)as(Gr&Sep).
assert(Cold:forall q,List.In q(L++fresh) ->forall b len cell,YV q b len ->YC b len cell ->memory t cell=memory s cell).
{ intros q I.
assert(Q:List.In q(L++members)).
{ apply in_or_app;apply in_app_or in I as[I|I];[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Diff:forall z,List.In z[wA;wK] ->Yq q<>Yq z).
{ intros z Z;apply in_app_or in I as[I|I].
- apply(Sep q z I);apply in_or_app;now right.
- apply(Yf0a(old++fresh)[wA;wK]q z U);[apply in_or_app;now right|exact Z]. }
exact(Yf0X _ _ wA wK q W(proj2 Gr q wA Q(in_or_app _ _ _(or_intror IA))(Diff wA ltac:(now left))) (proj2 Gr q wK Q(in_or_app _ _ _(or_intror IK))(Diff wK ltac:(right;now left)))). }
split;[|exact Cold].
intros h o f w Lay.
pose proof Lay as(H&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&G2&_).
rewrite(Ht0 h H)in*.
assert(O:o=old).
{ apply(Yzk t bs _ hp hp o old Bl Bot);intros q I; [refine(proj1(proj1 G2 q _))|refine(proj1(proj1 Gt q _))];apply in_or_app;left;apply in_or_app;now left. }
assert(Ff:f=fresh).
{ apply(Yzk t tx _ hp hp f fresh Tr Bft);intros q I; [refine(proj1(proj1 G2 q _))|refine(proj1(proj1 Gt q _))];apply in_or_app;left;apply in_or_app;now right. }
assert(Ww:w=[wA;wK]).
{ apply(Yzk t msg _ hp hp w[wA;wK]Wa Bwt);intros q I; [refine(proj1(proj1 G2 q _))|refine(proj1(proj1 Gt q _))];apply in_or_app;now right. }
subst o f w;split;[split;[|exact(proj2 Gr)]|exact Sep].
intros q I;apply in_app_or in I as[I|I];[|exact(proj1 Gt q I)].
destruct(proj1 Gr q(in_or_app _ _ _(or_introl I)))as((Base&Width&Wide&Rep) &Apart).
split;[|exact Apart];split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yma s t hp hp _ _ _(table_lanes q)_ Rep(N.le_refl _)Width eq_refl Dt Bt).
exact(Cold q(in_or_app _ _ _(or_introl I))).
Qed.
End QbRh.
Module QbRi.
Import Qcs.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QSU QIv QOP Q2I QbD QaU QaG QbK QN QT QJ Qac QQ QaE Qng ProtectedGlobal QcF Qaq QaC Qas Qjh Qp8 QnA QbJ Qae Qad Qao.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QzJ Qb4g QjN QfP QU0 Qaj Qxv Q9F.
Theorem Yg8c {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:Ykf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->memory y=memory x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ykf y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Live Mem Dom Byt Keys Before After.
pose proof Live as(pr0& (rn0&L0&N0&C0&D0&T0&R&O0) &_).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
apply(YerS x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live);[|apply Keys;cbn;tauto..|exact Before|exact After].
constructor;try assumption.
- unfold Yn in*;rewrite Keys by(cbn;tauto);exact H.
- split;[lia|exact Lim].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _;rewrite Mem;reflexivity.
Qed.
Lemma Yg8d {F} root(start:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo de dv:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall x dst v,reached root start(panLang.Store de dv)x ->Ykf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->eval x de=Some(ValWord dst) ->eval x dv=Some v ->forall y,w2n y+8<=w2n Yy ->misses_words y dst(flatten v)) ->Yej root start(fun x=>Ykf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo)(panLang.Store de dv).
Proof.
intros Before After Placed x r z At L E Flow.
destruct r as[res|];[destruct res;cbn in Flow;try contradiction;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;discriminate E|].
destruct(YeTF x z de dv E)as(Lc&G&C&Keep).
pose proof L as(pr0& (rn0&L0&N0&C0&D0&T0&R&O0) &_).
pose proof R as(hp&old&fresh&warm&Hp&Al&Lim&_).
apply(YerS x z hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L);[|rewrite G;reflexivity..|exact Before|exact After].
constructor;try assumption.
- unfold Yn;rewrite G;exact Hp.
- split;[lia|exact Lim].
- rewrite G;reflexivity.
- rewrite G;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ E)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))).
- intros a Ba;apply Keep;intros dst v De Dv;exact(Placed x dst v At L De Dv a ltac:(change(w2n hp<=w2n Yy)in Lim;lia)).
Qed.
Theorem Yg8e {F} root(start:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo site args:mapped start ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YcR root start(fun x=>Ykf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo)site(strlit "state_restore")args.
Proof.
intros Ms Tx Ord Low Regs Before After s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof(YebX s args p ls rt(proj1 M)En)as ->.
destruct r as[[| | | |v|tag exn|evt]|];cbn in Fin;try contradiction.
- destruct(Y4H _ _ _ Run)as(w&W&_& ->).
apply(YW4 w(empty_locals w)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _);[reflexivity|].
match type of W with witer _ _ ?st _=>set(e:=st)in W end.
destruct(YW4 s e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)as(prior& (rn&L&N&Cap&D&T&R&O&E&Cv) &Floor).
exists prior;split;[|exact Floor].
assert(Me:mapped e)by exact M.
exact(YerV e w tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
- subst tag;exfalso.
refine(Yj1(Yh guestFn_state_restore,set_locals ls(dec_clock s))(proj1 M)_ _ _ Run exn eq_refl).
exact(Ysy s _ args _ ls rt(proj1 M)En restore_quiet).
Qed.
Import Q9j QfM SiteTracker Qbp.
Local Definition binding_check f:=forallb(fun k=>globals_check k(routine_keeps_global k 6)(YoE f))YetX.
Local Example nonjournal_finish:forallb(fun f=>match YA8 f with|finish_other=>true|_=>binding_check f end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64) (builder:builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>Ykf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Lemma Yg8f(x y:state 64 F):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Proof.
intros Before After E D B L;apply(Yg8c x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(f_equal fst E)D B);[|exact Before|exact After].
intros k _;rewrite(f_equal snd E:globals y=globals x);reflexivity.
Qed.
Definition Yg8g:= (forall site f args x body ls rt r z,finish_allow f=true ->lreach root start site x ->YN site f args ->P x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->match YA8 f with|finish_free=>True|finish_other=>f<>strlit "state_restore" ->P z|_=>YQz x f args end) /\ (forall de dv x,Yebb(panLang.Store de dv)=true ->lreach root start(panLang.Store de dv)x ->P x ->exists ev,YF x ev/\YH ev).
Theorem Yg8h:mapped start ->empty_word start ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yg8g ->ProofBatch0063.QfM.Yxz root start P(Yh guestFn_finish_child).
Proof.
intros M Empty Tx Ord Low Regs Before After(Calls&Stores).
refine(YetW root start P M(fun x y=>Yg8f x y Before After) (fun s t E=>YW4 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E)_ _ _).
- intros k e K x r z Visit L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|contradiction].
apply(Yg8c x(set_global k v x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L eq_refl eq_refl eq_refl);[|exact Before|exact After].
intros key I;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity];destruct K as[->| ->];cbn in I;repeat destruct I as[I|I];try contradiction;injection I as I;discriminate I.
- intros de dv H x r z Visit Live E Flow.
refine(Yg8d(panLang.Store de dv)x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo de dv Before After _ x r z(reached_root _ _)Live E Flow).
intros u dst val At L Dst Val a Below.
destruct(Ya5 _ _ _ _ At)as[(_& <-)|(q&m&Edge&_)];[|inversion Edge].
destruct(Stores _ _ _ H Visit L)as(ev&Ev&Fr);destruct(YrS _ _ _ _ _(Yaa _ _ _ _ Visit)Empty)as(empty&Name).
cbn[Yebb]in H;destruct(Yj6 de)as[k|]eqn:Off in H;[|discriminate H].
assert(Word:w2n k<280/\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YXL _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(Ydh2 _ _ _ Name _ Val)]. }
destruct Word as(Offset&w& ->);rewrite(Yd9H x de k ev dst Off Ev Dst).
cbn;split;[apply(Yq3 ev(w2n k)a Fr Offset);change(w2n a+8<=scratchStart)in Below;lia|exact Logic.I].
- intros site f args Pick Here x body ls rt r z At L En Run Flow.
pose proof(Yaa _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Mx.
pose proof(Calls site f args x body ls rt r z Pick At Here L En Run Flow)as Site.
destruct(decide(f=strlit "state_restore"))as[->|Other].
{ exact(Yg8e root start bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo site args M Tx Ord Low Regs Before After x body ls rt r z Path L En Run Flow). }
destruct(classic(YA8 f=finish_other))as[Special|Standard].
{ rewrite Special in Site;exact(Site Other). }
assert(Layout:YQz x f args).
{ destruct(YA8 f)eqn:Kind;try contradiction;try exact Site.
unfold YQz;rewrite Kind;exact Logic.I. }
pose proof(YetR x z f args body ls rt r Mx(YrS _ _ _ _ _ Path Empty)En Layout Run Flow)as S.
destruct S as(Keys&Words);pose proof Pick as Choice;unfold finish_allow,QOP.finish_allow in Choice;apply existsb_exists in Choice as(g&In&Same);apply bool_decide_spec in Same;subst g;pose proof(proj1(forallb_forall _ _)nonjournal_finish f In)as Static;change(match YA8 f with finish_other=>true|_=>binding_check f end=true)in Static;assert(Bind:binding_check f=true)by(destruct(YA8 f);try exact Static;contradiction);apply(YerT bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After(set_locals ls(dec_clock x))z body r(YW4 x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L)Run); [intros key I;apply Keys;cbn in I|-*;tauto|intros key I;pose proof(proj1(forallb_forall _ _)Bind key I)as Checked;rewrite<-(YEW x f args body ls rt(proj1 Mx)En)in Checked;exact(globals_check_sound key _(YuO key 6)body Checked(set_locals ls(dec_clock x))z r(proj1 Mx)Run)|exact Words].
Qed.
End Finish.
End QbRi.
Module QbRj.
Import QZ QbRh QkJ QaU Qaq QJ Qac.
Import QbRi Qb4g QzJ Qb5g QRF Q2I QOP SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaE Qas Qao QaG QQ Qa2 QCc Q7Y QQn Q9w Qpm QbK Qjh QT QN QaU QU QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import Qam Qake Qakd QUm Qbs Qae Qad.
Section Footprints.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>Ykf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma Yg8i(s t:state 64 F)child rv:mapped s ->Ya s(strlit "child")child ->YJx(memory s)child 168 264 ->YJx(memory s)child 176 272 ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return rv),t) ->P s ->P t.
Proof.
intros M Child A B Run L.
destruct(YetY s t child rv M Child A B Run)as(Keys&Words).
apply(YerT bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After s t _ _ L Run).
- intros k In;apply Keys;cbn in In|-*;tauto.
- intros k In;refine(YbN k _(YbK k 12)(Yh guestFn_rollback_child_access)_ s t _(proj1 M)Run).
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- exact Words.
Qed.
Lemma Yg8j(s t:state 64 F)ev rv:mapped s ->YF s ev ->YH ev ->Yeth s ev ->evaluate(Yh guestFn_incorporate_child_on_success,s)=(Some(panSem.Return rv),t) ->P s ->P t.
Proof.
intros M Ev Fr Input Run L.
destruct(Yeti s t ev rv M Ev Fr Input Run)as((_&Words) &_).
destruct Input as(child&Ch&Gap&logs&tab&LogFit&TabFit&Logs&Table).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Yetg s t ev child logs tab rv(proj1 M)Ev Ch ltac:(change(dimword 64)with 18446744073709551616;lia)Gap LogFit TabFit Logs Table Run)as(G&_).
apply(YerT bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After s t _ _ L Run); [intros;now rewrite G|intros;now rewrite G|exact Words].
Qed.
Lemma Yg8k(s t:state 64 F)ev rv:YF s ev ->YH ev ->empty_word s ->Ya s(strlit "n")(n2w 0) ->evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->P s ->P t.
Proof.
intros Ev Fr(empty&Empty)Arg Run L.
destruct(Y9I s t ev empty rv Arg Ev Empty Run)as(G&Words).
apply(YerT bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After s t _ _ L Run); [intros;now rewrite G|intros;now rewrite G|].
intros a Low;apply Words;intros i In;apply(Yq3 ev i a Fr); [destruct In as[<-|[<-|[<-|[]]]]|];lia.
Qed.
Theorem Yg8l(call z:state 64 F)ev len cap rv:mapped call ->YF call ev ->YH ev ->Ya call(strlit "n")len ->eval call(Ybb(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->evaluate(Yh guestFn_set_retdata,call)=(Some(panSem.Return rv),z) ->P call ->P z.
Proof.
intros M Ev Fr Arg Cap Grow Run L.
pose proof L as(prior& (rn&rows0&_&_&_&_& (hp&old&fresh&warm&Ptr&Al&Max&_) &_) &_).
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(Yq3 ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
pose proof(Ydf4 call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct(YdeL call z ev hp len cap rv(proj1 M)Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia)Arg Cap Grow Small Run)as(Keys&Bounds&Destination&Used&Capacity&W).
set(top:=YdeH hp len)in*.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Frame:table_heap_frame call z hp top).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys,FLOOKUP_UPDATE;reflexivity|unfold top,YdeH,Yab;apply aligned_align|lia|now rewrite Keys,FLOOKUP_UPDATE|now rewrite Keys,FLOOKUP_UPDATE|exact Dom|exact Byte|exact Keep]. }
apply(YerS call z hp top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Frame); [now rewrite Keys,FLOOKUP_UPDATE|now rewrite Keys,FLOOKUP_UPDATE|now rewrite Keys,FLOOKUP_UPDATE|exact Before|exact After].
Qed.
End Footprints.
Import QbOW Qvx Qmo QeG QB6 QRo QbQw QmN QqO QeC QfC QJD Qab.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64) (builder:builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>Ykf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Definition Yg8m(s:state 64 F)body(result:option(panSem.result 64)):=exists child rv,body=Yh guestFn_rollback_child_access/\result=Some(panSem.Return rv) /\ Ya s(strlit "child")child/\YH child/\Yky s msg 152/\Yky s msg 160/\ Yl s child 168=Yl s msg 152/\Yl s child 176=Yl s msg 160.
  Definition Yg8n(x s:state 64 F)body(result:option(panSem.result 64)):=exists child parent rv hp old fresh warm L,body=Yh guestFn_incorporate_child_on_success/\result=Some(panSem.Return rv) /\ reached Ydm x(Yh guestFn_incorporate_child_on_success)s/\ YH parent/\w2n child+280<=w2n parent/\YF s parent/\Ya s(strlit "child")child/\ YbL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L/\ Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ let R:=merge_protected bs tx msg(L++(old++fresh)++warm)parent fence in Yjl s parent R/\YvD x R.
Definition Yg8o(x s:state 64 F)body(result:option(panSem.result 64)):=exists child parent previous rv,body=Yh guestFn_incorporate_child_on_success/\result=Some(panSem.Return rv) /\ reached Ydm x(Yh guestFn_incorporate_child_on_success)s/\ YH parent/\w2n child+280<=w2n parent/\Ya x(strlit "child")child/\Ya s(strlit "child")child/\ Yex x parent previous bs pl rows n bo arr tx log builder msg fence first/\ Ycx x bs tx msg fence first[(parent,previous)] /\YcF x parent previous/\ Ykq x bs tx msg fence first parent/\ packet_live x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Lemma Yg8p x s body result:mapped x ->Yj s=Yj x ->Yg8o x s body result ->Yg8n x s body result.
Proof.
intros M Same(child&parent&prev&rv& -> & -> &Visit&Fr&Gap&Cx&Cs&Stack&Chain&Full&Logs&Live).
destruct(YMR x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live)as(L&Rows&Apart).
destruct(Yfz6 x s child parent prev bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L M Same Fr Gap Cx Stack Chain Full Logs Rows Apart)as(hp&old&fresh&warm&Lay&Both).
exists child,parent,rv,hp,old,fresh,warm,L.
assert(Ev:YF s parent)by(unfold YF;rewrite(f_equal(@globals 64 F)Same:globals s=globals x);exact(proj1(proj1 Stack))).
exact(conj eq_refl(conj eq_refl(conj Visit(conj Fr(conj Gap(conj Ev(conj Cs(conj Rows(conj Lay Both))))))))).
Qed.
Definition Yg8q:= (forall site f args x body ls rt r z,finish_allow f=true ->SiteTracker.lreach root start site x ->YN site f args ->P x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->match YA8 f with|finish_free=>True|finish_copy=>YetS x args|finish_other=>f<>strlit "state_restore" ->~handled_child_return(set_locals ls(dec_clock x))body r ->~Yg8m(set_locals ls(dec_clock x))body r ->~Yg8n x(set_locals ls(dec_clock x))body r ->~Yg8o x(set_locals ls(dec_clock x))body r ->P z|_=>YQz x f args end) /\ (forall de dv x,Yebb(panLang.Store de dv)=true ->SiteTracker.lreach root start(panLang.Store de dv)x ->P x ->exists ev,YF x ev/\YH ev).
Theorem Yg8r:mapped start ->empty_word start ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yg8q ->Yg8g root start bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros M Empty Before After(Calls&Stores);split;[|exact Stores].
intros site f args x body ls rt r z Pick Path Here L En Run Flow.
pose proof(Calls site f args x body ls rt r z Pick Path Here L En Run Flow)as H.
apply SiteTracker.Yaa in Path.
destruct(YA8 f)eqn:Kind;try exact H.
{ pose proof(YetU f Kind)as ->;change(YetO x args).
exact(YetT x z args body ls rt r(path_mapped _ _ _ _ M Path)En Run Flow H). }
intro Other;set(call:=set_locals ls(dec_clock x))in*.
assert(Mc:mapped call)by exact(path_mapped _ _ _ _ M Path).
assert(Ec:empty_word call)by exact(YrS _ _ _ _ _ Path Empty).
assert(Lc:P call)by exact(YW4 x call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L).
destruct(classic(Yg8m call body r))as[(child&rv& -> & -> &Ch&Fr&A&B&C&D)|Cold].
{ exact(Yg8b call z child rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Mc Ch Fr After Lc A B C D Run). }
destruct(classic(Yg8n x call body r))as[(ch&p&rv&hp&old&fresh&warm&rows0& -> & -> &Visit&Fr&Gap&Ev&Ch&Live&Lay&Own&Union)|NoMerge].
{ exact(Yfz5 x call z ch p rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp old fresh warm rows0 Mc eq_refl Visit Fr Gap Ev Ch After Live Lay Own Union Run). }
destruct(classic(handled_child_return call body r))as[Done|No];[|exact(H Other No Cold NoMerge(fun R=>NoMerge(Yg8p x call body r Mc eq_refl R)))].
destruct Done as[child rv Ch A B|ev rv Ev Fr Input|ev rv Ev Fr Arg|ev len cap rv Ev Fr Arg Cap Grow].
- exact(Yg8i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After call z child rv Mc Ch A B Run Lc).
- exact(Yg8j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After call z ev rv Mc Ev Fr Input Run Lc).
- exact(Yg8k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After call z ev rv Ev Fr Ec Arg Run Lc).
- exact(Yg8l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After call z ev len cap rv Mc Ev Fr Arg Cap Grow Run Lc).
Qed.
End Finish.
End QbRj.
Module QbRk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QFg QeL.
Import SiteTracker QEO Qey QsL QZ Qaq QN QT QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yg8s {F}(e u:state 64 F)q args rec kind:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 16=panSem.Word kind ->kind<>n2w 2 ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "create_finish")args ->False.
Proof.
intros Cur Tag Other R Here.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ pose proof(Yf2 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
lazymatch type of Ev2 with eval ?sn _=Some ?a=>assert(T:a=ValWord kind)by(apply(YFJ sn rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
subst v2.
cbn[eval set_var set_locals locals]in Test;rewrite !FLOOKUP_UPDATE in Test.
change(Some(ValWord(if asm.word_cmp asm.Equal kind(n2w 2)then n2w 1 else n2w 0))=Some(ValWord gwz))in Test.
assert(Z:asm.word_cmp asm.Equal kind(n2w 2)=false)by(cbn[asm.word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
rewrite Z in Test;injection Test as<-.
pose proof(Yf2 _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I.
Qed.
End QbRk.
Module QbRl.
Import QH5 Q6P.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SiteTracker QuO QZ Qao QaG Qaq QQ Qae QN QT QJ Qac.
Open Scope N_scope.
Import QcN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qh8 QbR1 QbRO QbRj Qbw QkJ Qcl Qb0 Qq0 QaU.
Import extra.
Lemma Yg8t {F}(e x z:state 64 F)q args rec kind child msg body ls rt r:mapped e ->YF e child ->YH child ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 16=panSem.Word kind ->kind<>n2w 2 ->Ybh e child msg ->Yky e msg 152 ->Yky e msg 160 ->lreach(Yh guestFn_finish_child)e q x ->YN q(strlit "rollback_child_access")args ->QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yg8m msg(set_locals ls(dec_clock x))body r.
Proof.
intros M Ev Fr Cur Tag Kind(A&B)AA AK At Here Enter Run Flow.
pose proof(Yaa _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(Yg7Q e x q args At Here)as[Bad|(ds&Ds&Mem&_&Keys& -> & ->)].
{ exact(False_rect _(Yg65 e rec kind Cur Tag Kind Bad)). }
cbn[YN Yiw Y6Y]in Here;destruct Here as(_& <-).
destruct Enter as(vs&Args&Lk&_);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP Yi(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold YF in Ev;rewrite(YVn e ds Ds),Ev in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock ds))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yk6 _(YkF 4)(Yh guestFn_rollback_child_access)ltac:(vm_compute;reflexivity)en z _(proj1 Mx)Run). }
assert(Link:forall off,Yky e msg off ->Yky en msg off).
{ intros off L hp H.
change(Yn ds hp)in H;unfold Yn in H;rewrite Keys in H by discriminate.
destruct(L hp H)as(row&Slot&R);exists row;split.
- unfold Yl;rewrite(Mem:memory en=memory e);exact Slot.
- exact(Yij e en hp row Mem(eq_trans(proj2 Mx)(eq_sym(proj2 M)))(YHw _ _ _ _ Path)R). }
exists child,rv;refine(conj eq_refl(conj eq_refl(conj Lm(conj Fr(conj(Link 152 AA)(conj(Link 160 AK)_)))))).
split;rewrite !Ybt,(Mem:memory en=memory e);[now rewrite A|now rewrite B].
Qed.
End QbRl.
Module QbRm.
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
Import QN QZ QP8.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbQw QmN QzJ QaE Qab Qae QoL Qau Qma.
Lemma switch_packet_live {F}(e x s:state 64 F)parent prev bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:Yj x=Yj(YfO e parent prev) ->Yj s=Yj x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->packet_live e e parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->packet_live x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Frame Same Before After(prior&R&Fl&Apart).
pose proof R as(rn&L&_&_&_&_& (hp&old&fresh&warm&Ptr&Al&Lim&_) &_).
assert(Mx:memory x=memory e)by exact(f_equal(@memory 64 F)Frame).
assert(M:memory s=memory e)by exact(f_equal(@memory 64 F)(eq_trans Same Frame)).
assert(D:memaddrs s=memaddrs e)by exact(f_equal(@memaddrs 64 F)(eq_trans Same Frame)).
assert(B:be s=be e)by exact(f_equal(@be 64 F)(eq_trans Same Frame)).
assert(Gl:globals s=globals(YfO e parent prev))by exact(f_equal(@globals 64 F)(eq_trans Same Frame)).
assert(H:Yn s hp)by(unfold Yn;rewrite Gl;unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact Ptr).
exists prior;split.
- refine(YerR e s hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R _ _ _ _ Before After).
+constructor;try assumption;try solve[split;[lia|exact Lim]|intros;now rewrite M];rewrite Gl;unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
+rewrite Gl;unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
+rewrite Gl;unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
+rewrite Gl;unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
- split;[exact Fl|].
intros h r P(Base&Width&Wide&Content)Reg.
unfold Yn in H,P;rewrite H in P;injection P as<-.
unfold YcH,YeO,Yl;unfold Yav;cbn beta.
unfold YcH,YeO,Yl;rewrite Mx.
specialize(Apart hp r Ptr);unfold Yav,YcH,YeO,Yl in Apart.
apply Apart;[|exact Reg].
refine(conj Base(conj Width(conj Wide _))).
apply(Yma s e hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)).
intros;now rewrite M.
Qed.
End QbRm.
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
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Parameters.
Import QU QN Qao QQ Qos QqO QZ QT Qc5 QLb QeC QfC Qcn QbQw QaE Qnl QJD SiteTracker QaG Qaq QJ Qac Qh8 QbR1 QbRj Qbw Qq0 QaU QbRm QbR0 QbRQ Qmo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yg8u {F}(e x z:state 64 F)q args rec kind child parent prev message body ls rt r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:mapped e ->Ya7 e child rec ->Yjk e rec parent prev kind message ->kind<>n2w 2 ->w2n child+280<=w2n parent ->YH parent ->YWm e parent ->Yfk bs pl rows n bo arr tx log builder msg fence first e ->Ycx e bs tx msg fence first[(parent,prev)] ->YcF e parent prev ->Ykq e bs tx msg fence first parent ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->packet_live e e parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->lreach(Yh guestFn_finish_child)e q x ->YN q(strlit "incorporate_child_on_success")args ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yg8o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo x(set_locals ls(dec_clock x))body r.
Proof.
intros M Stack Link Kind Gap Fr Saved Joint C Full Logs Before After Live At Here Enter Run Flow.
pose proof Stack as(Ev&Cur&_).
pose proof Link as(_&_&Tag&_).
pose proof(Yaa _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(Yg7T e x q args At Here)as[Bad|(ds&Ds&Mem&_&Keys& -> & ->)].
{ exact(False_rect _(Yg65 e rec kind Cur Tag Kind Bad)). }
cbn[YN Ydm]in Here;destruct Here as(_& <-).
pose proof Enter as(vs&Args&Lk&_);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold YF in Ev;rewrite(YVn e ds Ds),Ev in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock ds))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yk6 _(YkF 8)(Yh guestFn_incorporate_child_on_success)ltac:(vm_compute;reflexivity)en z _(proj1 Mx)Run). }
pose proof(Yg63 e ds rec parent prev kind message Cur Link Kind Ds)as Frame.
assert(Index:Yex ds parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YR2 e child rec parent prev bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Dom:memaddrs ds=memaddrs e)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byte:be ds=be e)by exact(f_equal(@be 64 F)Frame).
assert(ChainD:Ycx ds bs tx msg fence first[(parent,prev)]).
{ eapply YfGm;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Full.
- intros k InK;apply Keys;destruct InK as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate. }
assert(Pd:YcF ds parent prev).
{ apply(Yop e ds parent prev Full Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by discriminate;auto. }
assert(Ld:Ykq ds bs tx msg fence first parent).
{ intros l data cap Slot Data Cap Small Low;unfold Yl in Slot,Data,Cap;rewrite Mem in Slot,Data,Cap.
destruct(Logs l data cap Slot Data Cap Small Low)as(High&owns&Rt&O).
split;[exact High|exists owns;split;[|exact O]].
apply(Yje e ds bs tx msg fence first owns Rt Dom Byte).
- intros k InK;apply Keys;destruct InK as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros;now rewrite Mem. }
assert(Visit:reached Ydm ds(Yh guestFn_incorporate_child_on_success)en).
{ eapply reached_child;[apply reached_root|eapply called_run;exact Enter]. }
exists child,parent,prev,rv.
refine(conj eq_refl(conj eq_refl(conj Visit(conj Fr(conj Gap(conj _(conj Lm(conj Index(conj ChainD(conj Pd(conj Ld _))))))))))).
- unfold Ya;now rewrite(YVn e ds Ds).
- exact(switch_packet_live e ds en parent prev bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Frame eq_refl Before After Live).
Qed.
End QbRn.
Module QbRo.
Import QaU Qaq QJ.
Import QzJ Qb5g QRF Q2I QOP SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qas Qao QaG QQ QT QN QaU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import QbRj QbRk QR5 QzL Qc5 QbRl Qos QbQu QbQx QbRn QbQw QeC QfC QJD QLb Qcn QaE.
Definition message_writers:=map strlit["incorporate_child_on_success"].
Lemma Yg8v f:finish_allow f=true ->List.In f message_writers \/YA8 f=finish_free \/YA8 f=finish_local \/f=strlit "create_finish" \/f=strlit "state_restore" \/f=strlit "frame_exception" \/f=strlit "rollback_child_access" \/f=strlit "stack_push" \/f=strlit "set_retdata" \/f=strlit "memcpy".
Proof.
unfold finish_allow;rewrite existsb_exists;intros(g&I&E);apply bool_decide_spec in E;subst f.
unfold finish_names in I;cbn[map List.In]in I.
repeat destruct I as[<-|I];try contradiction;first[solve[right;left;reflexivity]|solve[right;right;left;reflexivity]|solve[left;unfold message_writers;cbn[map List.In];auto 6]|right;right;right;auto 8].
Qed.
Section Message.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64) (builder:builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>Ykf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Local Abbreviation root:=(Yh guestFn_finish_child).
Definition Yg8w:=forall site f args x body ls rt r z,List.In f message_writers ->SiteTracker.lreach root start site x ->YN site f args ->P x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->match YA8 f with|finish_free=>True|finish_copy=>YetS x args|finish_other=>~handled_child_return(set_locals ls(dec_clock x))body r ->~Yg8m msg(set_locals ls(dec_clock x))body r ->~Yg8n bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo x(set_locals ls(dec_clock x))body r ->~Yg8o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo x(set_locals ls(dec_clock x))body r -> (f=strlit "incorporate_child_on_success" ->exists rec parent,FLOOKUP(globals start)(strlit "cur_cont")=Some(ValWord rec) /\memory start rec=panSem.Word parent/\ ~packet_live start start parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo/\ Yg5v start parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo) ->P z|_=>YQz x f args end.
Theorem Yg8x child rec parent previous kind message:mapped start ->P start ->Ya7 start child rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n child+280<=w2n parent ->YWm start parent ->Ycx start bs tx msg fence first[(parent,previous)] ->YcF start parent previous ->Ykq start bs tx msg fence first parent ->Yjk start rec parent previous kind message ->kind<>n2w 2 ->YH child ->YH parent ->Yfk bs pl rows n bo arr tx log builder msg fence first start -> (forall q t args,lreach root start q t ->YN q(strlit "memcpy")args ->YetS t args) -> (forall q t args,lreach root start q t ->YN q(strlit "stack_push")args ->YQz t(strlit "stack_push")args) -> (forall q t args body ls rt r z,lreach root start q t ->YN q(strlit "set_retdata")args ->QJ.entry_call t(strlit "set_retdata")args body ls rt ->evaluate(body,set_locals ls(dec_clock t))=(r,z) ->Yah r ->handled_child_return(set_locals ls(dec_clock t))body r) ->Yg8w ->Yg8q root start bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros M Live Stack Before After Gap Saved Chain Full Logs Link Kind Fc Fp Joint Copy Push Ret Sites.
pose proof Link as(Par&_&Tag&_);pose proof Stack as(A&C&_).
assert(Local:forall q u,SiteTracker.lreach root start q u ->exists ev,YF u ev/\YH ev).
{ intros q u;exact(YfQN start u q child rec parent(proj1 M)A C Par Fc Fp). }
split;[|intros d v x _ R _;exact(Local _ x R)].
intros q f args x body ls rt r z Pick R Here Px En Run Flow.
destruct(Yg8v f Pick)as[I|[Free|[Loc|[->|[->|[->|[->|[->|[->| ->]]]]]]]]].
- pose proof(Sites q f args x body ls rt r z I R Here Px En Run Flow)as H.
destruct(YA8 f);try exact H.
intros _ Done Cold Merge Packet;apply(H Done Cold Merge Packet).
intros Eq;subst f;exists rec,parent;split;[exact C|split;[exact Par|]].
assert(No:~packet_live start start parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo).
{ intro Rsv;apply Packet.
exact(Yg8u start x z q args rec kind child parent previous message body ls rt r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo M Stack Link Kind Gap Fp Saved Joint Chain Full Logs Before After Rsv R Here En Run Flow). }
split;[exact No|].
destruct(Yg5w start parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live);tauto.
- rewrite Free;exact Logic.I.
- rewrite Loc;unfold YQz;rewrite Loc;exact(Local q x R).
- exfalso;exact(Yg8s start x q args rec kind C Tag Kind R Here).
- change(YA8(strlit "state_restore"))with finish_other;intro Ne;contradiction.
- exfalso;exact(YfsD start x q args R Here).
- change(YA8(strlit "rollback_child_access"))with finish_other.
intros _ _ NoWarm;exfalso;apply NoWarm.
pose proof(YRR start bs pl rows n bo arr tx log builder msg fence first Joint)as(_&_&AA&AK).
destruct Joint as(_& (ev&rc&a&b&_&_&_& (Ev&_) &_&_&Links) &_).
unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
exact(Yg8t start x z q args rec kind child msg body ls rt r M A Fc C Tag Kind Links AA AK R Here En Run Flow).
- change(YA8(strlit "stack_push"))with finish_stack;exact(Push q x args R Here).
- change(YA8(strlit "set_retdata"))with finish_other.
intros _ Bad;exfalso;exact(Bad(Ret q x args body ls rt r z R Here En Run Flow)).
- change(YA8(strlit "memcpy"))with finish_copy;exact(Copy q x args R Here).
Qed.
End Message.
End QbRo.
Module QbRp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgj QaA Qf6 Qhy QbK Qb5 QN QQ QsB Qag.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QzT Qb2 QaG Qb4g QzJ QnK Qas QaE.
  Theorem Yg8y {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->G s ->Live s ->Ycr t ->evaluate(YxM,s)=(None,t) ->G t/\Live t.
Proof.
intros G Live Before After Ms Gs Ls Stack Run.
destruct(YbM _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yns,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(Yays _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(ev&rec&Fr&Lo&Gap&Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Yns,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(Yux en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split.
{ eapply Yv2;[exact Ms|exact D|exact B|exact Keys|exact(K _ ltac:(do 3 right;now left))|intros;apply Words;lia|exact Gs]. }
apply(YW4 u(set_locals(locals s)u)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl).
apply(YerT bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)Before After en u Yns _(YW4 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ls)Body).
- intros key I;apply Keys;apply in_or_app;now left.
- intros key I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap key allow _(Yns,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros a Bound;apply Words;lia.
Qed.
End QbRp.
Module QbRq.
Import QbN QbQx QbQy QbQw QbR3 Q2I Qb97 Qb4k Qb8g Q4y Qb3.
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
Import QN QQ QzT Qas QT Qcu QsB Qds.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaQ QbRb QcI QZ Qui QnK QaE QbRg Qab QJ QAx QcF Qgj FrameIterationWork QdE Qtc Qnp Qag Qb5 QU QfK QlE.
Local Example YfB:YoE(strlit "finish_child")=Yh guestFn_finish_child.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg8z {F}(ep y:state 64 F):mapped ep ->evaluate(Ygg,ep)=(None,y) ->exists en z,Yj en=Yj ep/\reached Ygg ep Qcu.finish_body en/\ ((exists rv,evaluate(Qcu.finish_body,en)=(Some(panSem.Return rv),z) /\Yj y=Yj z) \/ (exists exn,evaluate(Qcu.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\ exists h u,Yj h=Yj z/\evaluate(YxM,h)=(None,u) /\Yj y=Yj u)).
Proof.
intros M Run.
set(x:=set_var(strlit "err2")(ValWord(n2w 0))ep).
assert(At:reached Ygg ep YHQ x)by(eapply reached_child;[apply reached_root|apply dec_run;reflexivity]).
unfold Ygg in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
match type of Run with context[if ?c then _ else _]=>destruct c end;[|discriminate Run].
destruct(evaluate(YHQ,_))as[o u]eqn:Ci in Run;injection Run as Eo Ef;subst o y.
change(evaluate(YHQ,x)=(None,u))in Ci.
unfold YHQ in Ci;rewrite evaluate_eqn in Ci;cbn[evaluate_body]in Ci.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Ci;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Ci;[|discriminate].
destruct(clock x=?0)eqn:Tick in Ci;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Ci.
assert(Enter:QJ.entry_call x(strlit "finish_child")[]b ls rt)by(exists vs;auto).
pose proof(YEW x _[]b ls rt(proj1 M)Enter)as Eb;rewrite YfB in Eb;subst b.
set(en:=set_locals ls(dec_clock x)).
assert(Site:reached Ygg ep Qcu.finish_body en).
{ eapply reached_child;[exact At|eapply called_run;exact Enter]. }
destruct(evaluate(_,_))as[[res|]z]eqn:B in Ci;[destruct res as[| | | |v|tag exn|evt]|];try discriminate.
- destruct(negb _)in Ci;[discriminate|];injection Ci as<-.
exists en,z;split;[reflexivity|split;[exact Site|left;exists v;split;[exact B|reflexivity]]].
- destruct(bool_decide _)eqn:T in Ci;[|discriminate].
apply bool_decide_spec in T;subst tag.
exists en,z;split;[reflexivity|split;[exact Site|right;exists exn;split;[exact B|];idtac]].
destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))as[sh|]in Ci;[|discriminate].
destruct(_&&_)%bool in Ci;[|discriminate].
exists(set_var(strlit "err2")exn(set_locals(locals x)z)),u;split;[reflexivity|split;[exact Ci|reflexivity]].
Qed.
Import QbRo QaG QbRp Qcn Qaj.
Import QbRj QbRi Qb4g QbJ QbK QaC SiteTracker.
Section Finish.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Local Abbreviation Move:=(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Let Live:=YhL(F:=F)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Local Abbreviation Shift:=(YyZ bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Definition Yg90(en z:state 64 F):=Live z \/Yg8q Qcu.finish_body en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96).
Definition Yg91(x en z:state 64 F):= ((exists start,YbZ start x/\Ywj start x bs tx msg fence first) /\ Yg8R bs pl rows n bo arr tx log buf msg fence first x address(w2n packet+96) /\ (forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Yl en rec 16=panSem.Word(n2w 2) ->G z/\Yg90 en z) /\ (Yg8O bs pl rows n bo arr tx log buf msg fence first en ->Yg90 en z \/ (forall rec parent,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=panSem.Word parent -> (exists child prev rest,YaH x child rec((parent,prev)::rest)) -> ~packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96) ->Yg5v x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96) ->Yg8w en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)))) \/G z/\Yg90 en z.
Definition Yg92(x en z y:state 64 F):=(G y/\Live y) \/Yg91 x en z.
Definition Yg93(x y:state 64 F):Prop:=forall ep,evaluate(QdE.epilogue_call,x)=(None,ep) -> (G ep ->Live ep ->YkR x ep ->eval ep YlL=Some(ValWord(n2w 0)) ->reached Ybo x Ygg ep ->evaluate(Ygg,ep)=(None,y) ->Ycr y/\ forall en,Yj en=Yj ep ->reached Ygg ep Qcu.finish_body en ->G en ->Live en ->YkR x en -> (forall z rv,evaluate(Qcu.finish_body,en)=(Some(panSem.Return rv),z) ->Yj y=Yj z ->Yg92 x en z y) /\ (forall z exn,evaluate(Qcu.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) ->Yg85 en \/Yg92 x en z y)).
Theorem Yg94(x y:state 64 F):mapped x ->Ycr x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G x ->Ya x(strlit "done")(n2w 1) ->evaluate(Ybo,x)=(None,y) ->Yg93 x y ->(G y/\Yeu5 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)y) /\ (Ya y(strlit "go")(n2w 0) \/Ycr y/\Live y).
Proof.
intros M(ev0&r0&Fr0&RecLow&_&Act0&Cur0&Empty&_)Lx Fit Before After LowLog Addr Pl Bo Gx Done Run Sites.
destruct(Yetv x y Done Run)as(ep&_&Epi&Branch).
pose proof(Sites ep Epi)as Child.
pose proof(Yf1X head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep M Gx Lx Fit Before After LowLog Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(YI _ _ _ _ Epi M)as Me.
assert(Tx:88<=w2n tx)by lia.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(YerW x ep bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)M Lx Tx Addr LowLog Reg Before After Epi)as Le.
destruct Branch as[(Stop&Root)|(Test&At&Arm)].
- split;[|now left]. split.
2:{ right;exists ep,y;exact(conj Me(conj Le(conj Root eq_refl))). }
destruct(evaluate_invariants _ _ _ _ Root)as(D&_&B&_).
assert(K:forall k,keeps_key k(fun _=>false)YoT=true ->FLOOKUP(globals y)k=FLOOKUP(globals ep)k).
{ intros k Key;refine(Yap k(fun _=>false)_(YoT,ep)(proj1 Me)Key _ _ Root).
apply forallb_forall;intros item _;reflexivity. }
eapply Yv2;[exact Me|exact D|exact B| |apply K;reflexivity|intros;now rewrite(YN0 _ _ Root)|exact Ge].
intros k InK;unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;apply K;reflexivity.
- destruct(Child Ge Le High Test At Arm)as(Stack&Body).
enough(Both:G y/\Live y)by exact(conj(conj(proj1 Both)(or_introl(proj2 Both)))(or_intror(conj Stack(proj2 Both)))).
destruct(Yg8z ep y Me Arm)as(en&z&Same&Visit&Exit).
pose proof(Move ep en Same Ge)as Gen.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Same;exact Me).
pose proof(YpB x ep en High(Ynr ep en Same))as Hentry.
pose proof(Shift ep en Same Le)as Len.
assert(Een:empty_word en)by exact(YrS _ _ _ _ _ Visit(YrS _ _ _ _ _ At Empty)).
destruct(Body en Same Visit Gen Len Hentry)as(Normal&Raised).
assert(Post:forall result,((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Qcu.finish_body,en)=(Some result,z) ->Yg91 x en z ->G z/\Yg90 en z).
{ intros result Flow Eval[((start&Bank&Head) &Fields&Create&Msg)|Gz];[|exact Gz].
pose proof(YAX x ep en bs tx msg Replay(Yz1 ep en bs tx msg Same))as Ext.
pose proof(Yqg en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(Yfc x ep en bs tx msg fence first Pres(Ya4 ep en bs tx msg fence first Same))as Reservations.
pose proof(Yf0l x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:Yg8P bs tx log msg fence first x).
{ intros owns RT b len O Sep.
exact(Yf26 x bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)owns b len Lx RT O Sep). }
destruct(Yg8U bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt(proj1(proj1(proj2 Gen)))ReservedWords(Yerh x ep en log Same Pass)Seed(Yg8S bs pl rows n bo arr tx log buf msg fence first x address(w2n packet+96)Lx Fields))as[(Entry&Back)|(ptr&Cur&Tag)];[|exact(Create ptr Cur Tag)].
specialize(Msg Entry).
destruct Entry as(J&child&rec&parent&prev&kind&message&St&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&Rlog).
split.
2:{ destruct Msg as[Direct|Sites0];[exact Direct|right].
pose proof St as(Ac&Cur&_).
assert(Fc:child=ev0).
{ unfold YF in Ac,Act0.
rewrite(proj1(proj2 Hentry)_(or_introl eq_refl))in Ac;rewrite Act0 in Ac;now injection Ac. }
assert(CurX:FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(proj1(proj2 Hentry)_(or_intror(or_introl eq_refl)));exact Cur. }
assert(WordX:memory x rec=panSem.Word parent).
{ rewrite CurX in Cur0;injection Cur0 as<-.
rewrite<-(proj1 Hentry rec RecLow);exact(proj1 Link). }
assert(Sites1:Yg8w en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)).
{ destruct(classic(packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)))as[Clear|Bad].
- pose proof(Yg5x x ep en parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)M Tx Addr LowLog Reg Before After Epi Same(Yerh x ep en log Same Pass) (proj2(Back rec parent Cur(proj1 Link)))Clear)as Safe.
intros site f args u body ls rt r end0[<-|[]]Reach Here Pu Entry Run0 Flow0.
change(YA8(strlit "incorporate_child_on_success"))with finish_other.
intros _ _ _ _ Conflict;destruct(Conflict eq_refl)as(rc&p&C0&P0&Fail&_).
rewrite Cur in C0;injection C0 as<-;rewrite(proj1 Link)in P0;injection P0 as<-;contradiction.
- apply(Sites0 rec parent CurX WordX(proj1(Back rec parent Cur(proj1 Link)))Bad).
destruct(Yg5w x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)Lx);tauto. }
destruct(Yg6O head en child rec parent prev kind message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Men Gen J St Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor)as(Copy&Push&Ret).
refine(Yg8x en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)child rec parent prev kind message Men Len St Before After Above Saved C Pk Rlog Link Kind ltac:(now rewrite Fc)Fr J Copy _ Ret Sites1).
intros site u args Reach Here.
destruct(Push site u args Reach Here)as(Act&_&Write).
exists parent;exact(conj Act(conj Fr Write)). }
exact(Yg8a head en z child rec parent prev kind message _ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Men Gen J St Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Eval). }
assert(Keep:forall result,((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Qcu.finish_body,en)=(Some result,z) ->Yg92 x en z y ->(G y/\Live y) \/G z/\Live z).
{ intros result Flow Eval[End|P];[now left|right].
destruct(Post result Flow Eval P)as(Gz&L);split;[exact Gz|].
destruct L as[L|Lex];[exact L|].
pose proof(Yg8h _ en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)Men Een Tx Addr LowLog Reg Before After(Yg8r _ en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)Men Een Before After Lex))as Pb.
refine(Pb _ _ _(SiteTracker.lr0 _ _)Len Eval _);destruct Flow as[(v& ->)|(v& ->)];[exact Logic.I|reflexivity]. }
destruct Exit as[(rv&Return&Frame)|(exn&Throw&h&u&H&Catch&U)].
+destruct(Keep _(or_introl(ex_intro _ rv eq_refl))Return(Normal z rv Return Frame))as[End|(Gz&Lz)];[exact End|].
exact(conj(Move z y Frame Gz)(Shift z y Frame Lz)).
+destruct(Raised z exn Throw)as[Room|P];[exfalso;exact(Yg86 en z exn Men Room Throw)|].
destruct(Keep _(or_intror(ex_intro _ exn eq_refl))Throw P)as[End|(Gz&Lz)];[exact End|].
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact(YI _ _ _ _ Throw Men)).
enough(Both:G u/\Live u)by exact(conj(Move u y U(proj1 Both))(Shift u y U(proj2 Both))).
refine(Yg8y head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address Before After Mh(Move z h H Gz)(Shift z h H Lz)_ Catch).
destruct Stack as(ev&rec&Fr&Lo&Gap&St).
exists ev,rec;refine(conj Fr(conj Lo(conj Gap _))).
apply(YiI y u ev rec);[|exact St].
change(Yx(Yj u)=Yx(Yj y));now rewrite U.
Qed.
End Finish.
End QbRq.
Module QbRr.
Import Qay Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QQ QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import QbEB QaQ Qnl Qb5 QaF QbW Qe0 Qao Qae.
Definition Yg95 {F}(s:state 64 F)bs tx msg fence first:=exists P,Y7 s bs tx msg fence first P/\P(n2w 88)(w2n bs+80-88) /\P(YD bs)64.
Lemma owned_packet_frame {F}(s t:state 64 F)bs tx msg fence first:Yj t=Yj s ->Yg95 s bs tx msg fence first ->Yg95 t bs tx msg fence first.
Proof.
intros Frame(P&R&W);exists P;split;[|exact W].
apply(Yje s t bs tx msg fence first P R(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)).
- intros k _;change(FLOOKUP(globals(Yj t))k=FLOOKUP(globals s)k);now rewrite Frame.
- intros a _;change(memory(Yj t)a=memory s a);now rewrite Frame.
Qed.
Lemma Yg96 {F}(s t:state 64 F)bs tx msg fence first ev rec(op:word 8):Yeqw op ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->evaluate(Yz,s)=(None,t) ->Yg95 s bs tx msg fence first ->Yg95 t bs tx msg fence first.
Proof.
intros Price Fetch M Fr Gap Ex Call(P&R&W).
pose proof R as(h&_&_&_&H&A&Max&_).
destruct(YGV s t ev rec h op(or_introl Price)Fetch M Fr(YcS s ev rec Ex)Gap(proj1 Ex)H Max Call)as(_&Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
exists P;split;[|exact W].
apply(YfST s t bs tx msg fence first P P(w2n bs)R R(proj1 W) (N.le_refl _)); [apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros hp Hp a _ Bound;unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-;exact(Keep a Bound).
Qed.
End QbRr.
Module QbRs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC.
Import Parameters.
Import QzJ Q9E QaE Qb4f Qb5n Qdl Q7e Qas Qv8 Qng QbQw QmN Qbs QaK QDO Qau Qbi QoL Qcy.
Section Packet.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(fun x:state 64 F=>fun parent=>packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo).
  Lemma Yg97(head:state 64 F)owns:YaW head bs tx msg fence first owns -> (forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->sourceBase<=w2n bs ->YGN head tx log address ->forall parent,Live head parent.
Proof.
intros T Cover Low Seed.
pose proof(YB8 head bs tx msg fence first owns _ Cover T)as Tables.
destruct(Yeu3 head bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first Tables Low(N.le_refl _)Seed)as(hp&os&fs&ws&J&Cap&Dir&Targets&Layout&Owners&Ext&Reg).
intro parent;exists nil;split.
2:{ split;[apply YerN|intros hp0 r H R(q& [] &_)]. }
exists(n2w 0),nil;split;[exact J|split;[exact Cap|split;[exact Dir|split;[exact Targets|split;[exists hp,os,fs,ws;exact Layout|exact(conj Owners(conj Ext Reg))]]]]].
Qed.
  Lemma Yg98(s t:state 64 F)parent hp stop:Live s parent ->table_heap_frame s t hp stop ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall b len,YcH t parent b len ->YcH s parent b len \/w2n hp<=w2n b) ->Live t parent.
Proof.
intros(prior&R&Fl&Apart)Frame J L C Before After Step.
exists prior;split;[exact(YerR s t hp stop bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior R Frame J L C Before After)|].
split;[exact Fl|].
intros h r H Rt Registered b len c k Alloc Seg.
destruct Frame as[Ptr Top Al(Mono&Max)Bs Ts Dom Byte Words].
destruct R as(rn&rows0&_&_&_&_& (p&old&fresh&warm&Lay) &_&Ext&Cover).
pose proof(Ydf s hp p Ptr(proj1 Lay))as E;subst p.
destruct(Cover _ Registered)as(q&I&Eq).
destruct(YD0 s bs pl rows n bo arr tx log builder msg fence first rows0 q Ext I hp old fresh warm Lay)as(Rq&_).
pose proof Rq as(Base&Width&Wide&Contents).
pose proof(YcI s hp _ _ _ _ Contents Base Wide)as Bounds.
assert(Ready:Ybi t stop q).
{ split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yma s t hp stop _ _ _(table_lanes q)_ Contents Mono Width eq_refl Dom Byte).
intros d m a A(_&End);apply Words;destruct(Bounds d m A)as(_&_&Bound);lia. }
assert(q=r)by exact(Ya9 t stop h q r Ready Rt Eq);subst q.
destruct(Step b len Alloc)as[Old|New];[exact(Apart hp r Ptr Rq Registered b len c k Old Seg)|].
right;destruct(Bounds c k Seg)as(_&_&Bound);lia.
Qed.
End Packet.
End QbRs.
Module QbRt.
Import QaK Qau QoL QzJ QaU Qbd Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaF Qao QQ Qae QZ Qab QaK.
Open Scope N_scope.
Import Qff QeU Qaa Qap Qaz Qf6 QaF.
Import Ast.
Import QN Qhy.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qas Qa2 QZ QfC QeC Qma QbQw QmN QnC Qb5R Qb4l.
Lemma Y4h {F}(s t:state 64 F)ev parent previous:YpI s t ev ->YH parent ->w2n ev+280<=w2n previous ->YcF s parent previous ->forall b len,YcH t parent b len ->YcH s parent b len.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_& (A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yl t p i=Yl s p i).
{ intros p i H Bound;unfold Yl;apply Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Alloc as[T|(l' &c&P&Data&Cap&Small&Heap& ->)].
- left;apply(YCc s t parent tab b len Tab);[apply(High parent 136);lia| |exact T].
intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
- rewrite(High parent 88 ltac:(lia)ltac:(lia)),L in P;injection P as<-.
rewrite(High l 0 ltac:(lia)ltac:(lia))in Data;rewrite(High l 16 ltac:(lia)ltac:(lia))in Cap.
right;exists l,c;auto 8.
Qed.
Lemma Yg99 {F}(s t:state 64 F)op fuel:mapped s ->eval s Yaq=Some(ValWord op) ->Yxy YcP fuel op=true ->evaluate(Yz,s)=(None,t) ->forall key,List.In key Qb4l.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Fetch Check Call key In.
assert(Keep:forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros z r Run Ok;exact(Yet9(YaY s op)z op fuel r M eq_refl Check Run Ok key In). }
destruct(YaB YE Yz s)as(k&W).
destruct(Yg2 s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Keep z _ Run Logic.I).
- pose proof(YI _(YaY s op)_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
change(FLOOKUP(globals(Yj t))key=FLOOKUP(globals s)key);rewrite End.
refine(eq_trans _(Keep z _ Run eq_refl)).
exact(YbN key _(YbK key 6)Yns ltac:(destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)entry u _(proj1 Mz)Body).
Qed.
Import Qbz.
Definition Y20 {F}(s:state 64 F)tail bs pl rows n bo arr tx log buf address msg fence first lo:=forall parent previous:word 64,List.In(parent,previous)tail ->packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo.
Lemma Yg9A {F}(s t:state 64 F)tail bs pl rows n bo arr tx log buf address msg fence first lo:Yj t=Yj s ->Y20 s tail bs pl rows n bo arr tx log buf address msg fence first lo ->Y20 t tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Frame Sep p r I.
destruct(Sep p r I)as(prior&R&Fl&Clear).
exists prior;split;[exact(YKk s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame R)|split;[exact Fl|]].
intros h q H Ready Reg b len c k Alloc Seg.
assert(Mem:memory t=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Hs:Yn s h)by(unfold Yn;rewrite<-(f_equal(@globals _ _)Frame:globals t=globals s);exact H).
assert(Rs:Ybi s h q).
{ destruct Ready as(Base&Width&Wide&Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yma t s h h _ _ _(table_lanes q)_ Contents(N.le_refl _)Width eq_refl); [symmetry;exact(f_equal(@memaddrs _ _)Frame)|symmetry;exact(f_equal(@be _ _)Frame)|intros;now rewrite Mem]. }
apply(Clear h q Hs Rs Reg b len c k);[|exact Seg].
unfold YcH,YeO,Yl in Alloc|-*;now rewrite Mem in Alloc.
Qed.
End QbRt.
Module QbRu.
Import Qbd Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaF QQ Qae.
Open Scope N_scope.
Import Qaa QaF.
Import Ast.
Import QN.
Local Opaque evaluate Yi dispatcher guestAst.
Import QaE Qa2 QfC QbRs QnC Qb4l Qxf Qe0 QbRt QCR Ql9 QbW Qsf Qbz Qb5 Qb5S Q0W QEM.
Lemma Yg9B b:95<=b<=127 ->YT0(n2w b)=true.
Proof.
intros Range;pose proof(Ybto b Range)as Leaf.
unfold routed_leaf in Leaf;unfold YT0.
destruct(Yge _ _)as[[d[p|]]|]eqn:R;try discriminate Leaf;injection Leaf as ->.
apply forallb_forall;intros key In.
pose proof((proj1(forallb_forall _ _))push_rollback_keys_checked key In)as Q.
cbn[Q0W.push_leaf call_global_check];rewrite Q;reflexivity.
Qed.
Lemma Yg9C {F}(s t:state 64 F)(op:word 8):Yq0(w2n op)=true ->mapped s ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->forall key,List.In key Qb4l.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C M Fetch Run.
destruct(YfKq op C)as[Static|[Push|[Swap|[Data|[([|] &E)|([|] &E)]]]]].
{ exact(Yg99 s t _ 3 M Fetch Static Run). }
{ exact(YT4 s t _ M Fetch(Yg9B _ Push)Run). }
all:apply(YT4 s t _ M Fetch);[apply Yeri;unfold YGL,YMz in*;lia|exact Run].
Qed.
Theorem Yg9D {F}(s t:state 64 F)ev rec tail root stack(op:word 8)bs pl rows n bo arr tx log buf address msg fence first lo:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yq0(w2n op)=true ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->YaC s ev rec ->YyV s tail ->evaluate(Yz,s)=(None,t) ->Y20 s tail bs pl rows n bo arr tx log buf address msg fence first lo ->Y20 t tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After Check Fetch M N Exec Tl Run Sep p r I.
pose proof(Sep p r I)as Live.
pose proof Live as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Exec)as Low.
destruct(YGV s t ev rec hp op(or_introl(YfKq op Check))Fetch M Fr Low Gap(proj1 Exec)H Max Run)as(_&K&W).
destruct(Ye1v s t ev rec hp(w2n op)Check Fetch M Fr Low Gap H Max Exec Run)as(_&Obs).
destruct(Ymd _ _ _ _ _ N p r I)as(Above&Fp).
assert(Hi:YpI s t ev).
{ pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros x X;apply Obs;split;[right;exact X|].
intro Ex;subst x;rewrite Yo in X by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(Yg9C s t op Check M Fetch Run)as J.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Yg98 bs pl rows n bo arr tx log buf address msg fence first lo s t p hp hp Live); [|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After|].
- constructor;[exact H|unfold Yn;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact D|exact B|exact W].
- intros b len U;left;exact(Y4h s t ev p r Hi Fp Above(Tl p r I)b len U).
Qed.
End QbRu.
Module QmI.
Import QcI QbQv QCW QbRr QvW QaC QCR QaE Qbz QaG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaG QaH QJ QY Qa4 FrameIterationWork Qb6 Qap Qaz QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qac QbT FrameIterationWork Qaj.
Import Parameters.
Import SourceSemantics.
Import QbRu QbRt QbQw Qas QbN Q4y QC0 QhM Qhw Ql9 QJg Qa3 Qar Qai Qci Qaw Qah Qcm Qbq.
Section Prefix.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Sep:=(fun x:state 64 F=>fun tail=>Y20 x tail bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Yf0(s:state 64 F):=Ywj start s bs tx msg fence first/\Yg95 s bs tx msg fence first/\ forall ev rec tail,YaH s ev rec tail ->Sep s tail.
Lemma YXv(s:state 64 F):Yf0 s ->Yf0(dec_clock s).
Proof.
intros(H&W&A);split;[exact(YfWb start s bs tx msg fence first H)|].
split;[exact(owned_packet_frame s(dec_clock s)_ _ _ _ _ eq_refl W)|].
intros ev rec tail(E&R&C).
apply(Yg9A s(dec_clock s)tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl).
exact(A ev rec tail(conj E(conj R(YhF(dec_clock s)s ev rec _ eq_refl C)))).
Qed.
Lemma Yg9E(s t:state 64 F)k:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->Yf0 s ->YZ s ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some k -> (YfDz s t k ->Yf0 t) ->Yf0 t.
Proof.
intros Before After M(P&Witness&Sep0)Arena Run Work Rest.
split;[exact(YfWc start s t k bs tx msg fence first M P Arena Run Work(fun O=>proj1(Rest O)))|].
destruct P as((B&X) &_).
pose proof B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
pose proof(Sep0 ev rec tail(conj Ev(conj Cur Spill)))as SepS.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YfE0 s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next&Keep)];[exact(proj2(Rest Other))|].
destruct(YXf start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp&_).
destruct(YlZ s t k(proj1 M)Run Work)as[Finish|(pc&u&b&j&Pc&Fetch&Call&Grade&End&Cost)]; [exact(proj2(Rest(or_introl Finish)))|].
destruct(Yq0(w2n b))eqn:Cb;[|exact(proj2(Rest(or_intror(ex_intro _ pc(ex_intro _ b(conj Pc(conj Fetch Cb)))))))].
set(en:=Ybj(YaX s)pc)in*.
split.
{ exact(owned_packet_frame u t _ _ _ _ _ End(Yg96 en u bs tx msg fence first ev rec b(YfKq b Cb)Fetch M Fr Gap Live Call(owned_packet_frame s en _ _ _ _ _ eq_refl Witness))). }
intros ev' rec' tail'(E&R&C).
pose proof(proj1 Next)as(Et&Crt&_).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(Ymx t ev rec _ Sp _ C)as Eq;injection Eq as<-.
apply(Yg9A u t tail bs pl rows n bo arr tx log buf address msg fence first lo End).
apply(Yg9D en u ev rec tail root stack b bs pl rows n bo arr tx log buf address msg fence first lo Before After Cb Fetch M Nest Live Full Call).
exact(Yg9A s en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl SepS).
Qed.
End Prefix.
Definition Yg9F {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->Yr0(dec_clock x)y j ->YbZ start y).
Theorem Yg9G input ctxt s0 k lower bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower) ->YA QG.entry_call start(lower) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in forall head,reached QG.entry_call start driver head ->Ywj start(Yc9 head)bs tx msg fence first -> (forall parent,packet_live head head parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo) ->YbZ start(Yc9 head) ->Yg9F start head lower bs pl rows n bo arr tx log buf address msg fence first lo -> (forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->YfDz(dec_clock x)y j ->Head y) ->forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<=clock x ->Head x/\YbZ start x.
Proof.
intros D start U P Before After Head head At Seed Packets SeedB Short Next x Prefix;induction Prefix as[|x y Past IH On Step];intros Active Time.
- split;[|exact SeedB];split;[exact Seed|];split.
{ destruct(Packets tx)as(prior& (rn&L&_&_&_&_&Rt&_) &_).
apply(owned_packet_frame head(Yc9 head)_ _ _ _ _ eq_refl).
exists(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
split;[exact Rt|split;[apply YkX|left;left;right;right;right;left;left;left;split;reflexivity]]. }
intros ev rec tail C;apply(Yg9A head(Yc9 head)tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl).
intros p r _;exact(Packets p).
- pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
destruct(IH On ltac:(lia))as(Hx&Bx).
pose proof(YXv start bs pl rows n bo arr tx log buf address msg fence first lo x Hx)as Live.
pose proof(reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Ymi start x Yb9(lower)M(Qaw.Yac guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
destruct(YaB YE YR(dec_clock x))as(j&W).
split;[|exact(Yg5s input ctxt s0 k lower head x y j D U P At Past On Step Active Time Bx W(Short x y j Past On Step Active Time Live Bx W))].
exact(Yg9E start bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)y j Before After(path_mapped _ _ _ _ M Visit)Live Arena Step W(Next x y j Past On Step Active Time Live Bx W)).
Qed.
Import QcI Qo9 QdU.
  Lemma YA0 {F}(start start' s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Yj t=Yj s ->YbZ start' t ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yf0 start' bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Frame Bank(((_&X) &R) &Witness&Sep).
pose proof(YfzE start' t Bank)as B.
assert(M:memory t=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(D:memaddrs t=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(C:forall e r tail,YaH t e r tail ->YaH s e r tail).
{ intros e r tail(E&K&Ch);rewrite G in E,K;exact(conj E(conj K(YhF t s _ _ _(eq_sym M)Ch))). }
split;[split;[split;[exact B|]|]|split;[exact(owned_packet_frame s t _ _ _ _ _ Frame Witness)|]].
- intros e r tail Ct.
destruct(X e r tail(C e r tail Ct))as((l&Xl) &Pk).
destruct B as(ev&rec&tail' &root&stack&Live&Nest&Spill&_).
pose proof(proj1 Live)as(Et&Crt&_).
destruct Ct as(E&K&Ch).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Crt in K;injection K as<-.
pose proof(Ymx t ev rec _ Spill _ Ch)as Eq;injection Eq as<-.
split;[exists l;exact(Ygk s t root stack ev rec tail' l Nest(f_equal(@Yx F)Frame)D Xl)|].
exact(YfRB s t root stack ev rec tail' Nest(proj1(proj2(proj1(proj2 Xl))))M Pk).
- intros e r tail Ct;exact(YiH s t _ _ _ _ _ _ M G D(f_equal(@be 64 F)Frame)(R e r tail(C e r tail Ct))).
- intros e r tail Ct;exact(Yg9A s t tail bs pl rows n bo arr tx log buf address msg fence first lo Frame(Sep e r tail(C e r tail Ct))).
Qed.
End QmI.
Module QbRv.
Import QbQu Qb8t QaG QnO QcI QJg QaH QbRq QmI Qb0 Qos QAc Qc5 QaP QJD QbN.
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
Import QN QzT Qas Qcu.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QcI QZ Qui QnK Qab QJ QAx Qgj FrameIterationWork QdE Qb5 QfK.
Section Finish.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=YhL(F:=F)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Definition parent_fields(x:state 64 F):=YLD x bs tx msg/\ (forall ev,YF x ev ->Ybh x ev msg) /\ forall child rec parent previous kind message rest,YaH x child rec((parent,previous)::rest) ->Yjk x rec parent previous kind message ->kind<>n2w 2 ->Ybh x parent msg/\holds(suspended_output parent rec)(memory x) /\ Ykq x bs tx msg fence first parent.
Let LP:=Yg90(F:=F)bs pl rows n bo arr tx log buf msg fence first packet address.
Let Post:=Yg92 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Definition Yg9H(x en z y:state 64 F):Prop:= (G y/\Live y) \/ (G z/\LP en z) \/ (parent_fields x/\ forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Yl en rec 16=panSem.Word(n2w 2) ->G z/\LP en z).
Lemma Yg9I start x:YbZ start x ->Ycr x ->YbG x msg ->Live x ->YLD x bs tx msg -> (forall ev,YF x ev ->Ybh x ev msg) ->Yfk bs pl rows n bo arr tx log builder msg fence first x.
Proof.
intros(ev&r&tail&root&stack& ((E&_) &_) &_&_&_&_&Buf&_) (child&rec&Fr&Low&Gap&St)Order(prior& (rn&L&_&_&_&_&Tables&_) &_)Reads Links.
pose proof(proj1 St)as Act;unfold YF in E,Act;rewrite E in Act;injection Act as<-.
exact(Yg5r x ev rec bs pl rows n bo arr tx log builder msg fence first Tables Order Reads Fr Low Gap St Buf(Links ev E)).
Qed.
Lemma Yg9J start s x en z y:Yj x=Yj s ->YbZ start x ->Ycr x ->YbG x msg ->Live x ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s ->Yg9H x en z y ->Post x en z y.
Proof.
intros Frame Bank Stack Order Lx Sep[Direct|[End|((Reads&Links&Fields) &Create)]].
- now left.
- right;right;exact End.
- destruct(YA0 start start s x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Frame Bank Sep)as(Head&_&All).
pose proof(Yg9I start x Bank Stack Order Lx Reads Links)as J.
right;left;refine(conj(ex_intro _ start(conj Bank Head))(conj(conj J _)(conj Create _))).
+intros child rec parent prev kind message rest Chain Link Kind.
destruct(Fields child rec parent prev kind message rest Chain Link Kind)as(L&O&R).
refine(conj L(conj O(conj R _)));intros Bad;exfalso.
exact(Bad(All child rec _ Chain parent prev(or_introl eq_refl))).
+intros _;right;intros rec parent _ _(child&prev&rest&Chain)Bad;exfalso.
exact(Bad(All child rec _ Chain parent prev(or_introl eq_refl))).
Qed.
Definition Yg9K(x y:state 64 F):Prop:=forall ep,evaluate(QdE.epilogue_call,x)=(None,ep) -> (G ep ->Live ep ->YkR x ep ->eval ep YlL=Some(ValWord(n2w 0)) ->reached Ybo x Ygg ep ->evaluate(Ygg,ep)=(None,y) ->Ycr y/\ forall en,Yj en=Yj ep ->reached Ygg ep Qcu.finish_body en ->G en ->Live en ->YkR x en -> (forall z rv,evaluate(Qcu.finish_body,en)=(Some(panSem.Return rv),z) ->Yj y=Yj z ->Yg9H x en z y) /\ (forall z exn,evaluate(Qcu.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) ->Yg85 en \/Yg9H x en z y)).
Theorem Yg9L start s x y:Yj x=Yj s ->YbZ start x ->Ycr x ->YbG x msg ->Live x ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s ->Yg9K x y ->Yg93 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y.
Proof.
intros Frame Bank Pl Order Lx Sep Sites ep E A B C D H Run.
destruct(Sites ep E A B C D H Run)as(Stack&Body);split;[exact Stack|].
intros en Same At Gen Len Protect.
destruct(Body en Same At Gen Len Protect)as(Ret&Err);split.
- intros z rv R Z;exact(Yg9J start s x en z y Frame Bank Pl Order Lx Sep(Ret z rv R Z)).
- intros z exn R;destruct(Err z exn R)as[Room|Rest];[now left|right;exact(Yg9J start s x en z y Frame Bank Pl Order Lx Sep Rest)].
Qed.
End Finish.
Import Qa4 Qbq FrameIterationWork QaR Qap Qaz.
Definition Yg9M {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->YfDz(dec_clock x)y j ->Head y).
Import Qhw.
  Lemma Yt9 {F}(start s t:state 64 F):Yj t=Yj s ->clock t<=clock s ->YbZ start s ->YbZ start t.
Proof.
intros Frame Cut(ev&rec&tail&root&stack&Live&Nest&Spill&L&Banks&Buf&Ch).
assert(M:memory t=memory s)by exact(f_equal(@memory 64 F)Frame).
destruct(YXf start s t root stack ev rec tail Nest Spill L Cut ltac:(intros;now rewrite M))as(Sp&La).
exists ev,rec,tail,root,stack;split.
- change(QbW.YaC(Yj t)ev rec);now rewrite Frame.
- split;[exact Nest|split;[exact Sp|split;[exact La|split;[now rewrite M|]]]].
change(QbE.Yae(Yj t)ev/\ exists fp,FLOOKUP(globals(Yj t))(strlit "frame_mem_ptr")=Some(ValWord fp) /\ parked_buffers(memory(Yj t))fp((ev,rec)::tail)=true).
rewrite Frame;exact(conj Buf Ch).
Qed.
End QbRv.
Module QbRw.
Import Qbd QaU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QQ Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF.
Import Parameters.
Import QgR QadH QeY QaF Qb4X QadV Qwg QCs Qb5 QEM Qxf.
Lemma read_price_cases(op:word 8):Yeqw op -> (YdC0(w2n op)=true \/Yeqs(w2n op)=true) /\ (YdCQ(w2n op)=true \/w2n op=231 \/w2n op=232).
Proof.
unfold YdCQ,Yeqs,YdCP,YdC0,YdBG.
repeat rewrite orb_true_iff;repeat rewrite andb_true_iff;repeat rewrite N.leb_le;repeat rewrite N.eqb_eq.
intros[S|[P|[Sw|[C|[([] &J)|([] &X)]]]]];unfold YGL,YMz in*;tauto.
Qed.
Import QYo QqO QdD Qb4M Qb4N.
Theorem Yg9N {F}(s t:state 64 F)(op:word 8)bs pl rows n bo arr tx log builder msg fence first:YsF s op ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->Ye0 s bs pl rows n bo arr tx log builder msg fence first ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->Ye0 t bs pl rows n bo arr tx log builder msg fence first/\ YmQ bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros Check Fetch M Ix(ev&rec&a&b&Fr&Low&Gap&L)Call.
assert(Same:forall z r,evaluate(dispatcher,YaY s(w2w op))=(r,z) ->Yah r ->Yj z=Yj s).
{ intros z r Run Good.
destruct Check as[(Pop&Zero)|(Byte&owner&m&flag&Static)].
- exact(YeqV(YaY s(w2w op))z(w2w op)r Pop eq_refl(proj1 M)Zero Run).
- exact(proj2(YeqN(w2n op)(YaY s(w2w op))z owner m flag r Byte eq_refl(proj1 M)Static Run Good)). }
split.
- exact(proj2(Ydej s t ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap(conj(proj1 L)Ix) (fun z r Run Good=>YkI s z ev rec bs pl rows n bo arr tx log builder msg fence first(Same z r Run Good) (conj(proj1 L)Ix))Call)).
- exists ev,rec,a,b;refine(conj Fr(conj Low(conj Gap _))).
exact(YdBr s t ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first a b Fetch M Fr Low Gap L(fun z r Run Good=>Yhl s z ev rec bs pl rows n bo arr tx log builder msg fence first a b(Same z r Run Good)L)Call).
Qed.
End QbRw.
Module QbRx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd Qao Qaa QZ QaG QaF QJ.
Open Scope N_scope.
Import Parameters.
Import QQ Qe8 QlM QZ Qaa Qak Qaq QaU QaF Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdH QRk QlW QgS Qb4W QYY Qgp QadH QgR.
Definition Yg9O {F}(origin x:state 64 F)ev rec:=YSi origin x ev rec/\ forall off,off=168 \/off=176 ->Yl x ev off=Yl origin ev off.
Lemma Yg9P {F}(origin:state 64 F)(site:prog 64)(s:state 64 F)ev rec f args cost:YsM f=Some cost ->mapped s ->YH ev ->YN site f args ->forall p ls rt r z,Yg9O origin s ev rec ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->Yg9O origin z ev rec.
Proof.
intros Price M Fr Here p ls rt r z(Live&Slots)Entry Body Good.
split;[exact(Yeqq origin site s ev rec f args cost Price M Fr Here p ls rt r z Live Entry Body Good)|].
intros off Choice;rewrite<-(Slots off Choice).
pose proof(proj1(proj1 Live))as Ev.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
pose proof Entry as(vs&Args&Look&_).
set(en:=set_locals ls(dec_clock s))in*.
unfold YsM in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+destruct(YDO en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
unfold Yl;apply(proj2(proj2(YFR en z ev sp v Ev Read Body))).
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia.
+unfold Yl;now rewrite(f_equal fst(YQ0 en z tag ex(proj1 M)Body):memory z=memory en).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yxl en z ev v(proj1 M)Ev ltac:(lia)Body)as(Gl&Mem).
unfold Yl;apply Mem;left;rewrite Yo by lia;lia.
Qed.
Theorem Yg9Q {F}(s t:state 64 F)(op:word 8)bs pl rows n bo arr tx log builder msg fence first:Yss s op ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->YmQ bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros(other&Active&Short)Fetch M(ev&rec&a&b&Fr&Low&Gap&L)Call.
pose proof L as(St&G);unfold YF in Active;rewrite(proj1 St)in Active;injection Active as<-.
exists ev,rec,a,b;refine(conj Fr(conj Low(conj Gap _))).
apply(YdBr s t ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first a b Fetch M Fr Low Gap L);[|exact Call].
intros z r Run Good;set(en:=YaY s(w2w op))in*.
assert(Data:forall x y,Yx y=Yx x ->Yg9O s x ev rec ->Yg9O s y ev rec).
{ intros x y Eq(A&B);split;[exact(Ye1X s x y ev rec Eq A)|].
intros off H;unfold Yl;rewrite(f_equal fst Eq:memory y=memory x);exact(B off H). }
destruct(Yeqp ev rec(fun x=>Yg9O s x ev rec) (fun x H=>proj1(proj1 H))Data(fun site x=>Yg9P s site x ev rec)en z(w2w op)r Short eq_refl M Fr(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl))Run Good)as((Stack&Keys&Heap) &Slots).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact Stack|apply(YzV s z bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption].
- intros k In;apply Keys;apply in_or_app;right;apply in_or_app;now left.
Qed.
End QbRx.
Module QbRy.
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
Import Qwg QqO Qa3 QnR Qb4X QmH Qb4Y.
Theorem Yg9R {F}(s t:state 64 F)ev rec(op:word 8)bs pl rows n bo arr tx log builder msg fence first:Ybn s ev 16=0 ->w2n op<>71 ->w2n op<>74 ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yz,s)=(None,t) ->Yex t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Height NoBalance NoBlob Fetch M Fr Low Gap Live Run.
destruct(Yeqs(w2n op))eqn:Extra;[exact(Yeqt s t ev rec(w2n op)bs pl rows n bo arr tx log builder msg fence first Extra Fetch M Fr Low Gap Live Run)|].
destruct(YdC0(w2n op))eqn:Static;[exact(Ydeo s t ev rec op bs pl rows n bo arr tx log builder msg fence first(or_introl Static)Fetch M Fr Low Gap Live Run)|].
apply(Yeql s t ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first);try assumption.
rewrite Height;destruct(N.eq_dec(YuL(w2w op))0)as[Z|NZ];[destruct(Yeqv op Z Extra Static);contradiction|lia].
Qed.
End QbRy.
Module Qjl.
Import Qos QbRv QbRw QbRx Qa3 Qb5r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QQ QaG QaH QJ Qaf Qa4 FrameIterationWork Qb6 QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qac QsQ QbT FrameIterationWork QaB.
Import Parameters.
Import QgR QadH QMv QSx QnR QeY QrA Qzp QbQu Qb8t Qb0 Qpe QcI QbE QJ2 Qbq QaF Qb4X QbC2 QmH Qgp QbRy QadV Qwg QCs Qb5 QEM Qxf.
Lemma read_price_cases(op:word 8):Yeqw op -> (YdC0(w2n op)=true \/Yeqs(w2n op)=true) /\ (YdCQ(w2n op)=true \/w2n op=231 \/w2n op=232).
Proof.
unfold YdCQ,Yeqs,YdCP,YdC0,YdBG.
repeat rewrite orb_true_iff;repeat rewrite andb_true_iff;repeat rewrite N.leb_le;repeat rewrite N.eqb_eq.
intros[S|[P|[Sw|[C|[([] &J)|([] &X)]]]]];unfold YGL,YMz in*;tauto.
Qed.
Section Joint.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@YmQ F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix:= (fun x:state 64 F=>Ye0 x bs pl rows n bo arr tx log builder msg fence first).
Definition YuC(x:state 64 F):=Ix x/\W x.
Lemma Y4x(x y:state 64 F):Yj y=Yj x ->YuC x ->YuC y.
Proof.
intros E(I&B);split;[exact(YMG x y _ _ _ _ _ _ _ _ _ _ _ _ E I)|exact(Ypd bs pl rows n bo arr tx log builder msg fence first x y E B)].
Qed.
Lemma Yg9S(x start:state 64 F):YuC x ->YbZ start x ->Yfk bs pl rows n bo arr tx log builder msg fence first x/\(forall ev,YF x ev ->Ybh x ev msg).
Proof.
intros(I&W0) (ev&r&tail&root&stack& ((E&_) &_) &_&_&_&_&Buf&_).
pose proof W0 as(c&rec&a&b&Fr&Lo&Gap&St&_&_&Links).
pose proof(proj1 St)as A;unfold YF in E,A;rewrite A in E;injection E as<-.
split.
- split;[exact I|split;[exact W0|exists c,rec;exact(conj Fr(conj Gap(conj St Buf)))]].
- intros u U;unfold YF in U;rewrite A in U;now injection U as<-.
Qed.
  Definition Y0j(head a b:state 64 F):Prop:=exists pre next,driver_prefix head pre/\Yan Yar pre=true/\ evaluate(YR,dec_clock pre)=(None,next) /\Yan Yar next=true/\ Yj a=Yj(dec_clock pre) /\Yj b=Yj next/\ clock b=clock next/\clock b<clock pre.
Definition Yg9T(head:state 64 F)lower:Prop:= (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->Y0j head a b ->~YeuT a -> ~Ya b(strlit "go")(n2w 0) ->YuC a ->YuC b) /\ (forall a b(op:word 8),reached driver head Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Y0j head a b ->YuC a -> (~Yden a op ->~Yfd a op -> (forall ev,YF a ev ->Ybn a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\ (Ix b ->~Yf6F a op ->~Yfd a op ->W b)).
Theorem Yg9U head lower:mapped head ->YuC head ->Yg9T head lower ->forall x,driver_prefix head x ->lower<=clock x ->reached driver head Yb9 x/\(Yan Yar x=true ->YuC(dec_clock x)).
Proof.
intros Mh Seed(Finish&Other)x Past.
induction Past as[|u v Past IH On Iter];intro Bound.
- split;[apply Yaxo|intros _;exact(Y4x head(dec_clock(Yc9 head))eq_refl Seed)].
- destruct(Yfe u On)as(w&Guard&NZ&Cl).
pose proof(evaluate_clock _ _ _ _ Iter)as Clock;change(clock v<=clock u-1)in Clock.
assert(Strict:clock v<clock u)by lia.
destruct(IH ltac:(lia))as(At&Live).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
split;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None v Guard NZ Cl Iter(or_introl eq_refl))]|].
intro Again.
assert(Origin:forall a b,Yj a=Yj(dec_clock u) ->Yj b=Yj v ->clock b=clock v ->Y0j head a b).
{ intros a b A B E;assert(Lt:clock b<clock u)by lia;exists u,v;exact(conj Past(conj On(conj Iter(conj Again(conj A(conj B(conj E Lt))))))). }
specialize(Live On).
destruct(YbMz driver head _ v(YJ _ _(proj1 Mh)_ _ Inside)Inside Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
+assert(Go:~Ya fin(strlit "go")(n2w 0)).
{ intro Stop;destruct(Yfe _ Again)as(ww&Test&Pos&_).
pose proof(Ycy(dec_clock u)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yar eval]in Test;rewrite Go in Test;injection Test as<-;contradiction Pos;reflexivity. }
eapply(Y4x fin);[reflexivity|].
apply(Finish mid fin Site Done End Bound(Origin mid fin Frame eq_refl eq_refl));[|exact Go|exact(Y4x _ _ Frame Live)].
intros(Kind&Clean);apply Go.
assert(Epi:forall ep,evaluate(QdE.epilogue_call,mid)=(None,ep) ->Yj ep=Yj mid).
{ destruct Clean as[Ok|(z&Snap&Count)];intro ep;[exact(YdCY mid ep(YJ _ _(proj1 Mh)_ _ Site)Ok)|exact(YdCn mid ep z(YJ _ _(proj1 Mh)_ _ Site)Snap Count)]. }
destruct(YeuF mid fin Done Epi Kind End)as(ep&Same&Exit).
exact(YbMr ep fin Exit).
+eapply(Y4x out);[reflexivity|].
set(a:=Ybj(YaX(dec_clock u))pc)in*.
pose proof(Y4x(dec_clock u)a eq_refl Live)as La.
destruct(YUb a out Body)as(op&Fetch).
destruct(Other a out op Site Fetch Body Bound(Origin a out eq_refl eq_refl eq_refl)La)as(Index&More).
pose proof(path_mapped _ _ _ _ Mh Site)as Ma.
destruct La as(I&Wa).
destruct(classic(YsF a op))as[Early|Late].
{ exact(Yg9N a out op bs pl rows n bo arr tx log builder msg fence first Early Fetch Ma I Wa Body). }
assert(Post:Ix out).
{ destruct Wa as(ev&rec&ca&cb&Fr&Lo&Gap&Stack&_).
assert(Standard:Yden a op ->Ix out).
{ intro Test;exact(proj2(Ydeo a out ev rec op bs pl rows n bo arr tx log builder msg fence first Test Fetch Ma Fr Lo Gap(conj Stack I)Body)). }
destruct(classic(Yden a op))as[Test|No];[exact(Standard Test)|].
destruct(classic(Yeqw op))as[Price|Unpriced].
- destruct(proj1(read_price_cases op Price))as[Sw|Ext];[apply Standard;now left|].
exact(proj2(Yeqt a out ev rec(w2n op)bs pl rows n bo arr tx log builder msg fence first Ext Fetch Ma Fr Lo Gap(conj Stack I)Body)).
- pose proof(proj1 Stack)as Active.
destruct(classic(Yss a op))as[(c&E&Short)|Enough].
+unfold YF in E,Active;rewrite Active in E;injection E as<-.
exact(proj2(Yeql a out ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first Short Fetch Ma Fr Lo Gap(conj Stack I)Body)).
+destruct(classic(Ix out))as[Yes|Miss];[exact Yes|apply(Index No ltac:(unfold Yfd;tauto))].
intros c E Zero;unfold YF in E,Active;rewrite Active in E;injection E as<-.
destruct(classic(w2n op=71 \/w2n op=74))as[Yes|Not];[exact Yes|exfalso;apply Miss].
exact(proj2(Yg9R a out ev rec op bs pl rows n bo arr tx log builder msg fence first Zero ltac:(tauto)ltac:(tauto)Fetch Ma Fr Lo Gap(conj Stack I)Body)). }
split;[exact Post|].
*destruct(classic(Yf6F a op))as[Test|No].
2:{ destruct(classic(Yss a op))as[Short|Enough].
{ exact(Yg9Q a out op bs pl rows n bo arr tx log builder msg fence first Short Fetch Ma Wa Body). }
destruct(classic(Yeqw op))as[Price|Unpriced];[|exact(More Post No ltac:(unfold Yfd;tauto))].
destruct(proj2(read_price_cases op Price))as[Old|Ext].
- exfalso;apply No;left;now left.
- exact(YfHR a out(w2n op)bs pl rows n bo arr tx log builder msg fence first Ext Fetch Ma Wa Body). }
destruct Wa as(ev&rec&ca&cb&Fr&Lo&Gap&L).
exists ev,rec,ca,cb;refine(conj Fr(conj Lo(conj Gap _))).
destruct Test as[Test|Test].
-- exact(YdCT a out ev rec op bs pl rows n bo arr tx log builder msg fence first ca cb Test Fetch Ma Fr Lo Gap L Body).
-- exact(YdBs a out ev rec(w2w op)3 bs pl rows n bo arr tx log builder msg fence first ca cb Test Fetch Ma Fr Lo Gap L Body).
Qed.
End Joint.
Import QnO Qas Qb5 QbQw.
Theorem Yg9V {F} (head:state 64 F)lower bs pl rows n bo arr tx log buf msg fence first(packet:word 64)address:let builder:=BuilderKeyBuffer buf in mapped head ->Ycr head ->YbG head msg -> (forall ev,YF head ev ->Yae head ev) -> (forall parent,packet_live head head parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)) -> (YLD head bs tx msg/\(forall ev,YF head ev ->Ybh head ev msg)) ->Yg9T bs pl rows n bo arr tx log builder msg fence first head lower ->forall pre,driver_prefix head pre ->Yan Yar pre=true ->lower<=clock pre ->YuC bs pl rows n bo arr tx log builder msg fence first(dec_clock pre).
Proof.
intros builder M(ev&rec&Fr&Lo&Gap&St)Order Buf Packets(Seed&Links)Steps pre Prefix On Time.
pose proof(proj1 St)as E.
destruct(Packets ev)as(prior& (rn&L&_&_&_&_&Tables&_) &_).
destruct(Yg5r head ev rec bs pl rows n bo arr tx log builder msg fence first Tables Order Seed Fr Lo Gap St(Buf ev E) (Links ev E))as(I&W&_).
destruct(Yg9U bs pl rows n bo arr tx log builder msg fence first head lower M(conj I W)Steps pre Prefix Time)as(_&Live).
exact(Live On).
Qed.
Lemma Yg9W {F}(start pre:state 64 F)bs pl rows n bo arr tx log builder msg fence first:YuC bs pl rows n bo arr tx log builder msg fence first(dec_clock pre) ->YbZ start pre ->Yfk bs pl rows n bo arr tx log builder msg fence first(dec_clock pre).
Proof.
intros R B;exact(proj1(Yg9S bs pl rows n bo arr tx log builder msg fence first(dec_clock pre)start R(Yt9 start pre(dec_clock pre)eq_refl(N.le_sub_l _ _)B))).
Qed.
End Qjl.
Module QmA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Import panLang.
Import QQ QT QJ.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Import QaM QvB Qbp Qan QlY QlJ QG.
Import QkC.
Import QN QJ ProtectedGlobal.
Import Qaq Qav Qae.
Import alignment.
Import Qan QlY QaS Qpa Qfj.
Import words alignment.
Import panSem panProps.
Import SourceSemantics Parameters.
Import QN QT QJ Qaq QQ QG SiteTracker Qae.
Import extra.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qc7 QaS Qav Qbp QlJ QG Qan QlY Qpa Qfj.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi.
Import QbEx.
Lemma Yg9X:forallb(YaF YfWJ writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem Yg9Y {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YfWJ p=true ->reached QG.entry_call s p u ->YaK(w2n YG)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YfWL YgB _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YfWL Ynl _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YfWL YnR _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YbxI entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
refine(YnQ YFj c(w2n YG)Cc _ YfWJ Yg9X Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaU _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
Import QXL QaF Qae.
  Theorem YUk {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s Yz u ->Y5T u.
Proof.
intros M Base Reach.
assert(Ob:YfWJ Yz=true)by(vm_compute;reflexivity).
split;[exact(YHT s u Yz M Base Ob Reach)|].
intros hp Hp;destruct(Yg9Y s u Yz M Base Ob Reach)as(hp' &H&L1&L2).
unfold Yn in Hp;rewrite Hp in H;injection H as<-;exact L1.
Qed.
End QmA.
Module QbRz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QPP QsL Qao SiteTracker QbQz QJ QQ QT QN QzF ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics.
Import QaH Qah Qbq Qcu QG Qa4 QaR QaP FrameIterationWork.
Import QRt QkC Qav QlJ QfT Qae Qaw QbJ.
Definition Yg9Z(p:prog 64):=match p with|Dec k One(Var Global g)(Dec child One(Var Global e)_)=>bool_decide(k=strlit "rec") &&bool_decide(g=strlit "cur_cont") &&bool_decide(child=strlit "child") &&bool_decide(e=strlit "ev") |_=>false end.
Example child_return_heap_checks:forallb(YaF Yg9Z QkC.writer_family)(functions guestAst)=true/\ forallb(YaF Yg9Z YjX)(functions guestAst)=true/\ excludes_site Yg9Z YjX YgB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yg9a input ctxt s0 k fin:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Qcu.finish_body fin ->exists hp ew,Yn fin hp/\w2n hp<=scratchStart/\FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew).
Proof.
intros D start Hit;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct child_return_heap_checks as(Writers&Init&First).
destruct(Ydb2 start fin Yg9Z Qcu.finish_body M(Yac _ _ _ D)Writers Init eq_refl eq_refl First eq_refl Hit)as(hp&H&_&Bound&_).
destruct(YeV input ctxt s0 k _ _ fin(strlit "evm_empty")D Hit(or_introl eq_refl))as(ew&E).
exists hp,ew;auto.
Qed.
End QbRz.
Module QbS0.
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
Import QaG QJ QT Qao QQ ProtectedGlobal QcF Qko SiteTracker QZ.
Import panSem.
Import Qko Qdu QG QpN Qbj.
Import QRU QQ2 QaG QU QT Qac QQ QZ ProtectedGlobal Qas Qae Qab Qao.
Import Qb5d Q9P QaP Q9F Qb5e Qb5f QaM QcF Q2I QJ.
Import SiteTracker QsL QjD QCJ.
Import lemmas.
Import QT QU Qao QaG Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import QZ Qbj Qac Qej.
Import QcQ RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import alist.
Import QG QT QQ QZ QfG QaG QaH QJ Qa4 QaR Qab QU.
Import Qao FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Qae Q2I QQ2 QcF Qac Qbj.
Import extra.
Import Qub.
Import Qwe QQ2.
Import QPP QTK SiteTracker QFg QeL QsL QjD QuO QzF Qmo QZ Qao QaG Qej QQ Qae QT QJ QU Qac Qab.
Import QtH Qko QkC.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QU QaP Qao.
Import QZ QaG Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import Qbj Qac.
Import Qej Quw PlacedSites.
Import QcQ Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import Qkm Qo3.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau QDN.
Import Qit QSM QaT QjN QCF QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz QzF ProtectedGlobal.
Import QaP QWb QJ3 QbE QtH QuO QbRS Qmo QB6 QRo Qwe Qh8.
Import Qeg.
Import Q7S Qbj Qae QcQ QbRZ Qac Qbq QaR QaH Qbz Qa3 QaG QU QPa QPO Qoz Qtb QbL Qao QBG QQ.
Import QsL Qkt QU5 QjD QE6 QadW.
Import FrameIterationWork Qa4 QZ Qab Qcu Qex QJ QG QT.
Import QaX.
Import ffi.
Import Qo3 QaMd Qa3 QCF QAx.
Import QPP QtH SiteTracker QFg QeL QsL QjD QuO QzF Qmo Qao QaG Qej QQ QT QJ QU Qac.
Import Qau Quz Qab.
Import QaH Qbq Qcu QG Qa4 QaR QJ3 QaP QbE QZ FrameIterationWork.
Import QkC Qae Qtp Qh8 QTK QWb QbRz.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma Yg9b {F}(fin:state 64 F)(ev parent:word 64):mapped fin ->YF fin ev ->YH ev ->YH parent ->w2n ev<=w2n parent ->YqK fin ev ->forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent.
Proof.
intros M Ev Fc Fp Le Ready ds a D Mem Run.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ D))as Md.
assert(Ch:Ya ds(strlit "child")ev)by(unfold Ya;rewrite(YVn fin ds D);exact Ev).
assert(Rd:YqK ds ev).
{ apply(YfsM fin ds ev Mem);[exact(eq_trans(proj2 Md)(eq_sym(proj2 M)))|exact(reached_byte_order _ _ _ _(Yaa _ _ _ _ D))|exact Ready]. }
exact(YfsL ds a ev parent Md Ch Fc Fp Le Rd Run).
Qed.
  Theorem Yg9c input ctxt s0 k(fin:state 64 HostMemory.HostMemory)child rec parent prev(rd cp base sp cap fp:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Qcu.finish_body fin -> ((forall a,parent_watch parent prev a ->Yeq(w2n a)(globals fin))) -> (mapped fin) -> (FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child)) -> (FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec)) -> (memory fin rec=Word parent) -> (Yl fin rec 0=panSem.Word parent) -> (YH child) -> (YH parent) -> (w2n child+280<=w2n prev) -> (w2n prev+104<=w2n parent) -> (scratchStart<=w2n prev) -> (Yg8 fin parent) -> (Yl fin parent 144=panSem.Word rd) -> (Yl fin parent 216=panSem.Word cp) -> ((cp=n2w 0 \/w2n rd+w2n cp<=w2n prev)) -> (Yl fin parent 8=panSem.Word base) -> (Yl fin parent 16=panSem.Word sp) -> (Yl fin parent 232=panSem.Word cap) -> (w2n sp<w2n cap) -> (w2n cap<=1024) -> (w2n base+32*w2n cap<=w2n parent) -> ((w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base)) -> (holds(suspended_output parent rec)(memory fin)) -> (Yae fin parent) -> (FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp)) -> (w2n fp<=w2n prev) -> ((forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart)) -> ((forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrW mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16)) -> ((forall ds v a,lreach(Yh guestFn_finish_child)fin Yeo ds ->evaluate(Ydm,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent)) -> (YqK fin child) -> ((forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->evaluate(YcE,sn)=(None,mid) ->YqK mid child)) -> ((forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Ydm x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->Yjl(set_locals ls(dec_clock x))parent(YAj parent prev) /\YvD x(YAj parent prev))) ->YFp fin child rec parent prev.
Proof.
intros D start Reach H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H18 H19 H20 H21 H22 H23 H24 H26 H27 H28 H29 H32 H33 H35 H36 H37 H38.
destruct(Yg9a input ctxt s0 k fin D Reach)as(hp&ew&Hp&Hpl&Emp).
assert(Room:YrW fin parent prev)by(destruct H14 as[Z|L];[left;rewrite H13,Z;reflexivity|right;exists rd,cp;auto]).
assert(Le:w2n child<=w2n parent)by lia.
assert(Roll:forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent)by exact(Yg9b fin child parent H1 H2 H6 H7 Le H36).
exists rd,cp,hp,ew,base,sp,cap,fp.
split;[exact H0|].
split;[exact H1|].
split;[exact H2|].
split;[exact H3|].
split;[exact H4|].
split;[exact H5|].
split;[exact H6|].
split;[exact H7|].
split;[exact H8|].
split;[exact H9|].
split;[exact H10|].
split;[exact H11|].
split;[exact H12|].
split;[exact H13|].
split;[exact H14|].
split;[exact Hp|].
split;[exact Hpl|].
split;[exact Emp|].
split;[exact H18|].
split;[exact H19|].
split;[exact H20|].
split;[exact H21|].
split;[exact H22|].
split;[exact H23|].
split;[exact H24|].
split;[exact(fun L=>Yg62 fin parent rec H26 H27 L)|].
split;[exact H26|].
split;[exact H27|].
split;[exact H28|].
split;[exact H29|].
split;[exact(fun ds arm s len Dd Mem A W Run Sc Ev L0 L80=>YfsJ fin rec parent prev hp ew H1 H3 H5 H7 H11 Room H10 H9 Hp Hpl Emp Roll H32 ds arm s len parent rec Dd Mem A W Run Sc Ev L0 H3 L80)|].
split;[exact Roll|].
split;[exact H32|].
split;[exact H33|].
split;[exact(YfsT fin rec child parent H1 H2 H3 H5 H6 H7 Le H37)|].
split;[exact H35|].
split;[exact H36|].
split;[exact H37|].
exact H38.
Qed.
End QbS0.
Module QBn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qaa QZ QaG Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ Qaa QbK Qej QtN Qa6 QDC Qhw Qub Qwi Qkt Qa3 Qbz QPj Qgz QjT Qai Qbq QG QaR Qa4.
Import SourceSemantics.
Import QDb.
Import panSem.
Import Qbu Qbz Qej QtN Qao Qaa QZ Qa3 Qab.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QN QQ QdL.
Import asm.
Import Qqo Qa6 Qmk.
Import QZ Qaa Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8 Qej QaG.
Import FrameIterationWork.
Import QzF.
Import Qai Qa3 Qoa Qbu QG QJ Qau Qa8 QLu QaM QIL QCI.
Import QDb QG5.
Import Q4M QT QN QZ QQ Qa6 Qao Qaa.
Import QbK ProtectedGlobal Qab.
Import QPr QD7.
Import ffi.
Import Qzk Qex QvO.
Import ProtectedGlobal.
Import QPr QnJ QD7 QaP Qa6 QDC Qwi Qgz Qub.
Import QG Qai QJ Qa4 FrameIterationWork Qbq Qcu Qoz Qab QQ QN QT QaX QaH QZ QaG QaR.
Import Qao Qbu Qaa QbK Qgv Qvy Qej.
Import QcI Q0l QDb Qhw Qa3 Qkt Qbz QtN.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Lemma spill_head {F}(s:state 64 F)a b l:spill_chain s a b l ->exists t,l=(a,b)::t.
Proof. intros S;destruct S;eauto. Qed.
  Theorem Yg9d {F}(start s y:state 64 F)lower ev rec parent prev rest root stack fp:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->lower<=clock s ->nested_frames root stack((ev,rec)::(parent,prev)::rest) ->spill_chain s ev rec((ev,rec)::(parent,prev)::rest) ->launch_chain start s root rec stack ->parked_banks(memory s)((parent,prev)::rest)=true ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->parked_buffers(memory s)fp((ev,rec)::(parent,prev)::rest)=true ->clock y<=clock s ->Yei s y parent prev ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory s)rec 56)) -> (forall i,i=24 \/i=32 \/i=40 ->memory y(parent+n2w i)%w=memory s(parent+n2w i)%w) ->YF y parent ->FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) ->empty_word y ->Yg8 y parent ->Yvi y parent prev ->YbZ start y.
Proof.
intros M Base U P Low N Sp L PB Fp PBuf Clk Obs Fy Keep4 Act Cur Emp Pl Ex.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Sp as[|e r p0 q0 kind msg tl Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0&Ht);injection Ht as<- <- <-.
inversion L as[|r p1 kind1 st1 R8 R16 K1 Launched LP];subst.
assert(Ep:p1=prev).
{ destruct Link as(_&V&_);unfold Yl in*;congruence. }
subst p1.
destruct(YaL _ _ _ NP)as((FrP&GapP&_) &_).
assert(Obs16:forall i,List.In i[16;48;56] ->Yl y prev i=Yl s prev i).
{ intros i I;unfold Yl;apply Obs;apply(Y7l parent prev prev i GapP(or_introl eq_refl)); [destruct I as[<-|[<-|[<-|[]]]];lia|destruct I as[<-|[<-|[<-|[]]]];discriminate]. }
pose proof(YfEE start s y lower root stack0 ev rec parent prev rest M Base U P Low N LP Act Cur Obs16)as Rec.
destruct(YXf start s y root stack0 parent prev rest NP SpP LP Clk(fun a A=>Obs a A))as(SpY&LY).
assert(High:forall a,w2n parent+280<=w2n a ->memory y a=memory s a).
{ intros a Hi;apply Obs;split;[right;exact Hi|].
intro E;subst a;rewrite Yo in Hi by(pose proof(proj1(proj2 FrP));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(PBy:parked_banks(memory y)rest=true).
{ rewrite(YfE4 s y root stack0 parent prev rest NP High).
cbn[parked_banks]in PB;apply andb_true_iff in PB as(_&R);exact R. }
destruct(YfzG s y fp ev rec parent prev rest PBuf Fy)as(BufY&fp' &Fp' &PBufY).
{ intros a[->|[->|[->|C]]].
- exact(Keep4 24(or_introl eq_refl)).
- exact(Keep4 32(or_intror(or_introl eq_refl))).
- exact(Keep4 40(or_intror(or_intror eq_refl))).
- exact(Obs a(YfzI root stack0 parent prev rest a NP C)). }
exists parent,prev,rest,root,stack0.
split;[split;[split;[exact Act|split;[exact Cur|split;[exact Emp|exact Pl]]]|split;[exact Ex|exact Rec]]|].
split;[exact NP|split;[exact SpY|split;[exact LY|split;[exact PBy|split;[exact BufY|exists fp';split;[exact Fp'|exact PBufY]]]]]].
Qed.
End QBn.
Module Qn7.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Qaw QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qar Qap Qaz Qdu.
Import Qnw SiteTracker QbM Qw5.
Import QwY QU1 QQa QhS QT Qao Qam Qai Qnr QJ Qab QG QiS Qjf QQ Qah QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbM Qai QJ QG Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6 Qaw.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qai Qab QbM.
Import QiS SiteTracker.
Import Qjf Qjz QQ Qap Qdu QG QJ QT QU1 Qao Qam Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QfG.
Import Qkr.
Import QbM.
Import QT QaP Qao QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qam QaF Qaz Qap Qcp QbT Qa6 QDC Qub Qwi Qa3 Qbz QPj Qgz QjT Qbq QG Qaw QaR Qah Qar Qkt Qa4 Qex QAU Q5O Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ.
Import Q1K QfG QZT QcF QG QQ QT QJ Qaw Qah Qab QF5 QxB Qai.
Import Q8V Qam FrameIterationWork QbT Qex QaF Qcp Qgz QaH Qap Qaz Qao Qar.
Import QCW.
Import Relations.
Import Qbq QCW Qai Qa4 FrameIterationWork Qex Qa3 QaR QaH.
Import panSem.
Import Qbz Qar Qao Qa3 Qab.
Import lemmas.
Import QT QQ QdL.
Import asm.
Import Qqo Qap Qaz Qam Qa6 Qmk.
Import Qar Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8.
Import FrameIterationWork Qcp.
Import QzF Qos.
Import Qai Qap Qaz QT Qam QQ Qao Qa3 Qoa Qa6 Qar Qah QG QJ.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import QcI Qbq.
Import finite_map alist.
Import QT QJ QPa QG QPO Qoz Qtb QbL Qao QBG QQ Qcu QsL Qkt QU5 QE6.
Import Qa4 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG Qar QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QaR QfR.
Import Qa3 Qgz.
Import ProtectedGlobal.
Import QkC QiP QQ QT QJ Qap.
Import alist.
Import panProps.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB Qah Qaw QkC QBW Qtb QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QaH QT Qao QQ Qap Qaz QuX QbZ QiP Qab QbT.
Import FrameIterationWork.
Import QJ Qai Qar Qkr Qem QRI QCW.
Import Qam Qbs QaF QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QCW.
Import BBPc.
Import Qox Qgk QV5.
Import BBCopy QmA.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yg9e {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->YbZ start y.
Definition Yg9f {F}(start:state 64 F)lower:=Yg5R start lower/\Yg9e start lower.
Theorem Yg9g input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yg9f start lower ->Yg5p start lower.
Proof.
intros D start U P(Clean&Disp);split;[exact Clean|].
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(N.eq_dec(w2n op)32)as[E|N32].
- exfalso;apply NK;split;[exact E|exact(YUk start a M(Yac _ _ _ D)Site)].
- exact(Disp head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp N32 Pc Site Body Ey Fetch P2 Arena).
Qed.
  End Qn7.
Module QbS1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaU Qf6 QaF Qaz Qap Qaj QE8 Qa6 QDC Qub QbW Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QaR Qa4.
Import SourceSemantics.
Import QRI Ql9.
Import lemmas.
Import QbE QGK QaF Ql9 Qsa.
Open Scope N_scope.
  Lemma Yg9h {F}(s t:state 64 F)ev rec op(L:state 64 F->Prop):eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r -> (YdO s z ev rec/\Yjo z ev rec) \/(exists rv,r=Some(panSem.Return rv) /\L z)) ->evaluate(Yz,s)=(None,t) -> (YdO s t ev rec/\Yae t ev) \/(exists z,L z/\t=set_locals(locals s)z).
Proof.
intros Fetch M Fr Gap Action Call;set(en:=YaY s op)in*.
destruct(YaB YE Yz s)as(grade&W).
destruct(Yg2 s t op grade(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Action z _ Run Logic.I)as[(Bw&Bs)|(rv' &_&Lz)].
+left;split;[exact(Ysj s z _ ev rec eq_refl Bw)|exact(proj2(YPs z(set_locals(locals s)z)ev rec eq_refl Bs))].
+right;exists z;split;[exact Lz|reflexivity].
- destruct(Action z _ Run eq_refl)as[(Bw&Bs)|(rv' &E&_)];[|discriminate E].
left.
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct Bw as(Lz&Keep).
split.
+split.
*exact(YeB u t ev rec(f_equal(@Yx _)End)(Y93 entry u ev rec err v Mz Fr Gap Lz Arg Body)).
*intros a Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(eq_trans(YdzF entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body a Watch)(Keep a Watch)).
+destruct(YPs z entry ev rec eq_refl Bs)as((Ez&Cz&Bz&Sz) &Gz).
destruct(YYh entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et&Ct&Bt&St).
exact(proj2(YPs u t ev rec End(conj(conj Et(conj Ct(conj Bt St)))(YdcY entry u ev rec err v Mz Bz Ez Cz Fr Gap Arg Body Gz)))).
Qed.
End QbS1.
Module Qei.
Import QZ.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qdu.
Import Qnw QaU SiteTracker QbM Qw5.
Import QwY QU1 QQa QhS QZ QT Qao Qnr QJ Qab QG QiS Qjf QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT QbM QJ QG QZ Qao Qjz QcR QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qab QbM.
Import QiS SiteTracker.
Import Qjf Qjz Qdu QG QJ QT QaU QU1 Qao QZ Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QfG.
Import QbM.
Import QT QaP Qao QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import QZ QaU QAc Qcp Qa6 QDC Qub Qwi Qa3 Qbz QPj Qgz QjT Qbq QG QaR Qkt Qa4 Qex QcR Q5O.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ.
Import Q1K QfG QZT QcF QG QT QJ QZ Qab QF5 QxB.
Import Q8V FrameIterationWork Qex Qcp Qgz QaH Qao.
Import Relations.
Import Qbq Qa4 FrameIterationWork Qbu Qex Qa3 QZ QaR QaH.
Import panSem.
Import Qbu Qbz Qao QZ Qa3 Qab.
Import lemmas.
Import QT QdL.
Import asm.
Import Qqo Qa6 Qmk.
Import QZ Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8.
Import FrameIterationWork Qcp.
Import QdE QzF Qmo.
Import QT QZ Qao Qa3 Qoa Qa6 Qbu QG QJ Qae.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import QcI Qbq.
Import finite_map alist.
Import QT QJ QPa QG QPO Qoz Qtb QbL QZ Qao QBG Qcu QsL Qkt QU5 QE6.
Import Qa4 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QZ QaR QfR.
Import Qa3 Qgz.
Import ProtectedGlobal.
Import QkC QiP QT QJ.
Import alist.
Import panProps.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB QkC QBW Qtb QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QaH QT Qao QZ QuX QbZ QiP QcR Qab.
Import FrameIterationWork.
Import QJ Qem Qbu QRI.
Import Qae Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import BBPc.
Import Qgk QV5.
Import BBCopy.
Import Qko Qdu QG QpN.
Import QRU ProtectedGlobal Qas.
Import Qb5d Q9P Qbu Q9F Qb5e Qb5f QaM QsL QCJ.
Import QT Qao QZ QaH FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QdE QlE Qex Qnp Qcu QaU QjJ QcB Qbs Qae Q2I QQ2 QcF.
Import Qub.
Import QQ2.
Import QPP QTK QFg QsL QzF Qmo QtH Qko QkC QT QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import QaU.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qbu QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows Qas Qg7.
Import QDN.
Import Qit QSM QaT QjN QRz QRU Qbs.
Import QbZ QuX.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw QbQz.
Import QbRS QRo.
Import Qeg.
Import Q7S QbRZ.
Import QadW Qcp.
Import QlE Qo3 QaMd QCF QAx.
Import Qdu QcF Qaqm Qw5.
Import QPP QtH SiteTracker QFg QeL QsL QzF Qmo.
Import Qau QJ3 QkC Qh8 QTK Qbq QfW QdE Qoz QaX QaR Qgv QG5.
Import Q4M Qao.
Import Qzk QZ QT.
Import FrameIterationWork Qex.
Import QvO QJ.
Import ProtectedGlobal QcR.
Import Qab QaH QG QaU QPr QnJ QD7 Qbu QB6 QaP Qae Qa6 QAc QDC Qwi Qa4 Qgz Qub Q8v QbL Qcu QcI Qa3 Qkt Qbz.
Open Scope N_scope.
  Definition YwN(start:state 64 HostMemory.HostMemory)lower:= (forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->YbH(dec_clock x)y j ->lower+1<=clock y ->YbZ start x -> (forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->holds(suspended_output parent rec)(memory x)) /\ (forall rec prev,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yl x rec 8=panSem.Word prev ->w2n(Y8(memory x)rec 48)<=w2n prev) /\ (forall child rec parent prev,FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->Yl x rec 8=panSem.Word prev -> (forall mid ep en r z,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj(dec_clock x) ->evaluate(YeC,YaX(dec_clock x))=(None,mid) ->evaluate(QdE.epilogue_call,mid)=(None,ep) ->follows_route Yw7 YR(dec_clock x)YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcu.finish_body en ->reached QG.entry_call start Qcu.finish_body en ->Yj en=Yj ep ->evaluate(Qcu.finish_body,en)=(r,z) ->Yah r ->lower+1<=clock z -> (((forall ds a,lreach(Yh guestFn_finish_child)en Yeo ds ->memory ds=memory en ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart))) /\ (((forall ds v a,lreach(Yh guestFn_finish_child)en Yeo ds ->evaluate(Ydm,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) /\ (((forall x args body ls rt,lreach(Yh guestFn_finish_child)en Ydm x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->Yjl(set_locals ls(dec_clock x))parent(YAj parent prev) /\YvD x(YAj parent prev))))))).
  End Qei.
Module QbS2.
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
Import Qmk QaR QfR Qqm QJ.
Import alignment.
Import Qbb Qao Qa6 QN QT QnJ.
Import Parameters SourceSemantics.
Import Qab Q2f QPr.
Import SourceAllocation.
Import QD7 Qbz Qa3.
Import QT QN Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QaF QDC Qa3.
Import Qbz QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt.
Import QlD QeL Qi7 SiteTracker Qgz Qub Qo3.
Import Ql8 Qwi.
Import SourceSemantics.
Import QaF Qgz Qab.
Import Qbb SiteTracker.
Import QaM.
Import Qkj.
Import Qao Qoa QaM.
Import MessageFields.
Import Qa6 QDC Qub Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QaR Qa4 QRI.
Import QJ QT QN Qab Qbd QaF FrameIterationWork.
Import Qfo.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Yg9i op:(op=244 \/op=250) ->exists f,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\Yh(Yax op)=Yh f.
Proof. intros[->| ->];[exists guestFn_op_delegatecall|exists guestFn_op_staticcall];auto. Qed.
  Definition Yg9j {F}(s z:state 64 F)op:=exists e f0 en mid value t', (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) /\Yh(Yax op)=Yh f0/\ Yj e=Yj(YaY s(n2w op)) /\evaluate(Yh f0,e)=(Some(panSem.Return value),t') /\ Yj z=Yj t' /\reached(Yh f0)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yj t'=Yj mid.
  End QbS2.
Module ReachReturning.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaO Qav Qbp QbH QdO QbD QacU Qdu Qaj Qaq Qa5.
Import extra.
Import panSem panProps.
Import QN QT QJ Qaj QaU Qbn QFP Qab Qaq Qax QacV QIL.
Open Scope N_scope.
Local Opaque evaluate.
  Section ReachReturning.
Variables(mark:prog 64->bool)(allowX:funname->bool)(leaf:prog 64->bool)(allow:funname->bool).
Fixpoint rr_check(p:prog 64):bool:=if excludes_site mark allowX p then true else match p with|Dec _ _ _ b=>rr_check b|Seq a b=>rr_check a&&rr_check b&&(excludes_site mark allowX b||fallthrough_check leaf allow a) |If _ a b=>rr_check a&&rr_check b|DecCall _ _ f _ b=>allowX f&&(excludes_site mark allowX b||allow f) &&rr_check b|Call(Some(_,None))f _=>allowX f|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis transfer:forall x y,Yj y=Yj x ->P x ->P y.
Hypothesis leaves:forall q,leaf q=true ->YdE6 root start P q.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YdE7 root start P site f args.
Hypothesis closed:forallb(YaF mark allowX)(functions guestAst)=true.
End ReachReturning.
End ReachReturning.
Module QRL.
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
Import Qbb Qao Qa6 QN QT QnJ QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QD7 Qbz Qa3.
Import QT QN Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs Qak Qaq QaF QDC Qa3.
Import Qbz QaU QU2 Qkj.
Import ProtectedGlobal.
Import Qhz Qar QAt.
Import QlD QeL QbD QQ Qi7 SiteTracker Qgz Qub Qo3.
Import Qac QY Ql8 Qwi.
Import SourceSemantics.
Import QaF Qgz Qab.
Import Qar QbD Qbb SiteTracker.
Import QaM.
Import Qoa Qbo.
Import QaM QeL QZO.
Import Qmk Qj4 Qau Qa8.
Import QDC QPj QjT Qai Qbq Qaw QaR Qah.
Import Ql7.
Import QaP Qa6.
Import MessageFields.
Import QbM QwY Qjf QiS Qjz Qac.
Import QD7 Q2f Qkj QRI Qwi Qub Qbb Qgz QAt Qbz QmG QQa QbD Qar.
Import Qqh.
Import QN QT QJ QPa QG QPO Qoz Qaq Qtb QbL Qak QBG QQ Qcu QsL QU5 QY Qa4 Qab.
Import QaU Qkt.
Import FrameIterationWork Qbd QaF.
Import Qa9F Qa3 Qao QE6.
Import ProtectedGlobal Qa3D.
Import QbF2.
Import Base.
Import Qbo QaM QbZ QSV.
Import QN QT QJ QG QQ QaT Qab Qh7 Qhx QaX Qak Qac QbL Qbb Qg7 Qau.
Import Qa8 Qas.
Import words alignment.
Import panSem.
Import Qau QaT.
Import SourceSemantics Parameters.
Import Qai.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QQ QY QaX Qaq Qah QaT QG Qaw Qac Qak Qhf Qbo Qar QbY Qab Qau Qfw Qa8 Qbs.
Import Ast HostMemory.
Import Qaw Qah QY QG Qak QLu QaM Qbo QIL QbD Qadp.
Import QQ Qac QJ Qab Qg7.
Import Qaq Qch Qao.
Import QN QT QnJ Qau Qa8 QaT Qbs.
Import extra.
Import QaP Qh5 Qeg QmM Qai Qhl Qgv QY Qj7 Qh7 QaT Qbo Qar Qac QaYE.
Import Qbs.
Import QN QT Qak QG Qaw QQ QbD QJ QaM Qab QbM.
Import option.
Import ProtectedGlobal QaH.
Import QN QQ QT QJ.
Import alist.
Import panProps.
Import Qgb QaM QvB.
Import Qch Qaq Qc7 QkC QU2 Qbs QlD QeL Qo3.
Import Qbq Qai QG QbF2 QbM Qak Qbd QY QaF Qos Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker Qab.
Import Qbo QAt.
Import Qaw Qah QPj QbD.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QN QT Qao QQ Qar Qa6 Qgz Qub Qbb Qa3 Qard QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QG QfG QaH QY Qa4 QaR Qab Qak.
Import QaF Qac FrameIterationWork Qbd.
Import Qbq QaX Qcu Qeg Qai.
Import Q0J Qah Qaw QbCU QbCY QbCX Qar Qgk QaU QbD Qaq Q9c QbCP.
Import ProtectedGlobal.
Import QT QN QJ Qao QQ QbCe Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3 QAt Qbz Qbb.
Import list.
Import QbDS QV5 QbD Qbz QAt QdL Qqo.
Import Qmk.
Import Qar Qj4 QfR.
Import QG5.
Import Q4M QT QN QQ Qa6 Qao.
Import ProtectedGlobal Qab.
Import QPr QD7.
Import ffi.
Import Qzk Qex QvO.
Import QPr QnJ.
Import Qit.
Import QD7 QsL.
Import Qbs Qh5 Qbb Qgn.
Import QaP QXJ QadP Qwi Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz Qkf.
Import Qfv Qhz QiS Qjf Qaqq.
Import QhS QaU Qdu Qjz QAt QjT Qc7 Qak QaX Qac Qhf QbY Qfw Qa8 Qch Qa3 Qoa QLu.
Import QbD QIL.
Import Q0h.
Import QaH QaF FrameIterationWork.
Import QaR Qa4 QLT QCI Qaw.
Import QT Qj4 QbL Qbd QsC Qmk.
Import MessageFields.
Import QG5 QQ.
Import Qv2 Qab.
Import Qah QG Qa6 Qai Qar Qbq Qos Qau QSK Qub.
Import Qg7 ProtectedGlobal.
Import QaT Q6N QJ QaM Qbo QN Qaq QY Qao Qgv QbM.
Import finite_map alist.
Import Qvw Qaq Qv2 QkC QiP QzD QAE QaCq Qoz Qar QN QT QQ Qhz QsF Qai Ql7 Qaw.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma warm_safe:Yq8(Yh guestFn_warm_address).
Proof. unfold Yq8,YbLb;intros k I;cbn[YJJ map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma Yg9k:complete_pairs(Yh guestFn_warm_address)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg9l:Yq8(Yh guestFn_get_account).
Proof. unfold Yq8,YbLb;intros k I;cbn[YJJ map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma Yg9m:complete_pairs(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma Yg9n input ctxt s0 k lower(en z:state 64 HostMemory.HostMemory)body r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start body en ->Yq8 body ->complete_pairs body=true ->evaluate(body,en)=(r,z) ->Yah r ->lower<=clock z ->YZ en ->YZ z.
Proof.
intros D start U P Reach Safe Complete Run Fl Low Ar.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(B:base_addr start=n2w sourceBase)by exact(Yac _ _ _ D).
assert(HR:Yb2b r)by(destruct r as[[| | | |rv|tag ex|evt]|];cbn in Fl|-*;tauto).
exact(Ybhj QG.entry_call start lower C0 B U P(body,en)Reach Safe Complete r z Run HR Low Ar).
Qed.
  Lemma Yg9o input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y63 rec(set_locals ls(dec_clock x))) ->YcR(before_mark mark body)e(rjbL o ev rec)site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(Ys8 a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(Yfxx(before_mark mark body)e o ev rec site args Me Fe Gap Here Seeds x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
exact(conj Bz(conj Pz(Yg9n input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)warm_safe Yg9k Body Fl Lz(proj2(proj2 Ix))))).
Qed.
  Lemma Yg9p input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->YcR(before_mark mark body)e(rjbL o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(Ys8 a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->QJ.entry_call x'(strlit "get_account")args p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->reached QG.entry_call start(Yh guestFn_get_account)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\ga_rt(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(Ys8 a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' &Rp').
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' &_&Look' &_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(reached_trans _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))). }
pose proof(Yfxy input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
exact(conj Bz(conj Pz(Yg9n input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)Yg9l Yg9m Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End QRL.
Module ReachKey.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaO Qav Qbp QbH QdO QbD QacU Qdu Qaj Qaq Qa5.
Import extra.
Import panSem panProps.
Import QN QT QJ Qaj QaU Qbn QFP Qab Qaq Qax QacV QU QIL QaO Qbe.
Import ReachReturning Q0h.
Open Scope N_scope.
Local Opaque evaluate.
  Section ReachKey.
Variables(mark:prog 64->bool)(allowX:funname->bool)(leaf:prog 64->bool)(allow:funname->bool)(key:mlstring).
Fixpoint rrk_check(p:prog 64):bool:=if excludes_site mark allowX p then true else match p with|Dec name _ _ b=>negb(bool_decide(name=key)) &&rrk_check b|Seq a b=>rrk_check a&&rrk_check b&&framed key a&& (excludes_site mark allowX b||(fallthrough_check leaf allow a&&keeps_operand_on_descent key leaf a)) |If _ a b=>rrk_check a&&rrk_check b|DecCall name _ f _ b=>negb(bool_decide(name=key)) &&allowX f&&(excludes_site mark allowX b||allow f) &&rrk_check b|Call(Some(_,None))f _=>allowX f|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(w:word 64).
Hypothesis transfer:forall x y,Yj y=Yj x ->P x ->P y.
Hypothesis leaves:forall q,leaf q=true ->forall x t,reached root start q x ->P x ->Ya x key w ->evaluate(q,x)=(None,t) ->P t.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YdEz root start P key w site f args.
Hypothesis closed:forallb(YaF mark allowX)(functions guestAst)=true.
Theorem Yg9q p:rrk_check p=true ->forall s q t,code s=Yi ->reached root start p s ->P s ->Ya s key w ->reached p s q t ->mark q=true ->P t/\Ya t key w.
Proof.
induction p;intros Check st site fin C Root Init Key At Mark;cbn[rrk_check]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaU mark allowX closed _ _ _ _ C Safe At);congruence];try discriminate Check;destruct(Ya5 _ _ _ _ At)as[(_& ->)|(x&u&Edge&Tail)];try exact(conj Init Key);pose proof(YfB _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;repeat rewrite andb_true_iff in Check.
- destruct Check as(No&Check);inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(transfer st(set_var m val st)eq_refl Init)| |exact Tail|exact Mark].
apply Yat;[apply YdEy;exact No|exact Key].
- destruct Check as(((L&R) &Frame) &Prefix);inversion Edge;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|exact Cu|exact Next| | |exact Tail|exact Mark].
*apply orb_true_iff in Prefix as[Bad|Good];[pose proof(YaU mark allowX closed _ _ _ _ Cu Bad Tail);congruence|].
apply andb_true_iff in Good as(Good&KeepA).
eapply(YdF0 root start P key w transfer leaf allow leaves calls _ Good KeepA);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|exact Key|eassumption].
*match goal with L0:evaluate(p1,st)=(None,_)|-_=>unfold Ya;rewrite(Ybf key p1 Frame st _ None L0 Logic.I);exact Key end.
- destruct Check as(L&R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP mark allowX closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(YaU mark allowX closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as(((No&Allowed) &Effect) &Rest);inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP mark allowX closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(YaU mark allowX closed _ _ _ _ Cu Off Tail);congruence.
+apply orb_true_iff in Effect as[Excluded|Paid].
{ pose proof(YaU mark allowX closed _ _ _ _ Cu Excluded Tail);congruence. }
eapply IHp;[exact Rest|exact Cu|exact Next| | |exact Tail|exact Mark].
*lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>lazymatch goal with|-P ?endp=>apply(transfer z endp eq_refl)end;eapply(calls(DecCall m(shape_of val)m0 l x)m0 l Paid(conj eq_refl eq_refl));[exact Root|exact Init|exact Key|exact E|exact B]end.
*apply Yat;[apply YdEy;exact No|exact Key].
Qed.
End ReachKey.
End ReachKey.
Module QbS3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab QdL QZ.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Import alignment.
Import Qad Qbb QU Qao QZ Qa6 QN QT QnJ.
Import Parameters SourceSemantics.
Import Qab Q2f QPr.
Import SourceAllocation.
Import QD7 Qbz Qa3 QbW.
Import QT QN QU Qbd QaP Qao QZ Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QZ QDC Qa3.
Import Qbz QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt.
Import Qad QlD QeL Qi7 SiteTracker Qgz Qub Qo3.
Import Ql8 Qwi QbW.
Import SourceSemantics.
Import Qgz Qab Qcl.
Import Qbb SiteTracker.
Import QaM.
Import Qoa.
Import QaM QeL QZO.
Import Qmk Qj4 Qau Qa8.
Import QDC QPj QjT Qbq QaR.
Import QaP Qa6 Qcl.
Import MessageFields.
Import QbM QwY Qjf QiS Qjz.
Import QD7 Q2f Qad Qkj QRI Qwi Qub Qbb QbW Qgz QAt Qbz QmG QQa.
Import QN QT QJ QU QPa QPO Qoz Qtb QbL QZ QBG Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import FrameIterationWork Qbd.
Import Qa9F Qa3 Qao QE6.
Import ProtectedGlobal Qa3D.
Import QbF2.
Import Base.
Import QaM QbZ QSV.
Import QN QT QJ QaT Qad Qab QU QZ Qh7 Qhx QaX QbL Qbb Qg7 Qau.
Import Qa8 Qas.
Import words alignment.
Import panSem.
Import Qau QaT Qad.
Import SourceSemantics Parameters.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QaX Qad QaT QZ QU Qhf QbY Qab Qau Qfw Qa8 Qbs.
Import Ast HostMemory.
Import QLu QaM QIL Qp6 Qadp.
Import QU QJ Qab Qg7.
Import Qao.
Import QN QT QnJ QZ Qau Qa8 QaT Qad Qbs.
Import extra.
Import QaP Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 QaT QZ.
Import Qbs.
Import QN QT Qad QJ QaM Qab QU QbM.
Import option.
Import ProtectedGlobal QaH.
Import Qad QN QU QT QJ.
Import alist.
Import panProps.
Import Qgb QaM QvB.
Import Qc7 QkC QU2 Qbs Qad QlD QeL Qo3.
Import Qbq QbF2 QbM Qbd Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker Qab.
Import QAt.
Import QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QN QT QU QZ Qao Qa6 Qgz Qub QbW Qbb Qa3 Qard QJ Qcl.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ Qpg.
Import QZ QfG QaH Qa4 QaR Qab.
Import FrameIterationWork Qbd.
Import Qbq QaX Qcu Qeg.
Import Q0J QbCU QbCY QbCX Qgk Q9c QbCP.
Import ProtectedGlobal.
Import QT QN QJ Qao QU QbCe Qo7 QbCk Qi7 Qcl Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3 QAt Qbz Qbb.
Import list.
Import QbDS QV5 QbW Qbz QAt QdL Qqo.
Import Qmk.
Import Qj4 QfR.
Import QG5.
Import Q4M QT QN QU QZ Qa6 Qao.
Import ProtectedGlobal Qab.
Import QPr QD7.
Import ffi.
Import Qzk Qex QvO.
Import QPr QnJ.
Import Qit.
Import QD7 QsL.
Import Qbs Qh5 Qbb Qgn.
Import QaP QXJ QadP Qwi Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz.
Import Qfv Qhz QiS Qjf Qaqq.
Import QhS Qdu Qjz QAt QbW QjT Qc7 QaX Qhf QbY Qfw Qa8 Qa3 Qoa Qcl QLu.
Import Qp6 QIL.
Import Q0h.
Import QaH FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import QT QU Qj4 QbL Qbd QsC Qmk.
Import MessageFields.
Import QG5.
Import QZ Qab.
Import Qa6 Qbq Qad Qkl Qau QSK Qub.
Import Qg7 ProtectedGlobal.
Import QaT Q6N QJ QaM QN Qao Qgv QkQ QbM.
Import finite_map alist.
Import QkC QiP QzD QaCq Qoz QN QT Qhz Qa6 QsF Qp6 Qkl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yg9r {F}(x:state 64 F)ev rec:YaC x ev rec ->w2n Yy<=w2n rec.
Proof.
intro Sx;destruct(Yfq x ev rec Sx)as(sp&_&Lo&Hi).
change(w2n Yy)with scratchStart;lia.
Qed.
  Lemma Yg9s {F}(x:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first addr:Ygh x ev rec root bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->Ya x(strlit "addr")addr ->w2n Yy<=w2n rec ->Y63 rec x.
Proof.
intros(_&_&_& (L1&L2) & (account&storage& (RM& (fl&Rows) & (R1&R2))))Ev Addr HL.
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyR x bs tx hp msg fence first _ root fl account storage RM Hp Rows R1 R2)as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl x ev 168=Word(Yq account))by(rewrite TA,R1,<-L1;apply Ybt).
exists ev,account,hp,addr;exact(conj Ev(conj S168(conj Row(conj Hp(conj Lim(conj Addr HL)))))).
Qed.
End QbS3.
Module QbS4.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ Qav Qdu.
Import extra.
Import panSem panProps.
Import QT QJ Qab QacV QIL.
Import ReachReturning Q0h.
Import lemmas.
Import QT Qao Qab QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Import alignment.
Import Qbb Qao Qa6 QT QnJ.
Import Parameters SourceSemantics.
Import Qab Q2f QPr.
Import SourceAllocation.
Import QD7 Qbz Qa3.
Import QT Qb9 QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QDC Qa3.
Import Qbz QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt.
Import Qb9 QlD QeL Qi7 SiteTracker Qgz Qub Qo3.
Import Ql8 Qwi.
Import SourceSemantics.
Import Qgz Qab.
Import Qjy Qb9 Qbb SiteTracker.
Import QaM.
Import Qoa.
Import QaM QeL QZO.
Import Qmk Qj4 Qau Qa8.
Import QDC QPj QjT Qbq QaR.
Import Qav.
Import QaP Qa6.
Import MessageFields.
Import QbM QwY Qjf QiS Qjz.
Import QD7 Q2f Qkj QRI Qwi Qub Qbb Qgz QAt Qbz QmG QQa Qjy.
Import QT QJ QPa QPO Qoz Qtb QbL QBG Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import FrameIterationWork.
Import Qa9F Qa3 Qb9 Qao QE6.
Import ProtectedGlobal Qa3D.
Import QbF2.
Import Base.
Import QaM QbZ QSV.
Import QT QJ QaT Qab Qh7 Qhx QaX QbL Qbb Qg7 Qau.
Import Qa8 Qas.
Import words alignment.
Import Qau QaT.
Import SourceSemantics Parameters.
Import QT QJ QaM Qc7 ProtectedGlobal Qav.
Import QaX QaT Qhf QbY Qab Qau Qfw Qa8 Qbs.
Import Ast HostMemory.
Import QLu Qjy QIL Qb9 QHF Qadp.
Import Qg7.
Import Qao.
Import QnJ Qau Qa8.
Import QaP Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 QaT.
Import Qbs.
Import QT QJ QaM Qab QbM.
Import option.
Import ProtectedGlobal QaH.
Import QT QJ.
Import alist.
Import panProps.
Import Qgb QaM QvB.
Import Qav Qc7 QkC QU2 Qbs QlD QeL Qo3.
Import Qbq QbF2 QbM Qjy Qb9 Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker Qab.
Import QAt.
Import QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QT Qao Qa6 Qgz Qub Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QfG QaH Qa4 QaR Qab.
Import FrameIterationWork.
Import Qbq Qav QaX Qcu Qeg.
Import Q0J QbCU QbCY QbCX Qgk Q9c QbCP.
Import ProtectedGlobal.
Import QT QJ Qao QbCe Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3 QAt Qbz Qbb.
Import list.
Import QbDS QV5 Qbz QAt QdL Qqo.
Import Qmk.
Import Qj4 QfR.
Import QG5.
Import Q4M QT Qa6 Qao.
Import ProtectedGlobal Qab.
Import QPr QD7.
Import ffi.
Import Qzk Qex QvO.
Import QPr QnJ.
Import Qit.
Import QD7 QsL.
Import Qbs Qh5 Qbb Qgn.
Import QaP QXJ QadP Qwi Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz.
Import Qfv Qhz QiS Qjf Qaqq.
Import QhS Qdu Qjz QAt QjT Qc7 QaX Qhf QbY Qfw Qa8 Qa3 Qoa QLu Qjy.
Import QHF QIL.
Import Q0h QLg.
Import QaH FrameIterationWork.
Import QaR Qa4 QLT QCI QIc.
Import QT Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qab.
Import Qa6 Qbq Qau QSK Qub.
Import Qb9 Qg7 ProtectedGlobal.
Import QaT Qav Q6N QJ QaM Qao Qgv QbM.
Import finite_map alist.
Import QkC QiP.
Import QzD QaCq Qoz Qhz Qa6 Qdu Qjy QaM QLT.
Import QT QJ ProtectedGlobal Qgn.
Import Qzk.
Import ReachKey QIc QLg QHF QCI Qb9 Qav.
Open Scope N_scope.
Local Opaque evaluate.
  Definition wmark(key:mlstring)(q:panLang.prog 64):bool:=match q with|panLang.Call(Some(None,None))f[Var Local n]=>bool_decide(f=strlit "warm_address") &&bool_decide(n=key)|_=>false end.
Lemma Yg9t key q:wmark key q=true ->q=YdFO key.
Proof.
unfold wmark;intro H;destruct q;try discriminate H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply andb_true_iff in H as(H1&H2);apply bool_decide_spec in H1,H2;subst;reflexivity.
Qed.
Fixpoint grow_bad(m:panLang.prog 64->bool)(bad:list mlstring)(n:nat):list mlstring:=match n with O=>bad|S n'=>let nb:=List.map fst(List.filter(fun it=>negb(YaF m(fun f=>negb(YdB bad f))it))(functions guestAst))in if Nat.eqb(List.length nb)0 then bad else grow_bad m(bad++nb)n' end.
Definition Yg9u:=Eval vm_compute in grow_bad(wmark(Yhu 244))[]20.
Definition Yg9v:=Eval vm_compute in grow_bad(wmark(Yhu 250))[]20.
Definition wax(op:N)f:=negb(YdB(if N.eqb op 244 then Yg9u else Yg9v)f).
Definition wlf op(q:panLang.prog 64):bool:=YdEA q||wmark(Yhu op)q.
Definition wal f:=YdF1 f||bool_decide(f=strlit "calculate_delegation_cost").
Example warm_closed op:(op=244 \/op=250) ->forallb(YaF(wmark(Yhu op))(wax op))(functions guestAst)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Example warm_check op:(op=244 \/op=250) ->rrk_check(wmark(Yhu op))(wax op)(wlf op)wal(Yhu op)(Yot op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
  End QbS4.
Module QbS5.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ Qav Qdu Qaq.
Import extra.
Import panSem panProps.
Import QT QJ Qab Qaq QacV QIL.
Import ReachReturning Q0h.
Import lemmas.
Import QT Qao Qab QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Import alignment.
Import Qbb Qao Qa6 QT QnJ.
Import Parameters SourceSemantics.
Import Qab Q2f QPr.
Import SourceAllocation.
Import QD7 Qbz Qa3.
Import QT Qb9 QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs Qaq QDC Qa3.
Import Qbz QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt.
Import Qb9 QlD QeL Qi7 SiteTracker Qgz Qub Qo3.
Import Ql8 Qwi.
Import SourceSemantics.
Import Qgz Qab.
Import Qb9 Qbb SiteTracker.
Import QaM.
Import Qoa.
Import QaM QeL QZO.
Import Qmk Qj4 Qau Qa8.
Import QDC QPj QjT Qbq QaR.
Import Qav.
Import QaP Qa6.
Import MessageFields.
Import QbM QwY Qjf QiS Qjz.
Import QD7 Q2f Qkj QRI Qwi Qub Qbb Qgz QAt Qbz QmG QQa.
Import QT QJ QPa QPO Qoz Qaq Qtb QbL QBG Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import FrameIterationWork.
Import Qa9F Qa3 Qb9 Qao QE6.
Import ProtectedGlobal Qa3D.
Import QbF2.
Import Base.
Import QaM QbZ QSV.
Import QT QJ QaT Qab Qh7 Qhx QaX QbL Qbb Qg7 Qau.
Import Qa8 Qas.
Import words alignment.
Import Qau QaT.
Import SourceSemantics Parameters.
Import QT QJ QaM Qc7 ProtectedGlobal Qav.
Import QaX Qaq QaT Qhf QbY Qab Qau Qfw Qa8 Qbs.
Import Ast HostMemory.
Import QLu QIL Qb9 Qadp.
Import Qg7.
Import Qaq.
Import Qao.
Import QnJ Qau Qa8.
Import QaP Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 QaT.
Import Qbs.
Import QT QJ QaM Qab QbM.
Import option.
Import ProtectedGlobal QaH.
Import QT QJ.
Import alist.
Import panProps.
Import Qgb QaM QvB.
Import Qaq Qav Qc7 QkC QU2 Qbs QlD QeL Qo3.
Import Qbq QbF2 QbM Qb9 Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker Qab.
Import QAt.
Import QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QT Qao Qa6 Qgz Qub Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QfG QaH Qa4 QaR Qab.
Import FrameIterationWork.
Import Qbq Qav QaX Qcu Qeg.
Import Q0J QbCU QbCY QbCX Qgk Qaq Q9c QbCP.
Import ProtectedGlobal.
Import QT QJ Qao QbCe Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3 QAt Qbz Qbb.
Import list.
Import QbDS QV5 Qbz QAt QdL Qqo.
Import Qmk.
Import Qj4 QfR.
Import QG5.
Import Q4M QT Qa6 Qao.
Import ProtectedGlobal Qab.
Import QPr QD7.
Import ffi.
Import Qzk Qex QvO.
Import QPr QnJ.
Import Qit.
Import QD7 QsL.
Import Qbs Qh5 Qbb Qgn.
Import QaP QXJ QadP Qwi Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz.
Import Qfv Qhz QiS Qjf Qaqq.
Import QhS Qdu Qjz QAt QjT Qc7 QaX Qhf QbY Qfw Qa8 Qa3 Qoa QLu.
Import QIL.
Import Q0h.
Import QaH FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import QT Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qab.
Import Qa6 Qbq Qau QSK Qub.
Import Qb9 Qg7 ProtectedGlobal.
Import QaT Qav Q6N QJ QaM Qaq Qao Qgv QbM.
Import finite_map alist.
Import QiP.
Import QzD QaCq Qoz Qhz Qa6 Qdu QaM QLT.
Import ProtectedGlobal Qgn.
Import Qzk.
Import ReachKey QCI Qb9.
Import QhS Qaq QT QkC QaP QDL QaMl QJ QbS4 Qav.
Open Scope N_scope.
Local Opaque evaluate.
Fixpoint nsuffix n(p:panLang.prog 64):option(panLang.prog 64):=match n with|O=>Some p|S k=>match p with panLang.Seq _ q|panLang.Dec _ _ _ q|panLang.DecCall _ _ _ _ q=>nsuffix k q|_=>None end end.
Section SuffixReach.
Variables(m:panLang.prog 64->bool)(ax:funname->bool).
Fixpoint nonly n(p:panLang.prog 64):bool:=match n with|O=>true|S k=>negb(m p) &&match p with panLang.Seq a q=>excludes_site m ax a&&nonly k q|panLang.Dec _ _ _ q=>nonly k q|panLang.DecCall _ _ f _ q=>ax f&&nonly k q|_=>false end end.
Hypothesis closed:forallb(YaF m ax)(functions guestAst)=true.
  End SuffixReach.
  Definition wcall(q:panLang.prog 64):bool:=match q with|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "warm_address")|_=>false end.
Lemma Yg9w q f args:YN q f args ->f=strlit "warm_address" ->wcall q=true.
Proof. intros Here ->;destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[wcall];apply bool_decide_spec;reflexivity. Qed.
Definition Yg9x:=Eval vm_compute in grow_bad wcall[]20.
Definition wcx f:=negb(YdB Yg9x f).
Example wcall_closed:forallb(YaF wcall wcx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QbS5.
Module QAR.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ Qdu.
Import extra.
Import panSem panProps.
Import QT QJ Qab QacV QIL.
Import ReachReturning Q0h.
Import lemmas.
Import QT Qao Qab QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Import alignment.
Import Qbb Qao Qa6 QT QnJ.
Import Parameters SourceSemantics.
Import Qab Q2f QPr.
Import SourceAllocation.
Import QD7 Qbz Qa3.
Import QT QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QDC Qa3.
Import Qbz QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt.
Import QlD QeL Qi7 SiteTracker Qgz Qub Qo3.
Import Ql8 Qwi.
Import SourceSemantics.
Import Qgz Qab.
Import Qjy Qly Qbb SiteTracker.
Import QaM.
Import Qoa.
Import QaM QeL QZO.
Import Qmk Qj4 Qau Qa8.
Import QDC QPj QjT Qbq QaR.
Import QaP Qa6.
Import MessageFields.
Import QbM QwY Qjf QiS Qjz.
Import QD7 Q2f Qkj QRI Qwi Qub Qbb Qgz QAt Qbz QmG QQa Qjy Qly.
Import QT QJ QPa QPO Qoz Qtb QbL QBG Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import FrameIterationWork.
Import Qa9F Qa3 Qao QE6.
Import ProtectedGlobal Qa3D.
Import QbF2.
Import Base.
Import QaM QbZ QSV Qly.
Import QT QJ QaT Qab Qh7 Qhx QaX QbL Qbb Qg7 Qau.
Import Qa8 Qas.
Import words alignment.
Import Qau QaT.
Import SourceSemantics Parameters.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import QaX QaT Qhf QbY Qab Qau Qfw Qa8 Qbs.
Import Ast HostMemory.
Import QLu Qjy Qly QIL Qadp.
Import Qg7.
Import Qao.
Import QnJ Qau Qa8.
Import QaP Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 QaT.
Import Qbs.
Import QT QJ QaM Qab QbM.
Import option.
Import ProtectedGlobal QaH.
Import QT QJ.
Import alist.
Import panProps.
Import Qgb QaM QvB.
Import Qc7 QkC QU2 Qbs QlD QeL Qo3.
Import Qbq QbF2 QbM Qjy Qly Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker Qab.
Import QAt.
Import QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QT Qao Qa6 Qgz Qub Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QfG QaH Qa4 QaR Qab.
Import FrameIterationWork.
Import Qbq QaX Qcu Qeg.
Import Q0J QbCU QbCY QbCX Qgk Q9c QbCP.
Import ProtectedGlobal.
Import QT QJ Qao QbCe Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3 QAt Qbz Qbb.
Import list.
Import QbDS QV5 Qbz QAt QdL Qqo.
Import Qmk.
Import Qj4 QfR.
Import QG5.
Import Q4M QT Qa6 Qao.
Import ProtectedGlobal Qab.
Import QPr QD7.
Import ffi.
Import Qzk Qex QvO.
Import QPr QnJ.
Import Qit.
Import QD7 QsL.
Import Qbs Qh5 Qbb Qgn.
Import QaP QXJ QadP Qwi Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz.
Import Qfv Qhz QiS Qjf Qaqq.
Import QhS Qdu Qjz QAt QjT Qc7 QaX Qhf QbY Qfw Qa8 Qa3 Qoa QLu Qjy.
Import QIL Qly.
Import Q0h.
Import QaH FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import QT Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qab.
Import Qa6 Qbq Qau QSK Qub.
Import Qg7 ProtectedGlobal.
Import QaT Q6N QJ QaM Qao Qgv QbM.
Import finite_map alist.
Import QiP.
Import QzD QaCq Qoz Qhz Qa6 Qdu QaM QLT.
Import ProtectedGlobal Qgn.
Import Qzk.
Import ReachKey.
Import QhS QT QkC QaP QDL QaMl QJ QzF QbS5 Qjy QCI Qly.
Open Scope N_scope.
Local Opaque evaluate.
  Definition YfX(op:N):=if N.eqb op 244 then guestFn_op_delegatecall else guestFn_op_staticcall.
Example cut_setup op:(op=244 \/op=250) ->nsuffix 7(Ydw(Yh(YfX op)))=Some(Yot op).
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
  End QAR.
Module QbS6.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qav Qbp Qdu.
Import extra.
Import panSem panProps.
Import QN QT QJ Qab QacV QU QIL.
Import ReachReturning Q0h.
Import lemmas.
Import QT QN QU Qao Qab QdL.
Import asm.
Import Qmk QQ QaR QfR Qqm QJ.
Import alignment.
Import Qbb QU Qao Qa6 QN QT QnJ QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q2f QPr.
Import SourceAllocation.
Import QD7 Qbz Qa3.
Import QT QN QU QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QDC Qa3.
Import Ql3 QnC Qbz QU2 Qkj.
Import ProtectedGlobal.
Import Qhz Qar QAt.
Import QlD QeL QQ Qi7 SiteTracker Qgz Qub Qo3.
Import QY Ql8 Qwi.
Import SourceSemantics.
Import Qgz Qab.
Import Qar Qly Qbb SiteTracker.
Import QaM.
Import Qoa.
Import QaM QeL QZO.
Import Qmk Qj4 QGd Qb0 Qau Qa8.
Import QDC QPj QjT Qbq QaR.
Import Qav.
Import QaP Qa6.
Import MessageFields.
Import QbM QwY Qjf QiS Qjz Ql3.
Import QD7 Q2f Qkj QRI Qwi Qub Qbb Qgz QAt Qbz QbF1 QmG QQa Qly Qar.
Import QN QT QJ QU QPa QG QPO Qoz Qtb QbL QBG QQ Qcu QsL QU5 Qbp QY Qa4 Qab.
Import Qkt.
Import FrameIterationWork.
Import Qa9F Qa3 Qao QE6.
Import ProtectedGlobal Qa3D.
Import QbF2.
Import Base.
Import QaM QbZ QSV Qly.
Import QN QT QJ QG QQ QaT Qab QU Qh7 Qhx QaX QbL Qbb Qg7 Qau.
Import Qa8 Qas.
Import words alignment.
Import Qau QaT.
Import SourceSemantics Parameters.
Import QN QT QJ QaM Qc7 ProtectedGlobal Qav.
Import QQ QY QaX QaT QG QU Qbp Qhf Qar QbY Qab Qau Qfw Qa8 Qbs.
Import Ast HostMemory.
Import QnC.
Import QLu Qly QIL Qp6 Qadp.
Import Qg7.
Import Qao Qb0.
Import QnJ Qau Qa8.
Import QaP Qh5 Qeg QmM Qhl Qgv QY Qj7 Qh7 QaT Qar.
Import Qbs.
Import QN QT QG QQ QJ QaM Qab QU QbM.
Import option.
Import ProtectedGlobal QaH.
Import QN QU QQ QT QJ.
Import alist.
Import panProps.
Import Qgb QaM QvB Qbp.
Import Qav Qc7 QkC QU2 Qbs QlD QeL Qo3.
Import Qbq QG QbF2 QbM QY Qly Qb0 Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker Qab.
Import QAt.
Import QoC QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QN QT QU Qao QQ Qar Qa6 Qgz Qub Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QG QfG QaH QY Qa4 QaR Qab.
Import FrameIterationWork.
Import Qbq Qav QaX Qcu Qeg.
Import Q0J QbCU QbCY QbCX Qar Ql3 Qgk Q9c QbCP.
Import ProtectedGlobal.
Import QT QN QJ Qao QU QQ QbCe Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3 QAt Qbz Qbb.
Import list.
Import QbDS QV5 Qbz QAt QdL Qqo.
Import Qmk.
Import Qar Qj4 QfR.
Import Ql3 QG5.
Import Q4M QT QN QU QQ Qa6 Qao.
Import ProtectedGlobal Qab.
Import QPr QD7.
Import ffi.
Import Qzk Qex QvO.
Import QPr QnJ.
Import Qit.
Import QD7 QsL.
Import Qbs Qh5 Qbb Qgn.
Import QaP QXJ QadP Qwi Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz.
Import Qfv Qhz QiS Qjf Qaqq.
Import QhS Qdu Qjz QAt QjT Qc7 QaX Qbp Qhf QbY Qfw Qa8 Qa3 Qoa Ql3 QGd QnC QLu.
Import Qp6 QIL Qly.
Import Q0h.
Import QaH FrameIterationWork.
Import QaR Qa4 QLT QCI Qb0.
Import QT QU Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5 QQ.
Import Qab.
Import QG Qa6 Qar Qbq Qau QSK Qub.
Import Qg7 ProtectedGlobal.
Import QaT Qav Q6N QJ QaM QN QY Qao Qgv QbM.
Import finite_map alist.
Import QiP.
Import QzD QaCq Qoz Qar Qhz Qa6 Qb0 Qdu QaM QLT.
Import ProtectedGlobal Qgn.
Import Qzk.
Import ReachKey.
Import QG QY QhS QT QU QkC QaP QDL QaMl QJ Qav Qbp QzF QRk Qly Qab.
Import QN QQ QAR QbS5 QSG QoC QCI Qp6.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma Yg9y {F}(s mid:state 64 F)key f args ev rec root bs pl rows n bo arr tx log builder msg fence first cost:YsM f=Some cost ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Ygh s ev rec root bs pl rows n bo arr tx log builder msg fence first ->YyC s mid key f args ->Ygh mid ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Price M Fe Fr Place(Arenas&Ar&Stack&Links&a&b&G)Bind.
pose proof(YdDN s bs pl rows n bo arr tx log builder msg fence first root ev a b G Fe Links)as Child.
destruct(YZZ s mid key f args ev rec cost bs pl rows n bo arr tx log builder msg fence first a b Price M Fe(conj Stack Child)Bind)as((St&New) &High&Gl).
split;[destruct Arenas as(h&f' &top&Ptr&Ord);exists h,f',top;split;[unfold YaI in*;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in*;now rewrite Gl|split;[exact St|split;[exact(proj2(proj2 New))|]]].
exists a,b.
destruct Place as[->|Above];[exact New|].
destruct(YdDn s mid ev root High Fr Above)as(KeepA&KeepB).
assert(Share:Ybh mid root msg).
{ destruct G as(_& (floor&A&B&_) &_);destruct New as(_& (hp&Pa&Pb&_) & (At&Bt));unfold Ybh;split;congruence. }
exact(YdDN mid bs pl rows n bo arr tx log builder msg fence first ev root a b New Fr Share).
Qed.
Section ChainReach.
Variables(m:panLang.prog 64->bool)(ax:funname->bool)(key:mlstring).
Fixpoint donly n(p:panLang.prog 64):bool:=match n with|O=>true|S k=>negb(m p) &&match p with panLang.DecCall _ _ f _ q=>ax f&&match YsM f with Some _=>true|None=>false end&&donly k q|_=>false end end.
Hypothesis closed:forallb(YaF m ax)(functions guestAst)=true.
  Lemma Yg9z {F} ev rec root bs pl rows n0 bo arr tx log builder msg fence first nn:YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->forall p cut(s u:state 64 F)q bound,nsuffix nn p=Some cut ->donly nn p=true ->mapped s ->Ygh s ev rec root bs pl rows n0 bo arr tx log builder msg fence first -> (bound=true ->Ya s key(ev+n2w 240)%w) ->reached p s q u ->m q=true ->exists z,reached p s cut z/\reached cut z q u/\mapped z/\ Ygh z ev rec root bs pl rows n0 bo arr tx log builder msg fence first/\ (scanned_to key nn p bound=true ->Ya z key(ev+n2w 240)%w).
Proof.
intros Fe Fr Place;induction nn;intros p cut s u q bound Cut Check M Ps Prev At Mark.
- injection Cut as<-;exists s;split;[constructor|split;[exact At|split;[exact M|split;[exact Ps|]]]].
cbn[scanned_to];exact Prev.
- cbn[donly]in Check;apply andb_true_iff in Check as[Nm Rest].
destruct(Ya5 _ _ _ _ At)as[(<- &_)|(a&en&Edge&More)].
{ rewrite Mark in Nm;discriminate Nm. }
destruct p;try discriminate Rest;cbn[nsuffix]in Cut.
apply andb_true_iff in Rest as[AxP Dn];apply andb_true_iff in AxP as[Ax Pr].
destruct(YsM _)as[cost|]eqn:Price in Pr;[clear Pr|discriminate Pr].
pose proof(proj1 M)as C.
inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP m ax closed _ _ _ _ _ _ C E Ax)as Off end.
assert(Ce:panSem.code(set_locals ls(dec_clock s))=Yi)by exact C.
pose proof(YaU m ax closed _ _ _ _ Ce Off More);congruence.
+lazymatch type of More with reached _(set_var ?k ?val(set_locals _ ?z0))_ _=>lazymatch goal with E:QJ.entry_call s ?f ?args ?b ?ls ?rt,B:evaluate(?b,_)=(Some(panSem.Return val),z0)|-_=>assert(Bind:YyC s(set_var k val(set_locals(locals s)z0))k f args)by(destruct E as(vs&A&L&_);exists vs,b,ls,rt,val,z0;auto);pose proof(YI _ _ _ _ B M)as Mu;pose proof(Yg9y s _ k f args ev rec root bs pl rows n0 bo arr tx log builder msg fence first cost Price M Fe Fr Place Ps Bind)as Pm;pose proof Ps as(_&_&Stack&_);pose proof(YdEG key s _ ev bound k f args M(proj1 Stack)Bind Prev)as Km;destruct(IHnn _ cut(set_var k val(set_locals(locals s)z0))u q(YdEF key bound k f)Cut Dn Mu Pm Km More Mark)as(z&Path&Last&Mz&Pz&Kz);exists z;split;[exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Path)|split;[exact Last|split;[exact Mz|split;[exact Pz|]]]];cbn[scanned_to];rewrite Price;exact Kz end end.
Qed.
End ChainReach.
Example cut_donly op:(op=244 \/op=250) ->donly wcall wcx 7(Ydw(Yh(YfX op)))=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Example cut_scanned op:(op=244 \/op=250) ->scanned_to(Yhu op)7(Ydw(Yh(YfX op)))false=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
  End QbS6.
Module QbS7.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qar Qap Qaz Qdu.
Import Qnw SiteTracker QbM Qw5.
Import QwY QU1 QQa QhS QT Qao Qam Qnr QJ Qab QG QiS Qjf QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT QbM QJ QG Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qab QbM.
Import QiS SiteTracker.
Import Qjf Qjz Qap Qdu QG QJ QT QU1 Qao Qam Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QfG.
Import Qkr.
Import QbM.
Import QT QaP Qao QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qam QaF Qaz Qap Qcp QbT Qa6 QDC Qub Qwi Qa3 Qbz QPj Qgz QjT Qbq QG QaR Qar Qkt Qa4 Qex Q5O.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ.
Import Q1K QfG QZT QcF QG QT QJ Qab QF5 QxB.
Import Q8V Qam FrameIterationWork QbT Qex QaF Qcp Qgz QaH Qap Qaz Qao Qar.
Import QCW.
Import Relations.
Import Qbq QCW Qa4 FrameIterationWork Qex Qa3 QaR QaH.
Import panSem.
Import Qbz Qar Qao Qa3 Qab.
Import lemmas.
Import QT QdL.
Import asm.
Import Qqo Qap Qaz Qam Qa6 Qmk.
Import Qar Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8.
Import FrameIterationWork Qcp.
Import QzF.
Import Qap Qaz QT Qam Qao Qa3 Qoa Qa6 Qar QG QJ.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import QcI Qbq.
Import finite_map alist.
Import QT QJ QPa QG QPO Qoz Qtb QbL Qao QBG Qcu QsL Qkt QU5 QE6.
Import Qa4 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG Qar QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QaR QfR.
Import Qa3 Qgz.
Import ProtectedGlobal.
Import QkC QiP QT QJ Qap.
Import alist.
Import panProps.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB QkC QBW Qtb QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QaH QT Qao Qap Qaz QuX QbZ QiP Qab QbT.
Import FrameIterationWork.
Import QJ Qar Qkr Qem QRI QCW.
Import Qam Qbs QaF QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QCW.
Import BBPc.
Import Qgk QV5.
Import BBCopy.
Import Qko Qdu QG QpN.
Import QRU ProtectedGlobal Qas.
Import Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import QT Qao QaH QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 Qar SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import Qex Qam Qcu QjJ QcB Qbs Q2I QQ2 QcF.
Import Qub.
Import QQ2.
Import QPP QTK QFg QsL QzF Qko QkC QT QaP Qao.
Import Qex QaH QaF FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qap Qaz Qam.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb Qar SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows Qas Qg7.
Import Qit QSM QaT QjN QRz QRU Qbs.
Import QbZ QuX.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow QrD QwC Qo7 QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw QbQz.
Import QRo.
Import Qeg.
Import Q7S QbRZ.
Import QadW Qkr Qcp.
Import Qo3 QaMd QCF QAx.
Import Qdu QcF Qaqm Qw5.
Import QPP SiteTracker QFg QeL QsL QzF.
Import Qau QkC Qh8 QTK Qbq Qoz QaX Qgv QG5.
Import Q4M.
Import Qzk QbT.
Import FrameIterationWork Qex.
Import QvO.
Import ProtectedGlobal.
Import QaF QaH QG QPr Qar QD7 QaP.
Import QDC Qwi Qa4 Qgz Qub Q8v QbL Qcu QcI Qa3 Qkt Qbz Qab QdL Qmk.
Import QaR Qap Qaz QfR Qqm QJ.
Import Qbb Qam Qao Qa6 QT QnJ.
Import Qab Q2f QPr.
Import SourceAllocation.
Import QD7 Qa3.
Import Qbz.
Import QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt QlD QeL Qi7 Qub Qo3 Ql8 Qwi QaF Qgz Qab Qaz.
Import Qar Qbb SiteTracker.
Import QaM.
Import Qkj.
Import MessageFields.
Import QJ QT Qab QaF FrameIterationWork QbT.
Import QbS2.
Open Scope N_scope.
    Definition YgA0 {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9j a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->YbZ start y.
  End QbS7.
Module QbS8.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qar Qap Qaz Qaj Qdu QbD QgH QU.
Import Qnw SiteTracker QbM Qw5.
Import QwY QU1 QQa QhS QT Qao Qam Qnr QJ Qab QN QG QiS Qjf QQ Qah Qac Qaq QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT QU Qah QQ QbM Qac Qaq QJ QbD QN QG Qao Qjz QcF Qaj.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qab QbM.
Import QiS SiteTracker.
Import Qjf Qjz QQ Qap Qdu QbD Qaj QG QJ QN QT Qaq QU1 Qao Qam Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf QdS.
Import QfG.
Import Qkr Qsa.
Import QbM.
Import QT QN QU Qb9 Qbd QaP Qao QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qam QbD Qaq Qac QaF Qaz Qap Qaj Qcp QbT Qa6 QDC Qub QbW Qwi Qa3 Qbz QPj Qgz QjT Qbq QG QaR Qah Qar Qkt Qa4 Qex Ql9 QbE Q5O.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ.
Import Q1K QfG QZT QcF QG QQ QT QN QJ Qah QU Qab QF5 QxB Qaq.
Import Qaj Q8V Qam FrameIterationWork QbT Qex QaF Qcp Ql9 Qgz QbW QaH Qap Qaz Qao Qar Qbd.
Import QCW.
Import Relations.
Import Qbq QCW Qa4 FrameIterationWork QU Qex Qa3 Qac QaR QaH.
Import panSem.
Import Qbz Qar Qao Qa3 Qab.
Import lemmas.
Import QT QN QU QQ QdL.
Import asm.
Import Qqo Qap Qaz Qam Qa6 Qmk.
Import Qar Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8.
Import FrameIterationWork Qcp.
Import QzF QdS Qos.
Import Qsa Qap Qaz QT QN Qam QU QQ Qao Qa3 Qoa Qa6 Qac Qar Qah QG QJ.
Import ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu Qjy Qfo QaM Qbo QIL Qb9 Qaq QbD QCI.
Import QbE QcI Qbq Ql9.
Import finite_map alist.
Import QN QT QJ QU QPa QG QPO Qoz Qaq Qtb QbL Qao QBG Qaj QQ Qcu QsL Qkt QU5 QE6.
Import Qa4 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG Qar QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QaR QfR.
Import Qa3 Qgz.
Import Qaq ProtectedGlobal.
Import QkC QiP QN QU QQ QT QJ Qap.
Import alist.
Import panProps.
Import Qaj.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB Qah QkC Qaq QBW Qtb QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QaH QT QU Qao QN QQ Qap Qaz QuX Qbd QbZ QiP Qab QbT.
Import FrameIterationWork.
Import QJ Qar Qkr QbE Qem QRI QCW.
Import Qam Qbs QaF Ql9 QU2 Qub Qgz Qbz QAt QbW Qbb Qa6.
Import BBPc Ql9.
Import BBJump.
Import BBSwap.
Import QCW.
Import BBPc.
Import Qgk QnG QV5.
Import BBCopy.
Import Qko Qdu QG QpN.
Import QRU QQ ProtectedGlobal Qas.
Import Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import QT QN QU Qbd Qao QaH QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 Qar SiteTracker Qi7 Qaj QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import Qex Qam Qcu QjJ QcB Qbs Q2I QQ2 Qb9 QcF Qac Qaq QbD.
Import Qub.
Import QQ2.
Import QPP QTK QFg QsL QzF QdS Qko QkC QT QN QU Qb9 Qbd QaP Qao.
Import Qex QaH QaF FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qap Qaz Qam QbD Qaq Qac.
Import Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb Qar SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qah Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf Qbo QbY Qa8 QLx QqP QKW.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows Qas Qg7.
Import Qit QSM QaT QjN QRz QRU Qbs.
Import QbZ QuX.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow QrD QwC Qo7 QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw QbQz.
Import QRo.
Import Qeg.
Import Q7S QbRZ.
Import QadW Qkr Qcp.
Import Qo3 QaMd QCF QAx.
Import Qdu QcF Qaqm Qw5.
Import QPP SiteTracker QFg QeL QsL QzF QdS.
Import Qau QbE QkC Qh8 QTK Qbq Qoz Qac QaX Qgv QG5.
Import Q4M.
Import Qb9 Qzk QbT Qbd.
Import FrameIterationWork Qex.
Import QvO.
Import ProtectedGlobal.
Import QaF Qaj QaH QG Qah QbD Qaq QPr Qar QD7 QaP.
Import QDC Qwi Qa4 Qgz Qub Q8v QbL Qcu QcI Qa3 Qkt Qbz QbW Qab QdL Qmk.
Import QaR Qap Qaz QfR Qqm QJ.
Import Qbb Qam QU Qao Qa6 QN QT QnJ QQ.
Import QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QD7 Qa3.
Import Qbz.
Import QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt QlD QeL QQ Qi7 Qaj Qub Qo3 Qac Ql8 Qwi QbW QaF QgH Qgz Qab Qaz Qsa Ql9.
Import QdS Qar QbE Qjy Qb9 QbD Qbb SiteTracker.
Import QaM.
Import QaM QeL QZO.
Import Qmk Qj4 Qao.
Import QaP Qa6 Qkt ProtectedGlobal QU.
Import QBG MessageFields.
Import QwY Qjf QiS Qjz QN QT QJ Qac Qaq.
Import QD7 Q2f Qkj QRI Qwi.
Import Qbb QAt Qbz QmG QQa.
Import Qaj Qqh QdS Qsa Qub Qbq QG Qah QQ QbF2 QbM QbT Qbd Qkr Qjy QbD Qb9 Qa3 QaF Qap Qaz Qcp Qos QbW.
Import FrameIterationWork Ql9.
Import Qfs Qgz Qa4 Q9c Q0J QbE Qar Qgk Ql8 QV5.
Import SiteTracker Qab.
Import QyV Qbo QbS7 Qkg QbF6 QbS2 QbS1 QgH Qfo QnG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition YgA1 {F}(s z:state 64 F):=exists e en mid value t',Yj e=Yj(YaY s(n2w 242)) /\evaluate(Yh guestFn_op_callcode,e)=(Some(panSem.Return value),t') /\ Yj z=Yj t' /\reached(Yh guestFn_op_callcode)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yj t'=Yj mid.
  Theorem YgA2 {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 242)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s -> (forall e,reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yj e=Yj(YaY s(n2w 242)) ->forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark Yb5(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args) ->evaluate(Yz,s)=(None,t) -> (YdO s t ev rec/\Yae t ev) \/(exists z,YgA1 s z/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(YiG _ start s t(n2w 242)(proj1 M)Root Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 242))(strlit "op")(n2w 242)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 242))=Yi)by exact(proj1 M).
assert(Op:242=241 \/242=242 \/242=244 \/242=250)by(right;left;reflexivity).
apply(Yg9h s t ev rec(n2w 242)(fun z=>YgA1 s z)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(YaY s(n2w 242)) ->Yx h=Yx s/\mapped h/\YaC h ev rec/\Yae h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeB s h ev rec MGh Sx)|split;[exact(Yee s h ev MGh Bf)|]]]].
unfold YZ,YaI in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfXv _ start _ z 242 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 242)with guestFn_op_callcode in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YfxR start h t' ev rec value Cs AtH Mh Fe Gap(WW h AtH En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm)].
+left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeB t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yee t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists h,en,mid,value,t';split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact Inner|split;[exact CallG|exact SFm]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXw _ start _ z 242 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 242)with guestFn_op_callcode in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YfxS start h t' ev rec exn Cs AtH Mh Fe Gap(WW h AtH En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeB t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Ytt t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
  Definition YgA3 {F}(start:state 64 F):=forall s e ev rec,reached QG.entry_call start Yz s ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yj e=Yj(YaY s(n2w 242)) ->YaC s ev rec ->forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark Yb5(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args.
  Definition YgA4 {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9j a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,YgA1 a z/\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->YbZ start y.
Theorem residuals5_of_6 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgA3 start ->YgA4 start lower ->YgA0 start lower.
Proof.
intros D start WW Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(N.eq_dec(w2n op)242)as[E242|N242].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44(fun H=>False_ind _(N242 H))P2 Arena). }
destruct(classic(exists z,YgA1 a z/\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44(fun _=>Lz)P2 Arena). }
apply(Yg5Y start x y u pc Bx Run Ey P2).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yaq=Some(ValWord(n2w 242)))by(rewrite Fetch,<-E242;reflexivity).
destruct(YgA2 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Re Fe=>WW a e ev rec Site Re Fe Ex)Body)as[Ok|Bad];[exact Ok|exfalso;exact(NLz Bad)].
Qed.
  End QbS8.
Module BBCall.
Import QZ.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Qg1 QkV Qb6 QbJ Qaw QdI QaH Qa4 FrameIterationWork.
Import Qvi QfF QaR Qbq QL3 QjT QNs Qka QR9 QtN Qcn Qci Qar Qrs Qp4 Qcm Qx1 QhN QhD Qej Qbm QSw QbP QaN QRv Qap Qaz QqX QfN Qxn Qaj Qd7 QaA QMy QzE Qdu Qbn Qbc QcZ Q3l QaJ QbD QgH QbOb QU.
Import Qnw Qhh Qm4 QaI Qaa QaU QbK QaG SiteTracker QbM QY QNj Qw5 Qc5.
Import QwY QU1 QQa QfZ Qag Qck Qcs Qcf Qk2 QhS Qak Q3c Qyt QdZ QUa QZ QT Qd5 Qao Qam Ql2 Qai QdC Qnr Qdt Qaf QJ Qab Qcd QuL QN QG Qis QZ8 Qi0 Q9R QbMk Q0y Q6n Qb1 Qrj Qdg Qca QiS Qjf QkG Qc1 Q1z QhA QQ Qah Qac Qaq Qvh QjX Qjr QmG Qjz QcQ.
Import Base.
Import SourceSemantics.
Import QTg QT QEd QU Qan Qah Q6Z Q9Q Qm2 QaE QQ QbM Qa9 QfP Qac Qai QdK Q4k Qaf Qaq QJ QbD QY QN Qdf QG Qay Qby Qak Q2Q Qn9 Q96 QZ Qao Qbm QaG QdC Qyt Qjz QcR QcF QcQ Qzv QcX Qaj.
Import Parameters.
Import extra.
Import QTp Q5M Qbj Qdt Qc1 Qvh Q1K Q33 QZT QRM QRD QcF Qcs QxB Qu2 QF5 QOq Qa6 Qaw.
Import Qlw Qdq QZ8 Qob QdK QbE5 QbB1 QbAy QAT Qd5 Qi0 Qys QfP QpC Qd2 Qav Qis QbB0 Qai QcE Qcd QuL QcQ Qb1 Qab QbM.
Import QiS SiteTracker.
Import Q6X Q3c Q1c QzE Qjf Qaa Qjz QaG QQ Qk2 QdZ QbK QcV QaI QaV Qap Qdu QbD Qaj QdC QZE QG QJ Qaf QN QT Qaq QY QaU Qbn QfZ QU1 Ql2 Qao Qag Qck Qam Qjr QZ Q9d Qm3 QbQg QQa.
Import list.
Import Q8B QfZ Qf2 QCy Qym QZj Q8p QbBU QbBV QbBX Q93 QbBh QAT Qys QrX Qko Qcf QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Ql2 Qnr Qnw Qol Qn3 Qjz Qlw Qis Qjf QRv QkZ Q6X QdS Qg1 Qn6.
Import QfG Qt6 Qcd Qj2 QKf QaD QaA.
Import QsQ Qkr QaB QMp QMv QrA QdH QdD QMc Qzp Qwg QaK Qml QGK Qsa QUL QHZ Q3I Q3L QYb.
Import Q2o QbM QfF QbEM QUw QFi.
Import QT QN QU Qb9 Qa2 QbA Qbd Qeo QkW QaP Qao QaG QlI QaH FrameIterationWork QJ Qab.
Import QmZ QaC Qdl Qbs QQ Qag ProtectedGlobal Qcs Qae Qad QY.
Import Qds Qhy Qam Qe8 QlM QmL QmY QdM QZ Qaa Qjh Qff QfX Qak QbD Qaq Qbj Qa9 QaU Qac Qh0 Qft QeU Qmr Qf6 QbK QaF Qn5 Qaz Qap Qbn Qaj Qmn Qnb Qej Qk1 QE8 QK7 Qqr QCs QuJ Qy1 QAc QaI QdZ Qck QqX Qcn QDV Qca Qbm QtN QLY Qcp QbT Qa6 QQ9 QDC Qvi Qhw Qub QbW Qwi Qa3 Qbz QfN Qd5 QNt QPj Qgz QjT Qe0 Qcm Qbq QG Qaf Qaw QaR Qah Qb6 Qar QLZ QSk Quv Q5w QDb Qkt QL3 Qa4 Qb1 QkL Qvh QV1 Qci QbN Qex QxS Q87 Qx2 QAk QgI QVQ QcR Qf3 Qih Qb7 QcE Qx5 QbED Qjs QoS QJg Qio Qy2 Q4O QlF QbJ QbEE QbEF QbEG QT5 QbEH QbEK QLW Qvt Qxf Ql9 Q2D QRw QbE QqC QaJ QbQA QmH QuV Q4a QXK QAU QoH QtI QbQP Q5O Qdw QbQh Qc1 Qai QlB QYd QED.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Quq Qs3 QDa Qvi QcE QfF QAk Qlw Qdt Q33 QbQF QbQG Qb1 QbQH QtP QjT QkL QbQE QfS QgV QgW QmJ Qg6 Qpg QdP Qb8 Qb7 QbQi Qdq Qmy Qr1.
Import Q1K QfG Q0y Q2o QZT QcF Qc1 QG QQ QT QN QJ Qaa Qaw Qah QU QZ QY Qab QdC Qrj QhA QOq QF5 Qye QxB Qxq Q0N Q95 QNQ QEC QNJ Qaq QTE Qm8 QlB QXK Qvh QFi Qai Qdg Qcs Qaf Qu2 QRD QRM Qag Qck QYd QED.
Import QaG Qaj Q8V QmH Qgp Qam FrameIterationWork QbT Qex QaF Qcp Ql9 Qgz QbW QaH Qap Qaz Qao Qd5 Qar Qbd.
Import Qmb QCW Qdw.
Import Relations.
Import QrP QTd Qbq QCW Qai QcE QaJ Qcm QqC Qa4 FrameIterationWork QU QaG Qaa Qbu Qih Qex Qa3 QY Qac Q4a QZ QaR Qb6 QbJ Qmb Qyj Qyi QaH.
Import QtI QJg QDb Qb1 QfF QDa QCf Quv QbN.
Import panSem.
Import QQT Qbu Quv QCf Qbz Qar Qp4 QcQ Qej QtN Qao Qaa QZ Qa3 QaI Qab QNt Qcn.
Import lemmas.
Import QT QN QU Qke Qt7 QQ QMZ QJH QaZ QaY Qls Qt1 QdL.
Import asm.
Import QPI Qqb QeI QB3 Qm5 Qnv Qp5 Qbr Qqo Qbt Qpn Qmg QbQ Qap Qaz Qbf Qa1 Qax QeR Qam QaI QaN Qa6 Qmk Qta.
Import QiF QZ Qaa Qkb Qar QhT Qj4 QaO QfR.
Import alignment.
Import QsL Qck QE6 QjD Qtb Qcs Qvn Qcu.
Import QP8 QSx Qej QjZ QeY QaG Qds.
Import QLb QYo QE8 Q9u QXh QrA Qgj Qih FrameIterationWork Qcp.
Import Qyh QdE Qff QcG QfX QeU Qbn QaB Qbe QqO QFP QSd QT8 QBm QzF QuO Q9L Qsy QTA QbA Qmo Q7t QbA4 QR7 QbA2 QVc QSy QC5 QTD QbA3 QCc QBx QuM QdS QV4 Qos QUX QbA9 Qjh Q67.
Import QK6 Qsa Qai Qap Qaz QT QN Qqt QgP Qam QaY QU QQ QZ QiF Qc2 Qao Qa3 QAf QFp Qoa QkN QaN QaI Qa6 QaZ QaO Qpm Qsu QmO Qa1 QaA QeR QCe Qk5 QsO Qcx QcZ QFz Ql3 Qbm Qa5 Qba Qax QeA QcU QfB Qk9 Qak QtG Qu7 QGm QGJ Qaf Qac QY Qar Qbu Qcl Qil Qah Qaa QgM Qju QbK Qn2 QG QbJ QJ QFS Qql Quc QIi QHf QF2 Qae Qca.
Import Qa2 Qc5 Qp2 Qk6 Qcn Qbi Qbj QAs QGd QG9 QdH Qjm Qb0 Qjv QG6 Qag ProtectedGlobal Qau Qa8 Qgm QcN.
Import QJ9 QdD QEV QK8 Qhh QLE Qd7 QnC QLt Qml QAl Qab Qaj QLu Qjy Qfo QFf Qqp Qly QaM Qbo QjS QIL Qb9 Qp6 QHF Qaq QbD QCI QF6 QLg QIc QQP QiH Q4X.
Import QSb QDb QbE QcI QXK Qbq Ql9 QkL QJg Qhw.
Import finite_map alist.
Import QN QT QJ Qaf QU QyL QaO QbI Qsy Qeb QPg Qcj QPa QG Qtw QAr QPO Qoz Qaq Qtb QlA QbL QPH QaB QZ Qet Qao QxG Qak QBG Qhh Qaj QbJ QQ QGG QRQ QbK Qcu QsL Qc5 QbA Qcs Qvn QFC QgG Qkt QU5 QjD QE6.
Import QdI Qbp QY Qa4 FrameIterationWork Qug.
Import Qon Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG Qar Q2G Qo8 QmU QjH QuK Qr8 Qi2 QbY QHw QAI Q4p QtV QsS Qe4 Qe5 QsP Qi6 QjK Q5o QTa QTu QpK Qf4 Q6a Qkk Q5I Q6m QSV QUO Qak QbQ QYI Q7i QXa QoB.
Import Qa4 FrameIterationWork QvO Qzk QZ Qbf QaR QfR.
Import QA9 Qih Qa3 Qf0 Qhb Qyj QRC QbN Qb4 QpF Qtv Qmv QFR Qon Q6y Qb1 Qgz QYd QmD.
Import Qaq Qaf Qch Ql7 Qvw QaEw Qlo Qdg Qv2 ProtectedGlobal Qq4 QcQ QmR QA2 QkZ Qav.
Import QbA QY QaJ QYC QkC QiP Qd2 Q8g Qad Qax QN QU Qev Qqk Qa1 Qkb Qbw Qda Qbr QQ QT Qfx QaB QnL QgB QlK Qph Qkd QJ QpJ QiN Qp3 QnQ QmP QmT Qdd Qap Qbt Qi4 QaA QeA Qet QhR Qpo.
Import alist.
Import panProps.
Import Qmc QqV Qpw QgE QcW QpG Qs7 Qs4 QfI QlK Qdx Qdb Qnn Qaj Qje.
Import Qgb Qr6 QrV Qqg Qqj Qtn Qtq Quo Qts QtA Qs0 Qtx Qlv Qt4.
Import Qsh ProtectedGlobal QnU Qf8 Qa2.
Import Qtt QrW Qlg Qo4 Qq9 Qtd QrC QaM Qn8 Qrv Qve Qr9 Qvb QvA QvB QvI Qup QqZ Qbp Qan QlY Qcr QlJ Qps QcT Qah Qaw QbI Qm1 Qm6 QkC Qaq Qcj Qch Qg0 Qvw Ql7 Qtw QBW Qtb QkU Qbw Qv2 Qag QvV QzD QA2 QmR QaJ QfT Qa4 QBy QAE QbF QBX QCD QCY Qj4 QbL Qet Qwv QsC QaO Qc5 QlV Qmk QxU QeR QkB QB5 Qft QvT.
Import MessageFields Qkb.
Import QRj Qnc QG5 QyH.
Import QY8 Qaf Qav QbP QIS QaW QJk QG QdW Qb8 Qbg QP0 Qdg QaH QXB Qc9 QwU QT Qax QU Qaa QaA Qao QaB QN QQ QdF QaI QaN Qap Qaz Qhm Qa1 QaL QZ QoC Qe8 Qzj Qzo QuX Qc2 QgS Qbd Qek Qlk QbZ Qo6 QaeF Q1U QiP Qqx QcG QcR Qab QbT Qsb QaZ.
Import FrameIterationWork Qon.
Import QJ QY QbB Qbe Qzw Qai QaV Qar QmD Q5T Qci Qcm Qkr QHZ QkL QVj QU3 QOA QL8 Qzq QlQ QWg QRw QbE QkE QGv QGa QTd Qem Qbu Qcl QRI Qwf QlW QuM QNn QbQj Qvt QLW QED QXK QFi QCW QYd.
Import QbQk QsQ QlF Qcn Q9N Q9O Qad Qae QfX QQI Qxf Q9Z QUL Qam QYY QuN Qb4M Qb4N Qgp QaQ Qb5 QeC QxP Qbs QsB QaF Ql9 QEM Qwg QbD5 QU2 QdU Qub Qhw Qgz QfC Qsf Qbz QAt Qe0 QbW Qma Qqr QM2 QM9 QME QO5 QuE Qeb Qbb QOI Qa6 Qom QaY QfD Q0W Q23 Q3a Qad1 QTY QCs.
Import BBPc QCR QCs Qwg Ql9.
Import QUw QED Qci Qcm.
Import QoO QbQl Qxf.
Import BBJump QbQm QEM.
Import BBSwap QbQn.
Import QoU QbQo QCW Qgp QoX QbQp.
Import QoY BBPc.
Import Qox QbQq Qgk QnG QbQr QbQs QbQt QXL QkE QFi QGv Qcl QV5.
Import BBCopy QmA.
Import QdK QdP QeX Qf9 QyK QSm Qck QAr Qko Qrw QfX QQD Q76 Qdu QG QfM QpN.
Import QAJ QSU QRU QIv Qzt QbK Qaf QQ QsB Qds QaE Qng ProtectedGlobal QaC Qas QaL.
Import QRF Qb5d Q9P QSD Qil Q0M Q51 Qbu Q9F Qb5e Qb5f QCc QQn Qdb QaM QbDl Qcf Q6Y Q82 QsL QjD QaO Q6i QCJ.
Import QT QN QU Qbd Qeo QkW Qao Qaa QZ QaG QlI QaH QaF FrameIterationWork QJ Qab.
Import Qxh QgP QlM Qnb QmZ Qa2 Qk1 Qmr Qty QcQ Qxd RunInvCont QqB Qxl QiH Qws.
Import SiteEm Qvq Qv0 QiP Ql7 QmR Qo6 Qav Qd2 Qwm PlacedSites Qmj Qr0 HandlerFam3 Quw Qwb Qvg CoreSites2 QvR Qwh Qus QrI QgS QvZ QvX QfP Qar Qax Qbw QcV QbH SiteTracker Qwj QrP Qq6 QvJ QjF Qe8 Qh0 Qbc Qwa Qv7 Qi7 QvK Qak Qaj QuY Qj4 Qft Qvp Qwd Qc2 Qbm Qow Qa6 QeL Qq1 QrD Qku QwC Qv1 Qgc QeZ QaY QaP QrB Qwu Qo7 Qhm Qbb Qwp Qv3 Qwl QpC CoreSites3 QaD Qut QbA Qey QvG.
Import QJ2 QdE Qzp QrA QY Qgj QlE QaZ QfK Qex QNB Qnp Qy1 Qam Q8i QuJ Qag QfB Qa1 Qcu QaU Qzw QjJ QcB Qkq QaQ Qbs Qae Qad QaV QbJ Q90 Q7R Q2I QQ2 Qb9 Qcs Qjh Qp8 QnA QcF QOP Q6I Q9o QTo Qpz Qac Qaq QbD Qbn Qka Qbj.
Import QQn Q91 QbRD Q8e Q7Y QCc QdK Q92 Q8m Q9j Qhw QOP QfM QSm Qub.
Import QbRE QR5 Qwe QQ2 QAr QzL.
Import QPP QTK QFg QEO QsL QjD QuO QzF Qmo QBm QC5 Qta Qcn Qsy Qdb QdS Qsd QcZ Qbr QSi Q4t QtH Qko QIA Qpa QkC Qav Qfj Qcv QaS QLI Qbv Qcs QT QN QU Qb9 Qa2 QbA Qbd Qeo QkW QaP QrB Qao.
Import Qaa QZ QaG QlI Qex QaH QaF FrameIterationWork QJ Qab QmZ QaC.
Import Qdl Qbs QQ Qag ProtectedGlobal Qae Qad QY Qds Qn5 Qf6 QbK.
Import Qhy Qap Qaz Qam Qe8 QlM QaU QmL QmY QdM Qjh Qff QfX Qak QbD Qaq Qbj Qa9 Qac Qh0 Qft Qaf.
Import QeU Qmr Qbn Qaj Qmn Qnb Qej Qk1 Qbc Qmj Quw PlacedSites.
Import Qxh Qvg QvZ QgP Qty QcQ Qa6 Qc2 Qbm Qxd RunInvCont QvX.
Import QfP QqB SiteEm Qv7 Qwa Qwd Qxl QiH Qi7.
Import QvK Qws QpC Qvq Qwl Qv0 QiP Ql7 QmR Qo6 Qd2 Qwm.
Import Qr0 HandlerFam3 Qwb CoreSites2 QvR Qwh Qp8 Qus QrI Qow CoreSites3.
Import Qut Qhm Qbb QgS Qwp Qar Qax Qbw Qv3 QcV QbH SiteTracker.
Import Qwj QrP Qq6 QvJ QjF QuY Qj4 Qvp QeL Qq1 QrD Qku QwC Qv1 Qgc QeZ QaY Qwu Qo7 Qa1 QaD Qey QvG QnA QCg QCm Qrw QId QEJ QbV QIa Qea Qc7 QbI QG Qdr Qch Qfe QLn QGE QKY QLc QAw QdV QLh QLH QC4 QBI QDl Qhx Qdp QEy QfI QgF Qcb Qkn QG1 QF8 QGn QGD QCp Qye Qbe Qw8 Qyn QfV Qan QaW Qah QaJ QcC Qa7 QyI Qbp QvV Qxq QbJ Qcr QdT QjA Qeg Qur Qd8 QvN Qgg QDk QnS QcY QGq Qe9 QHy Qai QuP Qlo Qgv QdR QgN QHe Qoz QbF QGH Qf9 QfL QbP QhS QaK Qht QBg QAu QGw Qdo Qnm QK1 QIy QK9 Qvn QaA QwS QCX QGl Qjb QHb QHp QKL QbL Qet QdF QfD QcG Qwv QsC QaO Qc5 Qs0 QlV Qhh Qca Qm8 Qd5 Qck QDU Qzs QCl Qw5 QCr QGW Qp4 Qvw Qv2 QDy QHX QGX QIj QgM QHa Qcl QyH.
Import QD8 QCC QHY QJJ Qj0 QKa LowCells QKl QKm QJK QJQ Qjv.
Import Qbu QJe QKE QIZ QjV QDX QKU Qaw Qdy Qfd QLy QLp QKC QKy QqK Qpl QBD QLG QLF Qc4 Qfw QbG Qcq QcP Qas Qay Qf7 Qbk Qfn QkX QaV QhJ QKF QIk QcX Qxu QeN Qiy Qcg Qbg Qby Qu6 Qun QDZ QEU QwH QtL QGR QIp Qe3 Qwt Qwq Qeu Qel QdB QjQ Qf5 QDH QeF QGh Qj9 QxO QFq Qqu QbC Qat Qkv Qa0 Qbl QaT Qbh QFK Qy9 QFw Qau QaL Qcw QLw QhL Qgh Qir Qii QaM Qcz Qhg Qbx Qdm Qgy Qg4 QaX Qa5 QcT Qfc Qce QeK Qee Qfq Qc8 QeS Qdn Qdh QcH QgD Qfi Qgs Qg5 Qef Qhe Qde QeV Qiw QhB Qip Qib Qhq QiE Qhf QiG Qie QiJ QiB Qij QiK QiA QhO QhW Qfm QgX QiO QiQ QiC QiL QiY QiT QiU Qho Qgr QiZ QiR QcS Qim Qeq Qi1 QiM Qiq Qh9 Qia Qbo Qcx QeE Qi5 QbY QiI QhF Qjk Qb8 Qjd QeB Qid Qjg Qix Qjj Qjn Qi9 Qfz Qgd QcJ Qi3 QdW QdG QeW Qgt QfU Qe6 Qhi QaE QbO QdQ Qd4 Qa8 Qg9 Qjt Qhk QhE Qdi Ql1 Qg0 Qcj Qeb Qhp QhG QlU QhX Qno Qd1 Qxm QbB QLx QqP QKW Qy0 QgY.
Import words alignment.
Import QLv QL0 QMe QLV QMV QNw QMk QM3 QFN QM5 QNx QM6 QNK QnX QNV Qyg QM4 QNv QNE Qm4 QMP QMO QNu Qju QjN Qhz Qbr Qk6 Qci QLU Qev Qqk Qkb Qda Qfx QaB QnL QgB QlK Qph Qkd QpJ QiN Qp3 QnQ QmP QmT Qdd Qbt Qi4 QeA QhR Qpo Qmc QqV Qpw QaN QgE QcW QpG QaI Qs7 Qs4 QaZ Qdx Qdb Qqg Qnn Qje Qgb Qr6 QrV Qqj Qtn Qtq Quo Qts QtA Qtx Qlv Qt4 Qsh QnU Qf8 Qtt QrW Qlg Qo4 Qq9 Qtd QrC Qn8 Qrv Qve Qr9 Qvb QvA QvB QvI Qup QqZ QlY QlJ Qps Qm1 Qm6 Qtw QBW Qtb QkU QzD QA2 QfT Qa4 QBy QAE QBX QCD QCY QL4 QMa QBG QMi Qk9 QMd QMF QNF Qkm Qj2 QNb QNT Qkt Qcd QdI Qc9 QhD Qf0 Qdc QcU Qn0 Qa3 Qgq QhT QpZ Qrx QrM QkB Qdz Qn4 QlZ Qge QtY QsD QCU QsR QsJ QtR QjY Qyf QwG QyL QeX QfB QxA Qul QOh QOa QNo QCB QCq QNL QNU QrX QMG QMf Qt1 QNM Qvk QlG Qd9 QBV QsG Qr5 QOi QtE.
Import Parameters SourceSemantics.
Import option.
Import QNc QxX QMC Qcf QLP QLC QK5 QKg QDF QLl QwZ QrL Qba QI9 QE1 QEx QLB QcZ QBL QNa Qe7 Qqb QBf QkR QFt QJ8 QMN QNk Qxt QAa QAL QHW QMb Qfc Qeq Qvk Qa7 QlG QtE QOj Qks Qh5 QmM Qhl Qnk Qof Qog QkM QgQ Qdj QdN Qes Qj7 Qhu Qj8 QiV QgJ Qoc Qjq QnD Qoh Qfu Qh7 Ql0 Qnx Qoi Qoj QnE Qgl Qhr Qd6 QeM Qpc Qe2 Qmw Qh3 Qlj QnP Qo2 Qna Qli Qm0 QkS QjC Qqz QsK Qp0 Qor Qzl QnT Qyr QmQ QuS Qfl QEb QxW QGC QGP QGQ QGV QGp QGt QOr Qwc QAM QcS QA8 QAv QzP QxR QJx QOw.
Import QOb QtC Qq4 Que Qo3 QNW LinRel QHc QD6 QGS QIf LinDom.
Import QHE QJ1 QNN QOK QEw QAT QLR QrX.
Import ZArith.
Import QAy Qf2 Qym QIB QIC QEW QJy QKG QLd QqD Qys QFT.
Import QdK QuE QyT QDL QMW QL6 RmdEffect ShaEffect.
Import QOL QOx QM1 QtE Qwc QAM QcS Qyg QFo QIM QIu Qsq QMS QN1 QtW QE3 Qx8 QI0 Qvj QvC QID QI1 QNy QLD QNm QIJ QN2 QNl QN3 QJs QOu QMh QyK QK3 QOt QCy QN9 QNC QOM Qxv QCJ QOD QON QNf QOV QHP QO0 QzA QOO.
Import QxX Qko Qrw Qku QcV SiteTracker Qey Qj0.
Import QdN Qs2 Qwo QpB QqH Qes Qae QaL QoE Qek Qe2 QeM QZ Qeg Qur Qa2 Qav QbA Qd2.
Import Classical.
Import QDB Qkm.
Import Qcr Qr5 Qv8 QHQ QOW Qbl QKo QJl QDD Qb0 Qbv QL7 Qa9 Qby QaE QOk QDY QIR QOl QH0 QEr Qx7 QwJ QCO QxH.
Import Qw6 QE9 Qmx FirstDirectRows QzA Qas Qg7.
Import QRu QNd QQ6 QMj QdO QOU QOJ QO7 Qj1 QNe QAQ QHU QaC QbU QcP QbG Qbi QaQ Qcy QP6 QOg Qbk Qfl QaK QkY QIe QKw QGL Qez Qa7 QDN QQy QAq QF7 QQ0 QDS QL5 QB7 QrE QQE QKX QR8 Qbh Qfk Qlc QKh QPq QJw QMq QtM.
Import QQJ QR2 QbC QSg QSz QPR QOv QMU QDe QMx QRJ QSL QMn QSe QoK QQ1 Qit Qsx QSf QSM QKP Qw9 QSo Qpt Qsj QTq QSP QSI QSC Qxr QeK QaT Qc8 Qa0 QxW QTx QDO QOm Qu3 QeG QTH QFL QII QGU QTI QjN QRz Qng QAJ QSU Q7X QU0 QRU QfX QQD Qbs Qjh QmY Q6v QmL QIv.
Import Qnc QbZ Q9t Qpm QA6 QxY Q8n QuX Qaks Qlk QaDD.
Import Q48 QUm QbEg QbRH Qq0.
Import SiteEm Qvq Qv0 QiP Qwm PlacedSites Qmj HandlerFam3 Quw Qwb Qvg CoreSites2 QvR Qwh Qp8 Qus QrI QgS QvZ QvX QfP QbH Qwj QrP Qq6 QvJ QjF Qe8 Qh0 Qbc Qwa Qv7 Qi7 QvK QuY Qj4 Qft Qvp Qwd Qow Qq1 QrD Qku QwC Qv1 Qgc QeZ QrB Qwu Qo7 Qhm Qwp Qv3 Qwl QpC CoreSites3 QaD Qut QvG QnA QCg QCm QcV Qr0 Qrw Qko QAy QFN Qvk Qf2.
Import Qym QIB QxX QD6 QGS QIf LinDom LinRel QHc QfL QDF QIC.
Import QbRG QEw QRF QbQz.
Import QbRI QbRJ QbRK QbRL QbR2 QbRM QbRN QzL QbRO QbRP QH5 Qbw QbRQ QbRS QRo QbRT QbRF QcC QaW QqC QS7 QTw QD0.
Import QeX Qf9 Qeg.
Import QvV.
Import Q7S QSA Qbj QQo QJi Q6o Q68 QbMi QbKn QbRU QbRW QbRX QbRZ Q4t Qrc Qny QnW QRC QaJs.
Import QadW QbB Qkr Qcp QsQ QBx.
Import QRc QlE QJ2 Q1t Qo3 QuM QAp QlW QDP QaMd QbRa QPW QWx Qt7 Qcf QCF QAx QAf Qxv QaY QZc QaV.
Import Ql7 QmR Qo6 Qd2 Qan QL3 Qdu Qaga Qbn QcF Qaqm Qw5 Qgj Qaqo Qadc Qadb QyK QNB Qa9A QjM.
Import Qxz QZF QdM QgP QYT QM0 QIt QDR Qqt QS0 QNY Qxt QAa.
Import QPP QtH QSi QR5 SiteTracker QFg QeL QEO Qey QsL QjD Qyh QuO QzF Qmo QBm QC5 Qta QeU Qsy Qdb QdS.
Import Qjm QCc Q9w QFv QTD QPy QcN Qau QmE Quz Qy9 QJ3 QbE QRt Qcj QkC Qav QlJ QfT QcT Qbp Qh8 QTK QWb QbRz QxK QbS0 Qb7 Qai QxF QAk QfF QcE QY Qbq QfW QlX QdE Qk4 Qzp QrA QdV Qbx QbF Qoz Qac QaX QaJ QFC QaG QGG QaK8 QkU Qzg QXi Qgv Qrs Qg1 QkV QlA QKQ Qis QqX Qvy QkL Qej Q07 Ql3 QTL QG5 QgM.
Import Q3v Qp4.
Import Q4M Q21 QS6 Q4x QRS Q5d Q3W Qbr Q1m Q1a.
Import QEY Qb9 Qzk Qwz QBC QbT Qbd.
Import QKB Qyi FrameIterationWork Qex Qf0.
Import QvO Qc2 QFm QFn QIK QJX Qhb QA9 Qih.
Import Qa2 ProtectedGlobal QcR QJO QJq Qf3.
Import Qhy QdZ QbN QKk QL2 QCj QAb QdC Qf6 QaF Qaj Qxn Qug QaH Qcd QdI Qba Qaf QG Qah Qag Qck QbA Qcs QbD Qaq QaU Qb1 QzE QuL Qc9 QFR Qon Qi0 Q2O QQY QiF Qca QbK QbJ Q4q QNG QPr Q4Y QVV QqM Q5z Qar QaS Q1A Q5l QIr QD7 QCE Q2C Qbu Q5G Q3Z Q0Z QNj QWE QG3 QB6 QPv QaP Qgi QwD Q30 QgC.
Import QdH QTZ QVk QnC QdD QAc QYc QYp QVp QYx QVl QDa QDC Qwi Qio Qjs QoS Qd5 QDV Qa4 Qsf Qgz Qub Qw2 QcQ Quv QCf Q8v QbL Qak Qcu QfK Qtp Qjp Qg3 QgG Qcm Qb6 Qcl Qvi Qbm QcI Q0l Q1q QDb Qhw Qa3 Qkt Qbz QtN Qcn QbW QBn Qox Qaw Qwe Qn7 Qet QdF Qab Qax QeI Qil QaO Qsz QdL QcG QVE QxU Qmk QV8 QhC.
Import QYm QKD Qbt QaR Qap Qaz QfR Qqm QJ QWw.
Import Qc5 QaBP QaBO QkS Qbe Qae QaCd Qad Qek QoE QbA1 Qh4 Qbb QaI QaN Qam QU QaA Qao Qec Qlp QaL Qat QZ QDE Qa6 Qaa QsX Qa1 QaB QN QT QGg QnJ QQ Qb9z Qh3 Qe2 Qsv QpB QaDi QqH Qes QaZ QaMy.
Import QaDj QSW QaCE QaAU QXb Qayo Qb9p Qayp Qzu QBM Qb9u QCu Qbe QQS Qes QQ QeM QaC6 QaBt QQx QOe QAh QS5 Qab QbA0 QU9 Qsz QxY Qb9y Q71 Q2f QnT QaS Qb9q Qdj QDE QbA1 QDv Ql0 QUd Qac QNG QCE QPr.
Import SourceAllocation.
Import QD7 QbAO Q4D QbAR QbAS Q71 QbAd Qjq QDE QbN Qa3.
Import QLZ QS0 QsB Qds Qmr QAc Qp2 Qmn QnC QaeL QVl QDa QVp QUg QgC Qbz QwD Qat QmL QDR QadF QIt QaS Qae QG3 QOz QdM Qcn Qej QtN QgP QmY Qty QaU Qe8 QlM QaG.
Import QbAf Qma Q3o QaQ Qbl Qa0 QaC Qbh QaK QeG Qbi QU2 Qkj QIr.
Import QbDU ProtectedGlobal QbDV QbDT QbDh QbDi.
Import Qhz QYz QdU QAt QVr Qsf QfC QbDg QbDX QLm QCS Qad Qbw Qax QlD QeL QQ QbDf QbDW QbAr QaA Qi7 QqD Qbn Qaj Qhw Qub Qe0 QGa Qo3 Qaa Qac QY QHJ Ql8 Q1V Qwi QbW QbDk QaF QgH Qo9 Qf6 QfN Q29 Qgz QdZ Qab QxP QeC Qaz QbDp QbDt QbDv Q62 Qk5 QCe Qbu Qvi QbDu QaI QH5 Qa60 Qa2 Qbm Qcl QfX Qsa QbDs QuO Qsu Q3O QNz Qbj Ql9 QaD.
Import QAe QdS Qar QbE QBj Qjy Qly QqB QgS QkX Qbc QfP QlW Qzn QhK Qb9 Qff QbD QaN Qbb Qhm Qq0 QiH SiteTracker.
Import QbDw QFI QaM Qqp.
Import QbDx.
Import QbDy Qlh QbDz.
Import QNz QbHr QbCv Qxf QadQ.
Import QadG Qn6 QUL QGK Qak Qzw Qeo.
Import Qei QBj QaM QfP QeL QaKt QZO Qa7W.
Import QNY Qmk Qj4 QM0 QaN QdH Qad0 QqO QjZ Q62 QH5 QuO Qa60 Qca QkG QbE1 QaiZ QEV QdD QeY Qb4S Qds QbDm QbE3 Qjv QHo Qqp QJI Qadf QG3 QIr Qao Qpz.
Import QR9 Q0l QFC.
Import QRv QlB QkZ QcQ Qo6 Ql7 Qav QmR QRt Qbn Qcd Qd2 QbBS QbBR QRQ Qhh.
Import Qk2.
Import Qp2 Qju QgM Qk6 QoS Qa2 QaP Qa6 QbK Qkt QDV Qd5 Qmn ProtectedGlobal QaI QU Qcl.
Import Qd7 QzQ QCl QdF QlV Qa1 Qaa Qjs QUa QaA Qzs.
Import QsO QmO QaY QBG QGG QxG MessageFields.
Import QbE4 QwY Qjf Qm4 QwD QbBu QiS QbE6 Qjz QdC QaU QN QT QJ Qag Qck Qac Qaq QbBv Quz QFf Qk5 Ql3 QaG.
Import QDE Q4D QCE QD7 Q2f QXb Qes QaL Qad Qkj QbAh QRI QLZ QbAf QOz Qej QdM QVr QbAi QarA QEM Qf6 Qhy QfN QdZ Qar1 QLY QAc QtN Qwi Qvi Qbu.
Import Qbb QUg QaS Qae Q29 Qe0 QhM QfC QAt QgC Qma Qat QYz Qbz QbE7 QbF1 QmG QQa Qjr Qka.
Import QcG QaD QbJ Qba Qbj QSE QlW QuM QAp Qa9L Qaj Qbc QAD QnA Qcx QjP QCS QbDv Qqh QbDu Qpm QdS Qsa QaZ Qub Qbq Qai QG QY Qah QQ QeC Qo9 QbF2 QsY QbDw QbF0 Q4y QbM QaJ QC0 QbT Qbd QsQ Qkr QaB QbF4 QDc QRN QC7 Q4B Qjy Qly QbD Qb9 QCf Qa3 QbN QaF Qap Qaz Qb6 Q4N Qbm Qih Qcn Qc5 Qcp Qos Qb0 QJ3 QX4 QkL Q1q QLb QbW Qsf.
Import QCR Qhw QJg FrameIterationWork QdU Ql9.
Import Qfs Qvt QVj QDb QbE0 Qgz QbE8 QUP QOA QlQ Qa4 QbEB Q9c Qzq QaQ Qnl QL8 Q94 Q0J QbEC QU3 Qay Qmh QWg QED QbE Qar Qci Qmp QGv QFi QhK Qgk Ql8 QV5 Qnu QbEz Qns QXL.
Import QbDi QbDh QbDV QbDT SiteTracker Qab.
Import QyV Qbo QbS8 QbO1 QFE QbS7 Qkg QbF6 QbS2 QbS1 QgH QbF3 Qfo QnG Qn7.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition YgA5 {F}(s z:state 64 F):=exists e en mid value t',Yj e=Yj(YaY s(n2w 241)) /\evaluate(Yh guestFn_op_call,e)=(Some(panSem.Return value),t') /\ Yj z=Yj t' /\reached(Yh guestFn_op_call)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yj t'=Yj mid.
  Theorem YgA6 {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 241)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s -> (forall e,reached QG.entry_call start(Yh guestFn_op_call)e ->Yj e=Yj(YaY s(n2w 241)) ->forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark Yb5(Yh guestFn_op_call))e(rjbL e ev rec)site f args) ->evaluate(Yz,s)=(None,t) -> (YdO s t ev rec/\Yae t ev) \/(exists z,YgA5 s z/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(YiG _ start s t(n2w 241)(proj1 M)Root Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 241))(strlit "op")(n2w 241)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 241))=Yi)by exact(proj1 M).
assert(Op:241=241 \/241=242 \/241=244 \/241=250)by(left;reflexivity).
apply(Yg9h s t ev rec(n2w 241)(fun z=>YgA5 s z)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(YaY s(n2w 241)) ->Yx h=Yx s/\mapped h/\YaC h ev rec/\Yae h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeB s h ev rec MGh Sx)|split;[exact(Yee s h ev MGh Bf)|]]]].
unfold YZ,YaI in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfXv _ start _ z 241 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 241)with guestFn_op_call in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfxc start h t' ev rec value Cs AtH Mh Fe Gap(WW h AtH En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm)].
+left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeB t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yee t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists h,en,mid,value,t';split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact Inner|split;[exact CallG|exact SFm]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXw _ start _ z 241 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 241)with guestFn_op_call in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfxd start h t' ev rec exn Cs AtH Mh Fe Gap(WW h AtH En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeB t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Ytt t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
  Definition YgA7 {F}(start:state 64 F):=forall s e ev rec,reached QG.entry_call start Yz s ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yj e=Yj(YaY s(n2w 241)) ->YaC s ev rec ->forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark Yb5(Yh guestFn_op_call))e(rjbL e ev rec)site f args.
  Definition YgA8 {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9j a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,YgA1 a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,YgA5 a z/\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->YbZ start y.
Theorem residuals6_of_7 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgA7 start ->YgA8 start lower ->YgA4 start lower.
Proof.
intros D start WW Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(N.eq_dec(w2n op)241)as[E241|N241].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun H=>False_ind _(N241 H))P2 Arena). }
destruct(classic(exists z,YgA5 a z/\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun _=>Lz)P2 Arena). }
apply(Yg5Y start x y u pc Bx Run Ey P2).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yaq=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
destruct(YgA6 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Re Fe=>WW a e ev rec Site Re Fe Ex)Body)as[Ok|Bad];[exact Ok|exfalso;exact(NLz Bad)].
Qed.
  End BBCall.
Module QbS9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab QdL.
Import asm.
Import Qmk QQ QaR QfR Qqm QJ.
Import alignment.
Import Qbb QU Qao Qa6 Qaa QN QT QnJ QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QD7 Qbz Qa3 QbW.
Import QT QN QU Qb9 Qbd QaP Qao Qaa Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs Qak Qaq QDC Qa3.
Import Qbz QU2 Qkj.
Import ProtectedGlobal QAe.
Import Qhz Qar QAt.
Import Qb9 QlD QeL Qbc QbD QQ QBj Qi7 SiteTracker Qbn Qaj QNz Qgz Qub Qo3.
Import Qaa QbE Qff Qac QY Ql8 Qwi QbW.
Import SourceSemantics.
Import Qgz Qab Qbu Qcl Qsa QNz.
Import QAe Qar QbE QBj Qjy QqB QgS QkX Qbc QfP QlW Qb9 Qff QbD Qbb SiteTracker.
Import QFI QaM.
Import Qoa Qbo.
Import QNz QBj QaM QfP QeL QZO.
Import Qmk Qj4 Qau Qa8.
Import QDC QPj QjT Qbq QaR.
Import QaP Qa6 Qcl.
Import Qaa.
Import MessageFields.
Import QbM QwY Qjf QiS Qjz Qac QFf.
Import QD7 Q2f Qkj QRI Qwi Qbu Qub Qbb QbW Qgz QAt Qbz QmG QQa Qjy QbD Qar.
Import QSE QlW Qbc Qcx QjP Qqh Qsa.
Import QN QT QJ QU QPa QG QPO Qoz Qaq Qtb QbL Qak QBG QQ Qcu QsL QU5 QY Qa4 Qab.
Import Qkt.
Import FrameIterationWork Qbd.
Import Qbn Qa9F Qa3 Qb9 Qao QE6.
Import ProtectedGlobal Qa3D Qaj.
Import QbF2 QsY QDc QRN Qkg QbE.
Import Base.
Import Qbo QT QaM QbZ QSV QN QJ.
Import QDc Q49.
Import Qkg Qsa Qky Qxy QbF8 QVm QRN Qgz Qar Qa3 Qub Qbq QG QY QQ.
Import SourceSemantics Parameters.
Import QbF2 QsY QbM QDc QRN Qak QU QJ QT QN QQ Qbd QY Qjy QbD Qb9 Qa3 Qos QbW.
Import FrameIterationWork.
Import Qfs Qgz Qa4 Q9c Q0J QbE Qar Qgk Ql8 QV5.
Import SiteTracker Qab.
Import Qbo Qky QVm QbF8 Q49 Qte QbFA.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem YgA9 {F}(start e y o:state 64 F)ev rec r:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create2)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark YjF(Yh guestFn_op_create2))e(rjbL o ev rec)site f args) -> (forall site f args,YfYG f=true ->YN site f args ->YcR(before_mark YjF(Yh guestFn_op_create2))e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->evaluate(before_mark YjF(Yh guestFn_op_create2),e)=(r,y) ->YaZ r ->rjbL o ev rec y.
Proof.
intros Cs Root M Fe Gap Writers Fresh Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yjp Yni(effect_function YfYH 5)(before_mark YjF(Yh guestFn_op_create2))=true)by exact create2_prefix_checked.
refine(YBB _ e Q T _(Yp0 _ _ Q T YfYH _ M 5)M Yni _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold YfYH in B;rewrite !orb_true_iff in B;destruct B as[[B|Cr]|Cw].
3:exact(Fresh site f args Cw Here x p ls rt r0 z At Ix Enter Body Fl).
2:{ assert(Ar:arithmetic_reader 5 f=true)by(unfold YfY5 in Cr;rewrite !orb_true_iff in Cr;destruct Cr as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity).
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl). }
unfold cc_bnd,YsJ in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIQ in Rd;apply Ym0 in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkU _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSA(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybt _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(YkU _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgX YjF _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YGO start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
+apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Ga;subst f.
assert(Wg:(YdB Yia(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account"))=true)by(rewrite Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(YfxF x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
  Theorem YgAA {F}(start e t:state 64 F)ev rec ret:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create2)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark YjF(Yh guestFn_op_create2))e(rjbL e ev rec)site f args) -> (forall site f args,YfYG f=true ->YN site f args ->YcR(before_mark YjF(Yh guestFn_op_create2))e(rjbL e ev rec)site f args) -> (forall en,reached(Yh guestFn_op_create2)e YbU en ->Yfxp e ev rec en) ->YaC e ev rec ->Yae e ev ->YZ e ->evaluate(Yh guestFn_op_create2,e)=(Some(panSem.Return ret),t) ->qbb e ev rec t \/ (exists u2 last2,reached(Yh guestFn_op_create2)e Yc4 u2/\qbb e ev rec u2/\ evaluate(Yc4,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yj t=Yj last2).
Proof.
intros Cs Root M Fe Gap Writers Fresh WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(Yhd _ _ _ _ create2_cut _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YgA9 start e pre e ev rec None Cs Root M Fe Gap Writers Fresh Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&v&w' &En&Body&Sh1&Sh2&TailRun&SFw).
pose proof(YfYI u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Yqf e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:Yj t=Yj w')by(rewrite Exit;exact SFw).
destruct(Yfxq en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(YhJ e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOC post w' e ev rec QFI.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(Ys7 QFI.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(YhJ e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(Yfxf u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(QFI.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(reached_trans _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.
  Theorem YgAB {F}(start e t:state 64 F)ev rec ex:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create2)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark YjF(Yh guestFn_op_create2))e(rjbL e ev rec)site f args) -> (forall site f args,YfYG f=true ->YN site f args ->YcR(before_mark YjF(Yh guestFn_op_create2))e(rjbL e ev rec)site f args) -> (forall en,reached(Yh guestFn_op_create2)e YbU en ->Yfxp e ev rec en) ->YaC e ev rec ->Yae e ev ->YZ e -> (forall u2 last2 exn,reached(Yh guestFn_op_create2)e Yc4 u2 ->qbb e ev rec u2 ->evaluate(Yc4,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->evaluate(Yh guestFn_op_create2,e)=(Some(Exception(strlit "EvmErr")ex),t) ->qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Writers Fresh WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YEM _ _ _ create2_cut _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(YgA9 start e t e ev rec _ Cs Root M Fe Gap Writers Fresh Ie Early eq_refl)as(Bt&Pt&_);exact(conj Bt Pt). }
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YgA9 start e pre e ev rec None Cs Root M Fe Gap Writers Fresh Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(YfYB _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&En&Cases).
pose proof(YfYI u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Yqf e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body&SFw)|(v&w' &Body&Sh1&Sh2&TailRun&SFw)].
- assert(SFt:Yj t=Yj z0)by(rewrite Exit;exact SFw).
destruct(Yfxr en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+exact(YhJ e z0 t ev rec SFt Iz).
+assert(SF3:Yj t=Yj last2)by(rewrite SFt;exact SF2).
exact(YhJ e last2 t ev rec SF3(CX u2 last2 ex(reached_trans _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:Yj t=Yj w')by(rewrite Exit;exact SFw).
destruct(Yfxq en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(YhJ e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOC post w' e ev rec QFI.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(Ys7 QFI.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(YhJ e w' t ev rec SFt(conj Bw(proj2 Pw))).
+pose proof(Yfxf u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y4R _ _ _ Hs TailRun)as(v' &Bad);discriminate Bad.
Qed.
End QbS9.
Module Qqa.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qar Qap Qaz Qaj Qdu QbD QgH QU.
Import Qnw SiteTracker QbM Qw5.
Import QwY QU1 QQa QhS QT Qao Qam Qnr QJ Qab QN QG QiS Qjf QQ Qah Qac Qaq QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT QU Qah QQ QbM Qac Qaq QJ QbD QN QG Qao Qjz QcF Qaj.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qab QbM.
Import QiS SiteTracker.
Import Qjf Qjz QQ Qap Qdu QbD Qaj QG QJ QN QT Qaq QU1 Qao Qam Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf QdS.
Import QfG.
Import Qkr Qsa.
Import QbM.
Import QT QN QU Qb9 Qbd QaP Qao QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qam QbD Qaq Qac QaF Qaz Qap Qaj Qcp QbT Qa6 QDC Qub QbW Qwi Qa3 Qbz QPj Qgz QjT Qbq QG QaR Qah Qar Qkt Qa4 Qex Ql9 QbE Q5O.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ.
Import Q1K QfG QZT QcF QG QQ QT QN QJ Qah QU Qab QF5 QxB Qaq.
Import Qaj Q8V Qam FrameIterationWork QbT Qex QaF Qcp Ql9 Qgz QbW QaH Qap Qaz Qao Qar Qbd.
Import QCW.
Import Relations.
Import Qbq QCW Qa4 FrameIterationWork QU Qex Qa3 Qac QaR QaH.
Import panSem.
Import Qbz Qar Qao Qa3 Qab.
Import lemmas.
Import QT QN QU QQ QdL.
Import asm.
Import Qqo Qap Qaz Qam Qa6 Qmk.
Import Qar Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8.
Import FrameIterationWork Qcp.
Import QzF QdS Qos.
Import Qsa Qap Qaz QT QN Qam QU QQ Qao Qa3 Qoa Qa6 Qac Qar Qah QG QJ.
Import ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu Qjy Qfo QaM Qbo QIL Qb9 Qaq QbD QCI.
Import QbE QcI Qbq Ql9.
Import finite_map alist.
Import QN QT QJ QU QPa QG QPO Qoz Qaq Qtb QbL Qao QBG Qaj QQ Qcu QsL Qkt QU5 QE6.
Import Qa4 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG Qar QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QaR QfR.
Import Qa3 Qgz.
Import Qaq ProtectedGlobal.
Import QkC QiP QN QU QQ QT QJ Qap.
Import alist.
Import panProps.
Import Qaj.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB Qah QkC Qaq QBW Qtb QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QaH QT QU Qao QN QQ Qap Qaz QuX Qbd QbZ QiP Qab QbT.
Import FrameIterationWork.
Import QJ Qar Qkr QbE Qem QRI QCW.
Import Qam Qbs QaF Ql9 QU2 Qub Qgz Qbz QAt QbW Qbb Qa6.
Import BBPc Ql9.
Import BBJump.
Import BBSwap.
Import QoU QCW.
Import BBPc.
Import Qgk QnG QV5.
Import BBCopy.
Import Qko Qdu QG QpN.
Import QRU QQ ProtectedGlobal Qas.
Import Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import QT QN QU Qbd Qao QaH QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 Qar SiteTracker Qi7 Qaj QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import Qex Qam Qcu QjJ QcB Qbs Q2I QQ2 Qb9 QcF Qac Qaq QbD.
Import Qub.
Import QQ2.
Import QPP QTK QFg QsL QzF QdS Qko QkC QT QN QU Qb9 Qbd QaP Qao.
Import Qex QaH QaF FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qap Qaz Qam QbD Qaq Qac.
Import Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb Qar SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qah Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf Qbo QbY Qa8 QLx QqP QKW.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows Qas Qg7.
Import Qit QSM QaT QjN QRz QRU Qbs.
Import QbZ QuX.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow QrD QwC Qo7 QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw QbQz.
Import QRo.
Import Qeg.
Import Q7S QbRZ.
Import QadW Qkr Qcp.
Import Qo3 QaMd QCF QAx.
Import Qdu QcF Qaqm Qw5.
Import QPP SiteTracker QFg QeL QsL QzF QdS.
Import Qau QbE QkC Qh8 QTK Qbq Qoz Qac QaX Qgv QG5.
Import Q4M.
Import Qb9 Qzk QbT Qbd.
Import FrameIterationWork Qex.
Import QvO.
Import ProtectedGlobal.
Import QaF Qaj QaH QG Qah QbD Qaq QPr Qar QD7 QaP.
Import QDC Qwi Qa4 Qgz Qub Q8v QbL Qcu QcI Qa3 Qkt Qbz QbW Qab QdL Qmk.
Import QaR Qap Qaz QfR Qqm QJ.
Import Qbb Qam QU Qao Qa6 QN QT QnJ QQ.
Import QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QD7 Qa3.
Import Qbz.
Import QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt QlD QeL QQ Qi7 Qaj Qub Qo3 Qac Ql8 Qwi QbW QaF QgH Qgz Qab Qaz Qsa Ql9.
Import QdS Qar QbE Qjy Qb9 QbD Qbb SiteTracker.
Import QaM.
Import QeL QZO.
Import Qmk Qj4.
Import QaP Qa6 QU.
Import QBG MessageFields.
Import QwY Qjf QiS Qjz Qac Qaq.
Import QD7 Q2f Qkj QRI Qwi.
Import Qbb QAt Qbz QmG QQa.
Import Qqh Qub Qbq QG Qah QbM.
Import Qjy QbD Qcp Qos QbW Ql9 Qfs Qgz Qa4 Q9c Q0J Qar Qgk Ql8 QV5.
Import SiteTracker.
Import QbT Qkr Qab.
Import Qkt.
Import FrameIterationWork Qbd QaF.
Import Qa9F Qa3 Qb9 Qao Qam QE6.
Import ProtectedGlobal Qa3D Qaj.
Import QbF2 QdS QbE Qbo QT QaM Qap Qaz QbZ QQ QSV QN QJ.
Import Qsa Qky QbF8 Q49.
Import QbFA.
Import BBCall Qte QbS9 QbF9 QbS8 Qkg QbS2 QbS1 QgH Qfo QnG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition Y8f {F}(s z:state 64 F)op:=exists e value t' u2 last2,Yj e=Yj(YaY s(n2w op)) /\evaluate(Yh(Yax op),e)=(Some(panSem.Return value),t') /\ Yj z=Yj t' /\reached(Yh(Yax op))e Yc4 u2/\ evaluate(Yc4,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yj t'=Yj last2.
  Definition YgAC {F}(e:state 64 F)ev rec:= (forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark YjF(Yh guestFn_op_create))e(rjbL e ev rec)site f args) /\ (forall site f args,YfY6 f=true ->YN site f args ->YcR(before_mark YjF(Yh guestFn_op_create))e(rjbL e ev rec)site f args) /\ (forall en,reached(Yh guestFn_op_create)e YbU en ->Yfxp e ev rec en) /\ (forall u2 last2 exn,reached(Yh guestFn_op_create)e Yc4 u2 ->qbb e ev rec u2 ->evaluate(Yc4,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
Theorem YgAD {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 240)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s -> (forall e,reached QG.entry_call start(Yh guestFn_op_create)e ->Yj e=Yj(YaY s(n2w 240)) ->YgAC e ev rec) ->evaluate(Yz,s)=(None,t) -> (YdO s t ev rec/\Yae t ev) \/(exists z,Y8f s z 240/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(YiG _ start s t(n2w 240)(proj1 M)Root Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 240))(strlit "op")(n2w 240)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 240))=Yi)by exact(proj1 M).
assert(Op:240=240 \/240=245)by(left;reflexivity).
apply(Yg9h s t ev rec(n2w 240)(fun z=>Y8f s z 240)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(YaY s(n2w 240)) ->Yx h=Yx s/\mapped h/\YaC h ev rec/\Yae h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeB s h ev rec MGh Sx)|split;[exact(Yee s h ev MGh Bf)|]]]].
unfold YZ,YaI in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yj z=Yj t' ->qbb h ev rec t' ->YdO s z ev rec/\Yjo z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeB t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yee t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfYD _ start _ z 240 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 240)with guestFn_op_create in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH En)as(Wr&Fr&WG&CX).
destruct(Yfxt start h t' ev rec value Cs AtH Mh Fe Gap Wr Fr WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&_&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[exact Rest|exact SF2]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfYE _ start _ z 240 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 240)with guestFn_op_create in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH En)as(Wr&Fr&WG&CX).
left;exact(Done h t' MGh HEnd(Yfxu start h t' ev rec exn Cs AtH Mh Fe Gap Wr Fr WG Sh Bh Ah CX HRun)).
Qed.
  Definition YgAE {F}(e:state 64 F)ev rec:= (forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark YjF(Yh guestFn_op_create2))e(rjbL e ev rec)site f args) /\ (forall site f args,YfYG f=true ->YN site f args ->YcR(before_mark YjF(Yh guestFn_op_create2))e(rjbL e ev rec)site f args) /\ (forall en,reached(Yh guestFn_op_create2)e YbU en ->Yfxp e ev rec en) /\ (forall u2 last2 exn,reached(Yh guestFn_op_create2)e Yc4 u2 ->qbb e ev rec u2 ->evaluate(Yc4,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
Theorem YgAF {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 245)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s -> (forall e,reached QG.entry_call start(Yh guestFn_op_create2)e ->Yj e=Yj(YaY s(n2w 245)) ->YgAE e ev rec) ->evaluate(Yz,s)=(None,t) -> (YdO s t ev rec/\Yae t ev) \/(exists z,Y8f s z 245/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(YiG _ start s t(n2w 245)(proj1 M)Root Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 245))(strlit "op")(n2w 245)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 245))=Yi)by exact(proj1 M).
assert(Op:245=240 \/245=245)by(right;reflexivity).
apply(Yg9h s t ev rec(n2w 245)(fun z=>Y8f s z 245)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(YaY s(n2w 245)) ->Yx h=Yx s/\mapped h/\YaC h ev rec/\Yae h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeB s h ev rec MGh Sx)|split;[exact(Yee s h ev MGh Bf)|]]]].
unfold YZ,YaI in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yj z=Yj t' ->qbb h ev rec t' ->YdO s z ev rec/\Yjo z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeB t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yee t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfYD _ start _ z 245 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 245)with guestFn_op_create2 in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH En)as(Wr&Fr&WG&CX).
destruct(YgAA start h t' ev rec value Cs AtH Mh Fe Gap Wr Fr WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&_&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[exact Rest|exact SF2]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfYE _ start _ z 245 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 245)with guestFn_op_create2 in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH En)as(Wr&Fr&WG&CX).
left;exact(Done h t' MGh HEnd(YgAB start h t' ev rec exn Cs AtH Mh Fe Gap Wr Fr WG Sh Bh Ah CX HRun)).
Qed.
  Definition YgAG {F}(start:state 64 F):=forall s e ev rec,reached QG.entry_call start Yz s ->YaC s ev rec -> (reached QG.entry_call start(Yh guestFn_op_create)e ->Yj e=Yj(YaY s(n2w 240)) ->YgAC e ev rec) /\ (reached QG.entry_call start(Yh guestFn_op_create2)e ->Yj e=Yj(YaY s(n2w 245)) ->YgAE e ev rec).
  Definition YgAH {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in Yr0(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9j a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,YgA1 a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,YgA5 a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,Y8f a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->YbZ start y.
Theorem residuals7_of_8 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgAG start ->YgAH start lower ->YgA8 start lower.
Proof.
intros D start WW Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(classic(w2n op=240 \/w2n op=245))as[Eop|Nop].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41(fun H=>False_ind _(Nop H))P2 Arena). }
destruct(classic(exists z,Y8f a z(w2n op) /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41(fun _=>Lz)P2 Arena). }
apply(Yg5Y start x y u pc Bx Run Ey P2).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct Eop as[E|E].
- assert(Fa:eval a Yaq=Some(ValWord(n2w 240)))by(rewrite Fetch,<-E;reflexivity).
destruct(YgAD start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Re Fe=>proj1(WW a e ev rec Site Ex)Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;apply NLz;rewrite E;exact Bad].
- assert(Fa:eval a Yaq=Some(ValWord(n2w 245)))by(rewrite Fetch,<-E;reflexivity).
destruct(YgAF start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Re Fe=>proj2(WW a e ev rec Site Ex)Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;apply NLz;rewrite E;exact Bad].
Qed.
  End Qqa.
Module QbSA.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qar Qaj Qdu QbD QgH QU.
Import Qnw SiteTracker QbM QY Qw5.
Import QwY QU1 QQa QhS QT Qao Qnr QJ Qab QN QG QiS Qjf QQ Qaq QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT QU QQ QbM Qaq QJ QbD QY QN QG Qao Qjz QcF Qaj.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qab QbM.
Import QiS SiteTracker.
Import Qjf Qjz QQ Qdu QbD Qaj QG QJ QN QT Qaq QY QU1 Qao Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf QdS.
Import QfG.
Import Qsa.
Import QbM.
Import QT QN QU Qb9 Qbd QaP Qao QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QY.
Import QbD Qaq QaF Qaj Qa6 QDC Qub QbW Qwi Qa3 Qbz QPj Qgz QjT Qbq QG QaR Qar Qkt Qa4 Qex Ql9 QbE Q5O.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ.
Import Q1K QfG QZT QcF QG QQ QT QN QJ QU QY Qab QF5 QxB Qaq.
Import Qaj Q8V FrameIterationWork Qex QaF Ql9 Qgz QbW QaH Qao Qar Qbd.
Import Relations.
Import Qbq Qa4 FrameIterationWork QU Qex Qa3 QY QaR QaH.
Import panSem.
Import Qbz Qar Qao Qa3 Qab.
Import lemmas.
Import QT QN QU QQ QdL.
Import asm.
Import Qqo Qa6 Qmk.
Import Qar Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8.
Import FrameIterationWork.
Import QzF QdS.
Import Qsa QT QN QU QQ Qao Qa3 Qoa Qa6 QY Qar QG QJ.
Import ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu Qjy Qfo Qly QaM Qbo QIL Qb9 Qaq QbD QCI.
Import QbE Qbq Ql9.
Import finite_map alist.
Import QN QT QJ QU QPa QG QPO Qoz Qaq Qtb QbL Qao QBG Qaj QQ Qcu QsL Qkt QU5 QE6.
Import QY Qa4 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG Qar QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QaR QfR.
Import Qa3 Qgz.
Import Qaq ProtectedGlobal.
Import QY QkC QiP QN QU QQ QT QJ.
Import alist.
Import panProps.
Import Qaj.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB QkC Qaq QBW Qtb QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QaH QT QU Qao QN QQ QuX Qbd QbZ QiP Qab.
Import FrameIterationWork.
Import QJ QY Qar QbE Qem QRI.
Import Qbs QaF Ql9 QU2 Qub Qgz Qbz QAt QbW Qbb Qa6.
Import BBPc Ql9.
Import BBJump.
Import BBSwap.
Import BBPc.
Import Qgk QV5.
Import BBCopy.
Import Qko Qdu QG QpN.
Import QRU QQ ProtectedGlobal Qas.
Import Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import QT QN QU Qbd Qao QaH QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 Qar SiteTracker Qi7 Qaj QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QY Qex Qcu QjJ QcB Qbs Q2I QQ2 Qb9 QcF Qaq QbD.
Import Qub.
Import QQ2.
Import QPP QTK QFg QsL QzF QdS Qko QkC QT QN QU Qb9 Qbd QaP Qao.
Import Qex QaH QaF FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QY.
Import QbD Qaq.
Import Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb Qar SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf Qbo QbY Qa8 QLx QqP QKW.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows Qas Qg7.
Import Qit QSM QaT QjN QRz QRU Qbs.
Import QbZ QuX.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow QrD QwC Qo7 QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw QbQz.
Import QRo.
Import Qeg.
Import Q7S QbRZ.
Import QadW.
Import Qo3 QaMd QCF QAx.
Import Qdu QcF Qaqm Qw5.
Import QPP SiteTracker QFg QeL QsL QzF QdS.
Import Qau QbE QkC Qh8 QTK QY Qbq Qoz QaX Qgv QG5.
Import Q4M.
Import Qb9 Qzk Qbd.
Import FrameIterationWork Qex.
Import QvO.
Import ProtectedGlobal.
Import QaF Qaj QaH QG QbD Qaq QPr Qar QD7 QaP.
Import QDC Qwi Qa4 Qgz Qub Q8v QbL Qcu Qa3 Qkt Qbz QbW Qab QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qbb QU Qao Qa6 QN QT QnJ QQ.
Import QQ Qab Q2f QPr.
Import SourceAllocation.
Import QD7 Qa3.
Import Qbz.
Import QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt QlD QeL QQ Qi7 Qaj Qub Qo3 QY Ql8 Qwi QbW QaF QgH Qgz Qab Qsa Ql9.
Import QdS Qar QbE Qjy Qly Qb9 QbD Qbb SiteTracker.
Import QaM.
Import QeL QZO.
Import Qmk Qj4.
Import QaP Qa6 QU.
Import QBG MessageFields.
Import QwY Qjf QiS Qjz Qaq.
Import QD7 Q2f Qkj QRI Qwi.
Import Qbb QAt Qbz QmG QQa.
Import Qqh Qub Qbq QG QbM.
Import Qjy QbD QbW Ql9 Qfs Qgz Qa4 Q9c Q0J Qar Qgk Ql8 QV5.
Import SiteTracker.
Import QyV.
Import Qab.
Import Qkt.
Import FrameIterationWork Qbd QaF.
Import Qa9F Qa3 Qb9 Qao QE6.
Import ProtectedGlobal Qa3D Qaj.
Import QbF2 QdS QbE Qbo QT QaM QbZ QQ QSV QN Qly QJ.
Import Qsa.
Import BBCall QbS8 QbS2 QbO1 Qkg QbF6 QbS1 QgH QbF3 Qfo QY.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem YgAI {F}(start s t:state 64 F)ev rec op: (op=244 \/op=250) ->panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s -> (forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yj e=Yj(YaY s(n2w op)) ->forall site f args,YdB Yia f=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(Ydw(Yh f0))e(rjbL e ev rec)site f args) ->evaluate(Yz,s)=(None,t) -> (YdO s t ev rec/\Yae t ev) \/(exists z,Yg9j s z op/\t=set_locals(locals s)z).
Proof.
intros Op Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(YiG Yz s s t(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w op))=Yi)by exact(proj1 M).
apply(Yg9h s t ev rec(n2w op)(fun z=>Yg9j s z op)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
destruct(Yg9i op Op)as(f0&Kind&Fb).
assert(Tr:forall h,Yj h=Yj(YaY s(n2w op)) ->Yx h=Yx s/\mapped h/\YaC h ev rec/\Yae h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeB s h ev rec MGh Sx)|split;[exact(Yee s h ev MGh Bf)|]]]].
unfold YZ,YaI in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YerF _ s _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YfxH start h t' f0 ev rec value Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)Sh Bh Ah HRun)as(en&mid&flag&Inner&CallG&Qg&Ien&One&Rej).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;exists rv;split;[reflexivity|].
rewrite F1 in CallG.
exists h,f0,en,mid,value,t';split;[exact Kind|split;[exact Fb|split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact Inner|split;[exact CallG|exact(One F1)]]]]]]].
+left.
destruct(Rej F1)as((St&Ot) &Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeB t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yee t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXW _ s _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YfxM start h t' f0 ev rec exn Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeB t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Ytt t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
Theorem YgAJ {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 242)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s -> (forall e,reached Yz s(Yh guestFn_op_callcode)e ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yj e=Yj(YaY s(n2w 242)) ->forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark Yb5(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args) ->evaluate(Yz,s)=(None,t) -> (YdO s t ev rec/\Yae t ev) \/(exists z,YgA1 s z/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(YiG Yz s s t(n2w 242)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 242))(strlit "op")(n2w 242)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 242))=Yi)by exact(proj1 M).
assert(Op:242=241 \/242=242 \/242=244 \/242=250)by(right;left;reflexivity).
apply(Yg9h s t ev rec(n2w 242)(fun z=>YgA1 s z)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(YaY s(n2w 242)) ->Yx h=Yx s/\mapped h/\YaC h ev rec/\Yae h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeB s h ev rec MGh Sx)|split;[exact(Yee s h ev MGh Bf)|]]]].
unfold YZ,YaI in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfXv _ s _ z 242 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 242)with guestFn_op_callcode in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YfxR start h t' ev rec value Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm)].
+left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeB t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yee t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists h,en,mid,value,t';split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact Inner|split;[exact CallG|exact SFm]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXw _ s _ z 242 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 242)with guestFn_op_callcode in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YfxS start h t' ev rec exn Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeB t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Ytt t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
Theorem YgAK {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 241)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s -> (forall e,reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yj e=Yj(YaY s(n2w 241)) ->forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark Yb5(Yh guestFn_op_call))e(rjbL e ev rec)site f args) ->evaluate(Yz,s)=(None,t) -> (YdO s t ev rec/\Yae t ev) \/(exists z,YgA5 s z/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(YiG Yz s s t(n2w 241)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 241))(strlit "op")(n2w 241)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 241))=Yi)by exact(proj1 M).
assert(Op:241=241 \/241=242 \/241=244 \/241=250)by(left;reflexivity).
apply(Yg9h s t ev rec(n2w 241)(fun z=>YgA5 s z)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(YaY s(n2w 241)) ->Yx h=Yx s/\mapped h/\YaC h ev rec/\Yae h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeB s h ev rec MGh Sx)|split;[exact(Yee s h ev MGh Bf)|]]]].
unfold YZ,YaI in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfXv _ s _ z 241 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 241)with guestFn_op_call in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfxc start h t' ev rec value Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm)].
+left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeB t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yee t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists h,en,mid,value,t';split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact Inner|split;[exact CallG|exact SFm]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXw _ s _ z 241 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 241)with guestFn_op_call in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfxd start h t' ev rec exn Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeB t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Ytt t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
    End QbSA.
Module QbSB.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qdu.
Import Qnw SiteTracker QbM Qw5.
Import QwY QU1 QQa QhS QT Qao Qnr QJ Qab QN QG QiS Qjf Qaq QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT QbM Qaq QJ QN QG Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qab QbM.
Import QiS SiteTracker.
Import Qjf Qjz Qdu QG QJ QN QT Qaq QU1 Qao Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QfG.
Import QbM.
Import QT QN Qbd QaP Qao QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qaq QaF Qa6 QDC Qub QbW Qwi Qa3 Qbz QPj Qgz QjT Qbq QG QaR Qkt Qa4 Qex Q5O.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ.
Import Q1K QfG QZT QcF QG QT QN QJ Qab QF5 QxB Qaq.
Import Q8V FrameIterationWork Qex QaF Qgz QbW QaH Qao Qbd.
Import Relations.
Import Qbq Qa4 FrameIterationWork Qex Qa3 QaR QaH.
Import panSem.
Import Qbz Qao Qa3 Qab.
Import lemmas.
Import QT QN QdL.
Import asm.
Import Qqo Qa6 Qmk.
Import Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8.
Import FrameIterationWork.
Import QzF.
Import QT QN Qao Qa3 Qoa Qa6 QG QJ.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM Qbo QIL Qaq QCI.
Import Qbq.
Import finite_map alist.
Import QN QT QJ QPa QG QPO Qoz Qaq Qtb QbL Qao QBG Qcu QsL Qkt QU5 QE6.
Import Qa4 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QaR QfR.
Import Qa3 Qgz.
Import Qaq ProtectedGlobal.
Import QkC QiP QN QT QJ.
Import alist.
Import panProps.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB QkC Qaq QBW Qtb QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QaH QT Qao QN QuX Qbd QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qem QRI.
Import Qbs QaF QU2 Qub Qgz Qbz QAt QbW Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import BBPc.
Import Qgk QV5.
Import BBCopy.
Import Qko Qdu QG QpN.
Import QRU ProtectedGlobal Qas.
Import Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import QT QN Qbd Qao QaH QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF Qaq.
Import Qub.
Import QQ2.
Import QPP QTK QFg QsL QzF Qko QkC QT QN Qbd QaP Qao.
Import Qex QaH QaF FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qaq.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf Qbo QbY Qa8 QLx QqP QKW.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows Qas Qg7.
Import Qit QSM QaT QjN QRz QRU Qbs.
Import QbZ QuX.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow QrD QwC Qo7 QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw QbQz.
Import QRo.
Import Qeg.
Import Q7S QbRZ.
Import QadW.
Import Qo3 QaMd QCF QAx.
Import Qdu QcF Qaqm Qw5.
Import QPP SiteTracker QFg QeL QsL QzF.
Import Qau QkC Qh8 QTK Qbq Qoz QaX Qgv QG5.
Import Q4M.
Import Qzk Qbd.
Import FrameIterationWork Qex.
Import QvO.
Import ProtectedGlobal.
Import QaF QaH QG Qaq QPr QD7 QaP.
Import QDC Qwi Qa4 Qgz Qub Q8v QbL Qcu Qa3 Qkt Qbz QbW Qab QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qbb Qao Qa6 QN QT QnJ.
Import Qab Q2f QPr.
Import SourceAllocation.
Import QD7 Qa3.
Import Qbz.
Import QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt QlD QeL Qi7 Qub Qo3 Ql8 Qwi QbW QaF Qgz Qab.
Import Qbb SiteTracker.
Import QaM.
Import QeL QZO.
Import Qmk Qj4.
Import QaP Qa6.
Import QBG MessageFields.
Import QwY Qjf QiS Qjz.
Import QD7 Q2f Qkj QRI Qwi.
Import QAt Qbz QmG QQa.
Import Qub Qbq QbM.
Import QbW Qfs Qgz Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import QyV.
Import Qkt.
Import FrameIterationWork Qbd QaF.
Import Qa9F Qa3 Qao QE6 Qa3D.
Import QbF2 QbZ QSV.
Import Qh7 Qhx QbL Qbb Qg7.
Import Qas.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QaX Qaq QaT QG Qhf Qbo QbY Qab Qau Qfw Qa8 Qbs.
Import Ast HostMemory.
Import QIL Qadp.
Import Qg7.
Import QnJ Qau Qa8.
Import QaP Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 QaT Qbo QaYE.
Import QG QaM Qab QbM.
Import QaH Qaq Qc7 QkC QU2 Qbs QlD QeL Ql8 Qo3.
Import QAt.
Import QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QN QT Qao Qa6 Qgz Qub QbW Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QgV QmJ.
Import Q0J QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3.
Import QbDS QV5.
Import QnJ Qmk.
Import Qit.
Import QD7 QsL.
Import Qbs Qh5 Qbb Qgn.
Import QbL QaP QXJ QadP Qdu Qwi Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz.
Import QhS Qfv QiS Qjf Qaqq Qjz QAt QbW QjT Qc7 QaX Qhf QbY Qfw Qa8 Qa3 Qoa QLu.
Import QIL.
Import Q0h.
Import QaH Qbd QaF FrameIterationWork.
Import QaR Qa4 Qbq QLT QCI.
Import Qab.
Import QG Qa6 Qau QSK Qub.
Import Qg7 ProtectedGlobal.
Import QaT Q6N QJ QaM Qbo Qao Qgv QbM Qaq QkC QiP QzD QaCq Qoz QN QT Qhz.
Import BBCall QsF.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition bb_ww_callWS(start:state 64 HostMemory.HostMemory)lower:=forall s u e ev rec,reached QG.entry_call start Yz s ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yj e=Yj(YaY s(n2w 241)) ->YaC s ev rec ->YH ev ->w2n rec+104<=w2n ev ->forall x p ls rt site args,reached(before_mark Yb5(Yh guestFn_op_call))e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y63 rec(set_locals ls(dec_clock x)).
Definition bb_ww_callGS(start:state 64 HostMemory.HostMemory)lower:=forall s u e ev rec,reached QG.entry_call start Yz s ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yj e=Yj(YaY s(n2w 241)) ->YaC s ev rec ->YH ev ->w2n rec+104<=w2n ev ->forall x p ls rt site args,reached(before_mark Yb5(Yh guestFn_op_call))e site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->ga_rt(set_locals ls(dec_clock x)).
  End QbSB.
Module QIU.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ Qdu Qaj.
Import extra.
Import panSem panProps.
Import QT QJ Qaj Qab QacV QIL.
Import ReachReturning Q0h.
Import lemmas.
Import QT Qao Qab QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Import alignment.
Import Qbb Qao Qa6 QT QnJ.
Import Parameters SourceSemantics.
Import Qab Q2f QPr.
Import SourceAllocation.
Import QD7 Qbz Qa3 QbW.
Import QT QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QaF QDC Qa3.
Import Qbz QaK QU2 Qkj.
Import ProtectedGlobal.
Import Qhz Qar QAt.
Import QlD QeL Qi7 SiteTracker Qaj Qgz Qub Qo3.
Import Ql8 Qwi QbW.
Import SourceSemantics.
Import QaF Qgz Qab.
Import Qar Qbb SiteTracker.
Import QaM.
Import Qoa.
Import QaM QeL QZO.
Import Qmk Qj4 Qb0 Qau Qa8.
Import QDC QPj QjT Qbq QaR.
Import QaP Qa6.
Import MessageFields.
Import QbM QwY Qjf QiS Qjz.
Import QD7 Q2f Qkj QRI Qwi Qub Qbb QbW Qgz QAt Qbz QmG QQa Qar.
Import QT QJ QPa QPO Qoz Qtb QbL QBG Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import FrameIterationWork QaF.
Import Qa9F Qa3 Qao QE6.
Import ProtectedGlobal Qa3D Qaj.
Import QbF2.
Import Base.
Import QaM QbZ QSV.
Import QT QJ QaT Qab Qh7 Qhx QaX Qaj QbL Qbb QaK Qg7 Qau.
Import Qa8 Qas.
Import words alignment.
Import QaK Qau QaT.
Import SourceSemantics Parameters.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import QaX QaT Qaj Qhf Qar QbY Qab Qau Qfw Qa8 QaK Qbs.
Import Ast HostMemory.
Import QLu QIL Qp6 Qadp.
Import Qg7.
Import Qao Qb0.
Import QnJ Qau Qa8.
Import Qaj QaP Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 QaT Qar.
Import Qbs.
Import QaK QT QJ QaM Qab QbM.
Import option.
Import ProtectedGlobal QaH Qaj.
Import QT QJ.
Import alist.
Import panProps.
Import Qaj.
Import Qgb QaM QvB.
Import Qc7 QkC QU2 Qbs QlD QeL Qo3.
Import Qbq QbF2 QbM QaF Qb0 Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker Qab.
Import QAt.
Import QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QT Qao Qar Qa6 Qgz Qub QbW Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QfG QaH Qa4 QaR Qab.
Import QaF FrameIterationWork Qaj.
Import Qbq QaX Qcu Qeg.
Import Q0J QbCU QbCY QbCX Qar Qgk Q9c QbCP.
Import ProtectedGlobal.
Import QT QJ Qao QbCe Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3 QAt Qbz QaK Qbb.
Import list.
Import QbDS QV5 QbW Qbz QAt QdL Qqo.
Import Qmk.
Import Qar Qj4 QfR.
Import QG5.
Import Q4M QT Qa6 Qao.
Import ProtectedGlobal Qab.
Import QPr QD7.
Import ffi.
Import Qzk Qex QvO.
Import QPr QnJ.
Import Qit.
Import QD7 QsL.
Import Qbs Qh5 Qbb Qgn.
Import QaP QXJ QadP Qwi Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz.
Import Qfv Qhz QiS Qjf Qaqq.
Import QhS Qdu Qjz QAt QbW QjT Qc7 Qaj QaX Qhf QbY Qfw Qa8 Qa3 Qoa QLu.
Import Qp6 QIL.
Import Q0h.
Import QaH QaF FrameIterationWork.
Import QaR Qa4 QLT QCI Qhv Qb0.
Import QT Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qab.
Import Qa6 Qar Qbq Qau QSK Qub.
Import QaK Qg7 ProtectedGlobal.
Import QaT Q6N QJ QaM Qao Qgv QbM.
Import finite_map alist.
Import QiP.
Import QzD QaCq Qoz Qar Qhz Qa6 Qdu QaM QLT.
Import ProtectedGlobal Qgn.
Import Qzk.
Import ReachKey.
Import QhS QT QkC QaP QDL QaMl QJ QzF Qab Qaj.
Import QbS5 QCI QaK Qao Qb0 QbS6 Qhv Qp6.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma Ypw {F}(a:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:YH ev ->YaC a ev rec ->YZ a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Ygh a ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fe Sx Ba RM Links W1 W2.
split;[exact Ba|split;[|split;[exact(proj1 Sx)|split;[exact Links|exact(Yf6K a ev bs pl rows n bo arr tx log builder msg fence first RM Fe Links W1 W2)]]]].
destruct Ba as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le' &_)).
destruct(proj1(proj2 Sx))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
Qed.
  Lemma YgAL {F}(a h:state 64 F)op ev rec bs pl rows n bo arr tx log builder msg fence first:Yj h=Yj(YaY a(n2w op)) ->YH ev ->YaC a ev rec ->YZ a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Ygh h ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros En Fe Sx Ba RM Links W1 W2.
apply(Yo0 a h ev rec ev bs pl rows n bo arr tx log builder msg fence first); [exact(f_equal(@Yx F)En)|exact(f_equal(@memaddrs 64 _)En)|exact(f_equal(@be 64 _)En)|].
exact(Ypw a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba RM Links W1 W2).
Qed.
  End QIU.
Module Qrt.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qdu.
Import Qnw QaG SiteTracker QbM Qw5.
Import QwY QU1 QQa QhS QT Qao Qnr QJ Qab QN QiS Qjf QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT QbM QJ QN Qao QaG Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qab QbM.
Import QiS SiteTracker.
Import Qjf Qjz QaG Qdu QJ QN QT QU1 Qao Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QfG.
Import QaK.
Import QbM.
Import QT QN Qbd QaP Qao QaG QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import QbT Qa6 QDC Qub QbW Qwi Qa3 Qbz QPj Qgz QjT Qbq QaR Qkt Qa4 Qex Q5O.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ.
Import Q1K QfG QZT QcF QT QN QJ Qab QF5 QxB.
Import QaG Q8V FrameIterationWork QbT Qex Qgz QbW QaH Qao Qbd.
Import Relations.
Import Qbq Qa4 FrameIterationWork QaG Qex Qa3 QaR QaH.
Import panSem.
Import Qbz Qao Qa3 Qab.
Import lemmas.
Import QT QN QdL.
Import asm.
Import Qqo Qa6 Qmk.
Import Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8 QaG.
Import FrameIterationWork.
Import QzF.
Import QT QN Qao Qa3 Qoa Qa6 Qcl QJ.
Import Qjm Qb0 ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import Qbq.
Import finite_map alist.
Import QN QT QJ QPa QPO Qoz Qtb QbL Qao QBG Qcu QsL Qkt QU5 QE6.
Import Qa4 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QaR QfR.
Import Qa3 Qgz.
Import ProtectedGlobal.
Import QkC QiP QN QT QJ.
Import alist.
Import panProps.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB QkC QBW Qtb QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QaH QT Qao QN QuX Qbd QbZ QiP Qab QbT.
Import FrameIterationWork.
Import QJ Qem Qcl QRI.
Import Qbs QU2 Qub Qgz Qbz QAt QbW Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import BBPc.
Import Qgk Qcl QV5.
Import BBCopy.
Import Qko Qdu QpN.
Import QRU ProtectedGlobal Qas.
Import Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import QT QN Qbd Qao QaG QaH FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF.
Import Qub.
Import QQ2.
Import QPP QTK QFg QsL QzF Qko QkC QT QN Qbd QaP Qao.
Import QaG Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhS QaK QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa Qcl.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import Qkm.
Import Qv8 QDD Qb0 QL7 QCO.
Import Qw6 Qmx FirstDirectRows Qas Qg7.
Import QaK.
Import Qit QSM QaT QjN QRz QRU Qbs.
Import QbZ QuX.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow QrD QwC Qo7 QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw QbQz.
Import QRo.
Import Qeg.
Import Q7S QbRZ.
Import QadW.
Import Qo3 QaMd QCF QAx.
Import Qdu QcF Qaqm Qw5.
Import QPP SiteTracker QFg QeL QsL QzF.
Import Qjm Qau QkC Qh8 QTK Qbq Qoz QaX QaG Qgv QG5.
Import Q4M.
Import Qzk QbT Qbd.
Import FrameIterationWork Qex.
Import QvO.
Import ProtectedGlobal.
Import QaH QPr QD7 QaP.
Import QDC Qwi Qa4 Qgz Qub Q8v QbL Qcu Qcl Qa3 Qkt Qbz QbW Qab QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qbb Qao Qa6 QN QT QnJ.
Import Qab Q2f QPr.
Import SourceAllocation.
Import QD7 Qa3.
Import Qbz QaG.
Import QaK QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt QlD QeL Qi7 Qub Qo3 Ql8 Qwi QbW Qgz Qab Qcl.
Import Qbb SiteTracker.
Import QaM.
Import QeL QZO.
Import Qmk Qj4.
Import QaP Qa6 Qcl.
Import QBG MessageFields.
Import QwY Qjf QiS Qjz QaG.
Import QD7 Q2f Qkj QRI Qwi.
Import QAt Qbz QmG QQa.
Import Qub Qbq QbM.
Import Qb0 QbW Qfs Qgz Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import QbT.
Import Qkt.
Import FrameIterationWork Qbd.
Import Qa9F Qa3 Qao QE6 Qa3D.
Import QbF2 QbZ QSV.
Import Qh7 Qhx QbL Qbb Qg7.
Import Qas.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QaX QaT Qhf QbY Qab Qau Qfw Qa8 QaK Qbs.
Import Ast HostMemory.
Import QIL Qadp.
Import Qg7.
Import Qjm Qb0.
Import QnJ Qau Qa8.
Import QaP Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 QaT.
Import QaK QaM Qab QbM.
Import QaH Qc7 QkC QU2 Qbs QlD QeL Ql8 Qo3.
Import QAt.
Import QPj.
Import ProtectedGlobal.
Import FrameIterationWork QbT Qex.
Import Qdu Qkj Qfs Qwi QN QT Qao Qa6 QaG Qgz Qub QbW Qbb Qa3 Qard QJ Qcl.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QgV QmJ.
Import Q0J QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3.
Import QbDS QV5.
Import QnJ Qmk.
Import Qit.
Import QD7 QsL.
Import Qbs Qh5 Qbb.
Import QbL QXJ QadP Qwi Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz.
Import Qfv QiS Qjf Qaqq Qjz QAt QbW QjT Qc7 QaX Qhf QbY Qfw Qa8 Qa3 Qoa Qcl QLu.
Import QaH QbT FrameIterationWork.
Import Qau QSK Qub Qg7 QaT Q6N.
Import Qgv QbM QiP.
Import QzD QaCq Qoz Qhz.
Import QacV QIL.
Import ReachReturning Q0h.
Import Qa6 Qdu QaM QLT.
Import ProtectedGlobal Qgn.
Import Qbd Qzk.
Import ReachKey.
Import QhS QT QkC QaP QDL QaMl QJ QzF Qab.
Import QN QbS5 QCI QaK Qao Qb0 QbS6 Qbq Qa4 QaG QaR.
Import BBCall Qhv QgR Qjm.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yyz {F}(s:state 64 F)hp child a b msg:Yfs s hp child a b ->Ybh s child msg ->YbV s msg 152/\YbV s msg 160.
Proof.
intros(TA&TB&_&_&Ra&Rb&_)(L1&L2).
split;[exists hp,a;split;[rewrite TA,L1;apply Ybt|exact Ra]|exists hp,b;split;[rewrite TB,L2;apply Ybt|exact Rb]].
Qed.
  Lemma YX5 {F}(x:state 64 F)pc ev rec bs pl rows n bo arr tx log builder msg fence first:let a:=Ybj(YaX(dec_clock x))pc in YmQ bs pl rows n bo arr tx log builder msg fence first(dec_clock x) ->YaC a ev rec ->Yam a bs pl rows n bo arr tx log builder msg fence first/\Ybh a ev msg/\ YbV a msg 152/\YbV a msg 160.
Proof.
intros a AW Sx.
pose proof(Ypd bs pl rows n bo arr tx log builder msg fence first(dec_clock x)a eq_refl AW)as(ev' &rec' &a' &b' &Fr' &Lo&Gap' &Stack' &RM& (hp&Rows) &Links).
pose proof(proj1 Stack')as E;pose proof(proj1(proj1 Sx))as E2;unfold YF in E,E2;rewrite E2 in E;injection E as<-.
destruct(Yyz a hp ev a' b' msg Rows Links)as(W1&W2).
exact(conj RM(conj Links(conj W1 W2))).
Qed.
  End Qrt.
Module QbSC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QfG QaH QJ Qaf Qa4 Qb6 QaR Qab QU.
Import QaF Qao Qac QsQ QbT FrameIterationWork QaB.
Import Parameters.
Import QMv Qbq Qa4 QaR QadH QgR.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section ActiveDriverTimed.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
  Theorem YIZ(head:state 64 F)lower:mapped head ->YmQ bs pl rows n bo arr tx log builder msg fence first head -> (forall s t,reached driver head Ybo s ->Ya s(strlit "done")(n2w 1) ->evaluate(Ybo,s)=(None,t) ->~Ya t(strlit "go")(n2w 0) ->lower<=clock t ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->YmQ bs pl rows n bo arr tx log builder msg fence first t) -> (forall s t(op:word 8),reached driver head Yz s ->eval s Yaq=Some(ValWord(w2w op)) -> ~Yf6F s op ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->YmQ bs pl rows n bo arr tx log builder msg fence first t) ->forall pre,driver_prefix head pre ->Yan Yar pre=true ->lower<=clock pre ->YmQ bs pl rows n bo arr tx log builder msg fence first(dec_clock pre).
Proof.
intros M Seed Finish Other pre Prefix.
enough(H:reached driver head Yb9 pre/\ (Yan Yar pre=true ->lower<=clock pre ->YmQ bs pl rows n bo arr tx log builder msg fence first(dec_clock pre)))by exact(proj2 H).
induction Prefix as[|x y P[Previous IH]Enter Iter].
- split;[apply Yaxo|intros _ _;exact(Ypd bs pl rows n bo arr tx log builder msg fence first head(dec_clock(Yc9 head))eq_refl Seed)].
- destruct(Yfe x Enter)as(w&G&Nz&Cl).
split;[eapply reached_child;[exact Previous|apply(while_next_run _ _ _ w None y G Nz Cl Iter(or_introl eq_refl))]|intros Next Time].
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Iter)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
pose proof(IH Enter Tx)as Live.
pose proof(reached_child _ _ _ _ _ _ Previous(while_body_run _ _ _ w G Nz Cl))as At.
destruct(YbMz driver head(dec_clock x)y(YJ _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
+eapply(Ypd bs pl rows n bo arr tx log builder msg fence first fin);[reflexivity|];apply(Finish mid fin Site Done End);[|exact Time|exact(Ypd bs pl rows n bo arr tx log builder msg fence first _ _ Frame Live)].
intro Stop;destruct(Yfe _ Next)as(v&Guard&Pos&_).
pose proof(Ycy(dec_clock x)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yar eval]in Guard;rewrite Go in Guard;injection Guard as<-;apply Pos;reflexivity.
+set(u:=Ybj(YaX(dec_clock x))pc)in*.
pose proof(Ypd bs pl rows n bo arr tx log builder msg fence first(dec_clock x)u eq_refl Live)as Lu.
eapply(Ypd bs pl rows n bo arr tx log builder msg fence first out);[reflexivity|];destruct(YUb u out Body)as(op&Fetch).
destruct(classic(Yf6F u op))as[Check|Residual];[|exact(Other u out op Site Fetch Residual Body Time Lu)].
destruct Lu as(ev&rec&a&b&Fr&Lo&Gap&L).
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
destruct Check as[Test|Test].
*exact(YdCT u out ev rec op bs pl rows n bo arr tx log builder msg fence first a b Test Fetch(path_mapped _ _ _ _ M Site)Fr Lo Gap L Body).
*exact(YdBs u out ev rec(w2w op)3 bs pl rows n bo arr tx log builder msg fence first a b Test Fetch(path_mapped _ _ _ _ M Site)Fr Lo Gap L Body).
Qed.
End ActiveDriverTimed.
End QbSC.
Module QgK.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qdu QU.
Import Qnw SiteTracker QbM Qw5.
Import QwY QU1 QQa QhS QT Qao Qnr QJ Qab QN QG QiS Qjf QQ QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT QU QQ QbM QJ QN QG Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qab QbM.
Import QiS SiteTracker.
Import Qjf Qjz QQ Qdu QG QJ QN QT QU1 Qao Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QfG.
Import QbM.
Import QT QN QU Qbd QaP Qao QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QaF Qa6 QDC Qub Qwi Qa3 Qbz QPj Qgz QjT Qbq QG QaR Qkt Qa4 Qex Q5O.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ.
Import Q1K QfG QZT QcF QG QQ QT QN QJ QU Qab QF5 QxB.
Import Q8V FrameIterationWork Qex QaF Qgz QaH Qao Qbd.
Import Relations.
Import Qbq Qa4 FrameIterationWork QU Qex Qa3 QaR QaH.
Import panSem.
Import Qbz Qao Qa3 Qab.
Import lemmas.
Import QT QN QU QQ QdL.
Import asm.
Import Qqo Qa6 Qmk.
Import Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8.
Import FrameIterationWork.
Import QzF.
Import QT QN QU QQ Qao Qa3 Qoa Qa6 QG QJ.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import Qbq.
Import finite_map alist.
Import QN QT QJ QU QPa QG QPO Qoz Qtb QbL Qao QBG QQ Qcu QsL Qkt QU5 QE6.
Import Qa4 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QaR QfR.
Import Qa3 Qgz.
Import ProtectedGlobal.
Import QkC QiP QN QU QQ QT QJ.
Import alist.
Import panProps.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB QkC QBW Qtb QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QaH QT QU Qao QN QQ QuX Qbd QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qem QRI.
Import Qbs QaF QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import BBPc.
Import Qgk QV5.
Import BBCopy.
Import Qko Qdu QG QpN.
Import QRU QQ ProtectedGlobal Qas.
Import Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import QT QN QU Qbd Qao QaH QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF.
Import Qub.
Import QQ2.
Import QPP QTK QFg QsL QzF Qko QkC QT QN QU Qbd QaP Qao.
Import Qex QaH QaF FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows Qas Qg7.
Import Qit QSM QaT QjN QRz QRU Qbs.
Import QbZ QuX.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow QrD QwC Qo7 QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw QbQz.
Import QRo.
Import Qeg.
Import Q7S QbRZ.
Import QadW.
Import Qo3 QaMd QCF QAx.
Import Qdu QcF Qaqm Qw5.
Import QPP SiteTracker QFg QeL QsL QzF.
Import Qau QkC Qh8 QTK Qbq Qoz QaX Qgv QG5.
Import Q4M.
Import Qzk Qbd.
Import FrameIterationWork Qex.
Import QvO.
Import ProtectedGlobal.
Import QaF QaH QG QPr QD7 QaP.
Import QDC Qwi Qa4 Qgz Qub Q8v QbL Qcu Qa3 Qkt Qbz Qab QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qbb QU Qao Qa6 QN QT QnJ QQ.
Import QQ Qab Q2f QPr.
Import SourceAllocation.
Import QD7 Qa3.
Import Qbz.
Import QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt QlD QeL QQ Qi7 Qub Qo3 Ql8 Qwi QaF Qgz Qab.
Import Qbb SiteTracker.
Import QaM.
Import QeL QZO.
Import Qmk Qj4.
Import QaP Qa6.
Import QBG MessageFields.
Import QwY Qjf QiS Qjz.
Import QD7 Q2f Qkj QRI Qwi.
Import QAt Qbz QmG QQa.
Import Qub Qbq QbM.
Import Qfs Qgz Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import Qkt.
Import FrameIterationWork Qbd QaF.
Import Qa9F Qa3 Qao QE6 Qa3D.
Import QbF2 QbZ QSV.
Import Qh7 Qhx QbL Qbb Qg7.
Import Qas.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QQ QaX QaT QG QU Qhf QbY Qab Qau Qfw Qa8 Qbs.
Import Ast HostMemory.
Import QIL Qadp.
Import Qg7.
Import QnJ Qau Qa8.
Import QaP Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 QaT.
Import QG QaM Qab QbM.
Import QaH Qc7 QkC QU2 Qbs QlD QeL Ql8 Qo3.
Import QAt.
Import QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QN QT QU Qao QQ Qa6 Qgz Qub Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QgV QmJ.
Import Q0J QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3.
Import QbDS QV5.
Import QnJ Qmk.
Import Qit.
Import QD7 QsL.
Import Qbs Qh5 Qbb.
Import QbL QXJ QadP Qwi Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz.
Import Qfv QiS Qjf Qaqq Qjz QAt QjT Qc7 QaX Qhf QbY Qfw Qa8 Qa3 Qoa QLu.
Import QaH QaF FrameIterationWork.
Import Qau QSK Qub Qg7 QaT Q6N.
Import Qgv QbM QiP.
Import QzD QaCq Qoz Qhz.
Import QacV QIL.
Import ReachReturning Q0h.
Import Qa6 Qdu QaM QLT.
Import ProtectedGlobal Qgn.
Import Qbd Qzk.
Import ReachKey.
Import QG QhS QT QU QkC QaP QDL QaMl QJ QzF Qab.
Import QN QQ QbS5 QCI Qao QbS6 Qbq Qa4 QaR.
Import BBCall QgR.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition Yna(start:state 64 HostMemory.HostMemory)lower:=forall head,reached QG.entry_call start driver head ->lower<=clock head ->exists bs pl rows n bo arr tx log builder msg fence first,mapped head/\YmQ bs pl rows n bo arr tx log builder msg fence first head/\ (forall s t,reached driver head Ybo s ->Ya s(strlit "done")(n2w 1) ->evaluate(Ybo,s)=(None,t) ->~Ya t(strlit "go")(n2w 0) ->lower<=clock t ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->YmQ bs pl rows n bo arr tx log builder msg fence first t) /\ (forall s t(op:word 8),reached driver head Yz s ->eval s Yaq=Some(ValWord(w2w op)) -> ~Yf6F s op ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->YmQ bs pl rows n bo arr tx log builder msg fence first t) /\True.
  End QgK.
Module QbSD.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QdI QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qdu QaJ.
Import Qnw SiteTracker QbM Qw5.
Import QwY QU1 QQa QhS QT Qao Qnr QJ Qab Qcd QN QG QiS Qjf QQ Qah Qaq QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbM Qaq QJ QN QG Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qcd Qab QbM.
Import QiS SiteTracker.
Import Qjf Qjz QQ Qdu QG QJ QN QT Qaq QU1 Qao Q9d Qm3 QbQg QQa.
Import list.
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QfG Qcd.
Import QbM.
Import QT QN Qbd QaP Qao QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qaq QaF Qa6 QDC Qub Qwi Qa3 Qbz QPj Qgz QjT Qbq QG QaR Qah Qkt Qa4 Qex QaJ QAU Q5O.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ Qpg.
Import Q1K QfG QZT QcF QG QQ QT QN QJ Qah Qab QF5 QxB Qaq.
Import Q8V FrameIterationWork Qex QaF Qgz QaH Qao Qbd.
Import Relations.
Import Qbq QaJ Qa4 FrameIterationWork Qex Qa3 QaR QaH.
Import panSem.
Import Qbz Qao Qa3 Qab.
Import lemmas.
Import QT QN QQ QdL.
Import asm.
Import Qqo Qa6 Qmk.
Import Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8.
Import FrameIterationWork.
Import QzF Qos.
Import QT QN QQ Qao Qa3 Qoa Qa6 Qah QG QJ.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL Qaq QCI.
Import Qbq.
Import finite_map alist.
Import QN QT QJ QPa QG QPO Qoz Qaq Qtb QbL Qao QBG QQ Qcu QsL Qkt QU5 QE6.
Import QdI Qa4 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QaR QfR.
Import Qa3 Qgz.
Import Qaq ProtectedGlobal.
Import QaJ QkC QiP QN QQ QT QJ.
Import alist.
Import panProps.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB Qah QkC Qaq QBW Qtb QzD QaJ Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QaH Qc9 QT Qao QN QQ QuX Qbd QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qem QRI.
Import Qbs QaF QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import BBPc.
Import Qgk QV5.
Import BBCopy.
Import Qko Qdu QG QpN.
Import QRU Qzt QQ ProtectedGlobal Qas.
Import Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import QT QN Qbd Qao QaH QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF Qaq.
Import Qub.
Import QQ2.
Import QPP QTK QFg QsL QzF Qko QkC QT QN Qbd QaP Qao.
Import Qex QaH QaF FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qaq.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qah QaJ QcC Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNb QNT Qkt Qcd QdI Qc9 Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows Qas Qg7.
Import Qit QSM QaT QjN QRz QRU Qbs.
Import QbZ QuX.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow QrD QwC Qo7 QpC CoreSites3 Qr0 Qko Qf2.
Import QIB LinDom LinRel.
Import QEw QbQz.
Import QRo QcC.
Import Qeg.
Import Q7S QbRZ.
Import QadW.
Import Qo3 QaMd QCF QAx.
Import Qdu QcF Qaqm Qw5.
Import QPP SiteTracker QFg QeL QsL QzF.
Import Qau QkC Qh8 QTK Qbq Qoz QaX QaJ Qgv QG5.
Import Q4M.
Import Qzk Qbd.
Import FrameIterationWork Qex.
Import QvO.
Import ProtectedGlobal.
Import QaF QaH Qcd QdI QG Qah Qaq Qc9 QPr QD7 QaP.
Import QDC Qwi Qa4 Qgz Qub Q8v QbL Qcu Qa3 Qkt Qbz Qab QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qbb Qao Qa6 QN QT QnJ QQ.
Import QQ Qab Q2f QPr.
Import SourceAllocation.
Import QD7 Qa3.
Import Qbz.
Import QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt QlD QeL QQ Qi7 Qub Qo3 Ql8 Qwi QaF Qgz Qab.
Import Qbb SiteTracker.
Import QaM.
Import QeL QZO.
Import Qmk Qj4.
Import Qcd.
Import QaP Qa6.
Import QBG MessageFields.
Import QwY Qjf QiS Qjz.
Import QD7 Q2f Qkj QRI Qwi.
Import QAt Qbz QmG QQa.
Import Qub Qbq QbM.
Import Qos Qfs Qgz Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import Qkt.
Import FrameIterationWork Qbd QaF.
Import Qa9F Qa3 Qao QE6 Qa3D.
Import QbF2 QbZ QSV.
Import Qh7 Qhx QbL Qbb Qg7.
Import Qas.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QQ QaX Qaq Qah QaT QG Qhf QaJ QbY Qab Qau Qfw Qa8 Qbs.
Import Ast HostMemory.
Import QIL Qadp.
Import Qg7.
Import QnJ Qau Qa8.
Import QaP Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 QaT.
Import QG QaM Qab QbM.
Import QaH QaJ Qaq Qc7 QkC QU2 Qbs QlD QeL Ql8 Qo3.
Import QAt.
Import Qah QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QN QT Qao QQ Qa6 Qgz Qub Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QgV QmJ Qpg.
Import Q0J.
Import QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3.
Import QbDS QV5.
Import QnJ Qmk.
Import Qit.
Import QD7 QsL.
Import Qbs Qh5 Qbb.
Import QbL QXJ QadP Qwi Qgz QbC8.
Import QbD2 Qfs Qkj Qbz.
Import Qfv QiS Qjf Qaqq Qjz QAt QjT Qc7 QaX Qhf QbY Qfw Qa8 Qa3 Qoa QLu.
Import QaF FrameIterationWork.
Import QbA6 Qos Qau QSK Qub Qg7 QaT Q6N.
Import Qgv QbM QiP.
Import QzD QaCq Qoz Qhz.
Import QacV QIL.
Import ReachReturning Q0h.
Import Qa6 Qdu QaM QLT.
Import ProtectedGlobal Qgn.
Import Qbd Qzk.
Import ReachKey.
Import QhS QkC QaP QDL QaMl QzF.
Import QQ QbS5 QCI Qao QbS6 Qbq Qa4 QaR.
Import QbC5 QbC4 Qcu.
Import Q9c QlC Qah QbCH Qab QT.
Import QdI QaJ QcC QaH Qaq QJ Qc9 Qcd QN QG.
Import BBCall QgR QbC7 QbCV QbCB QbC3.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem YgAM {F}(start en:state 64 F):panSem.code start=Yi ->reached QG.entry_call start Yb6O en ->exists x y,clock en<clock x/\clock en+1<=clock y/\reached QG.entry_call start Yce x/\evaluate(start_call,x)=(None,y) /\ Yj en=Yj y.
Proof.
intros Code R;destruct driver_origins_checked as((D&P) & (D1&P1) & (D2&P2)).
destruct(Ygi _ _ _ D P QG.entry_call start en Yb6O Code eq_refl eq_refl R eq_refl)as(p&u&At&Edge& [Bad|(f&args&ls&rt&N&Call&Enter& ->)]);[discriminate Bad|].
assert(Tick:clock u<>0)by(destruct Enter as(vs&A&L&T);exact T).
unfold Yb6Q in N;apply bool_decide_spec in N;subst f.
assert(I:Yb6R p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity. }
destruct(Ygi _ _ _ D1 P1 QG.entry_call start u p Code eq_refl eq_refl At I)as(q&v&Prev&Link& [T|(f&a&l&sh&Bad&_) ]);[|discriminate Bad].
apply Yb6Y in T;subst q.
assert(S:u=v).
{ unfold YpM in Link;inversion Link;subst;[reflexivity|discriminate I]. }
subst u.
destruct(Ygi _ _ _ D2 P2 QG.entry_call start v YpM Code eq_refl eq_refl Prev eq_refl)as(q&x&Init&Before& [T|(f&a&l&sh&Bad&_) ]);[|discriminate Bad].
pose proof(YBD _ _ _ _ Before)as Earlier.
apply Yb6Z in T;subst q;unfold Yce in Before;inversion Before;subst.
exists x,v;split;[change(clock v-1<clock x);lia|].
split;[change(clock v-1+1<=clock v);lia|].
split;[exact Init|split;[assumption|reflexivity]].
Qed.
Lemma leaf64 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(op:word 8)bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->w2n op=64 ->eval s Yaq=Some(ValWord(w2w op)) ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->YmQ bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site Byte Fetch(ev&rec&a&b&Fr&Lo&Gap&L)Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
assert(Op:w2w op=(n2w 64:word 64))by(unfold w2w;now rewrite Byte).
rewrite Op in Fetch.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(YfIG start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr t _ ancestor_byte_checked Fetch Lo Gap L Call).
Qed.
Lemma leaf74 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(op:word 8)bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->w2n op=74 ->eval s Yaq=Some(ValWord(w2w op)) ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->YmQ bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site Byte Fetch(ev&rec&a&b&Fr&Lo&Gap&L)Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
assert(Op:w2w op=(n2w 74:word 64))by(unfold w2w;now rewrite Byte).
rewrite Op in Fetch.
destruct(Y76 input ctxt s0 k s D Site)as(block&ws&B&W&Fit).
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in B;injection B as<-.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(YfIN start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr ws W Fit t _ blobbasefee_checked Fetch Lo Gap L Call).
Qed.
Lemma leaf8 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(op:word 8)bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->w2n op=8 ->eval s Yaq=Some(ValWord(w2w op)) ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->YmQ bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site Byte Fetch(ev&rec&a&b&Fr&Lo&Gap&L)Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
assert(Op:w2w op=(n2w 8:word 64))by(unfold w2w;now rewrite Byte).
rewrite Op in Fetch.
destruct(Y76 input ctxt s0 k s D Site)as(block&ws&B&W&Fit).
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in B;injection B as<-.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(YfIZ start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr ws W Fit t _ addmod_byte_checked Fetch Lo Gap L Call).
Qed.
Lemma YgAN i:List.In i YfHS ->i<>231%nat ->i<>232%nat ->~List.In(N.of_nat i)YfHk ->N.of_nat i<>92 ->N.of_nat i<>64 ->N.of_nat i<>74 ->N.of_nat i<>8 ->List.In i YfIa.
Proof.
intros I H1 H2 Ha H92 H64 H74 H8;cbn[YfHS List.In]in I.
repeat destruct I as[<-|I];try contradiction.
all:first[exfalso;first[congruence|apply Ha;vm_compute;tauto|apply H92;reflexivity|apply H64;reflexivity|apply H74;reflexivity|apply H8;reflexivity] |vm_compute;repeat(first[left;reflexivity|right])].
Qed.
    End QbSD.
Module QbSE.
Import QeY QgR Qbi QbG Qat QaC Qac Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import Qah Qbd Qaa QaF QQ Qae.
Local Opaque evaluate Yi dispatcher guestAst.
Import Q94 Q0J Qay Qzy QZ.
Import QbSD QajG Qeh Qaje Qbu.
Theorem YgAO input ctxt s0 k a out bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w 64)) ->Ye0 a bs pl rows n bo arr tx log builder msg fence first ->YmQ bs pl rows n bo arr tx log builder msg fence first a ->evaluate(Yz,a)=(None,out) ->Ye0 out bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site Fetch Ix Warm Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Site)as M.
pose proof Warm as(ev&rec&ca&cb&Fe&Low&Gap&St&Rp&_).
pose proof Rp as(hp0&_&_&_&Hp0&Al&Hi0&BT&TF&FM&MF&FH&Bs&Ts&_).
change(w2n Yy)with scratchStart in Hi0.
pose proof(YfP input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yy)with scratchStart;lia))as(Ok1&Ok2).
destruct(YfLi start a out ev rec(n2w 64)bs Ms Site ancestor_byte_checked Fetch Fe Low Gap St Bs ltac:(lia)Call)as(_&Keys&W).
assert(Next:Yn out hp0)by(unfold Yn;rewrite Keys by(cbn;auto);exact Hp0).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
destruct(QbSD.leaf64 input ctxt s0 k a out(n2w 64)bs pl rows n bo arr tx log builder msg fence first D Site eq_refl Fetch Warm Call)as(_&_&_&_&_&_&_&_&New&_).
destruct Ix as((_&Cache&Idx) &Order).
split;[split;[exact New|split]|].
- set(lo:=(bs+n2w 72)%w).
assert(Bound:w2n lo=w2n bs+72)by(unfold lo;apply Yo;pose proof(w2n_lt hp0);lia).
apply(Ydbg a out hp0 hp0 lo tx(YD bs)Cache Hp0 Next(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)Dom Byte).
intros x L H;apply W;lia.
- apply(Yda3 a out bs pl rows n bo arr tx log builder msg fence first hp0 hp0 Rp Idx Hp0 Next(N.le_refl _)Dom Byte).
+unfold Yl;apply W;rewrite Yo by(pose proof(w2n_lt hp0);lia);lia.
+unfold Yl;apply W;rewrite Yo by(pose proof(w2n_lt hp0);lia);lia.
+intros base off q Which Slot Row Away b len x Seg[L E].
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcI a hp0 _ _ _ _ Rep Base Str b len Seg)as(FloorB&Size&Roof).
assert(P:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold YbC;right;right;right;right;right;auto. }
specialize(Away _ _ b len P Seg);unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;apply W;lia.
- assert(Slots:forall i,i+8<=176 ->Y8(memory out)msg i=Y8(memory a)msg i).
{ intros i Fit;unfold Y8;rewrite W;[reflexivity| |];rewrite Yo by(pose proof(w2n_lt hp0);lia);lia. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Order.
Qed.
End QbSE.
Module QbSF.
Import Qac Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import Qah Qbd QaF QQ Qae.
Local Opaque evaluate Yi dispatcher guestAst.
Import QbEC Qay Qayy Qzy Qzm Qgr Qag Qby Qa7.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydx Yz=true.
Proof. vm_compute;reflexivity. Qed.
Import QeG QUD Qat QeY Qad Qae.
Import Qlb QhV QaC QgR.
Import ListNotations.
Theorem YgAP input ctxt s0 k a out bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w 92)) ->Ye0 a bs pl rows n bo arr tx log builder msg fence first ->YmQ bs pl rows n bo arr tx log builder msg fence first a ->evaluate(Yz,a)=(None,out) ->Ye0 out bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site Fetch Ix(ev&rec&ca&cb&Fe&Low&Gap&St&Rp&_)Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Site)as M.
pose proof Rp as(hp0&_&_&_&Hp0&Al&Hi0&BT&TF&FM&MF&FH&Bs&Ts&_).
change(w2n Yy)with scratchStart in Hi0.
pose proof(YfP input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yy)with scratchStart;lia))as(Ok1&Ok2).
destruct(YLN input ctxt s0 k a D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u R;destruct(Yk2 input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(YD bs)+52<=scratchStart)by lia.
destruct(Y9f input ctxt s0 k a out ev rec kb(YD bs)D Site Fetch Fe Low Gap St Kb Sk KF SF Call)as(_&Keys&Wint).
destruct(YB5 a bs pl rows n bo arr tx log builder msg fence first Ix)as(h&old&fresh&warm&L).
pose proof(proj1 L)as Layout.
pose proof(proj1 Layout)as Ptr;unfold Yn in Ptr;rewrite Hp0 in Ptr;injection Ptr as<-.
assert(Next:Yn out hp0)by(unfold Yn;rewrite Keys by(cbn;auto);exact Hp0).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
refine(proj2(YdeZ a out bs pl rows n bo arr tx log builder msg fence first hp0 hp0 old fresh warm L Next Al(conj(N.le_refl _)Hi0) (Keys(strlit "bs")ltac:(cbn;auto)) (Keys(strlit "ts")ltac:(cbn;auto))Dom Byte _)).
intros x Cell.
pose proof(YJm a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout x Cell)as Below.
pose proof(Yt4 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout x Cell)as Above.
apply Wint;[split;[right;lia|]|lia].
destruct Cell as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YC in C;try lia.
pose proof Layout as(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_).
destruct(proj1 Group r I)as(_&Away).
assert(Key:YS bs pl rows n bo arr tx log builder fence first(YD bs)64)by(left;apply QhV.active_key_region).
specialize(Away _ _ b len Key Seg);unfold YU in Away;lia.
Qed.
End QbSF.
Module QbSG.
Import Qam Qas QbRr Qcp Qbz QaG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaG QaH QJ QY Qa4 FrameIterationWork Qb6 Qap Qaz QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qac QbT FrameIterationWork Qaj.
Import Parameters.
Import SourceSemantics.
Import QbRt QbN Q4y Qhw Qa3 Qcm Qbq Qbd Qaa QaF QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import QnC QbRt Qsf Qbz Qvt QlQ Qa4 Qo9 QdU Qgz QmI QeC QbQw QmN.
Section Stable.
Context(start:state 64 HostMemory.HostMemory)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo).
  Definition YgAQ(code:N)(en:state 64 HostMemory.HostMemory):Prop:=forall u root stack ev rec tail l,reached QG.entry_call start Yz en ->eval en Yaq=Some(ValWord(n2w code)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->Ycx en bs tx msg fence first((ev,rec)::tail) ->Yg95 en bs tx msg fence first ->evaluate(Yz,en)=(None,u) ->Ycx u bs tx msg fence first((ev,rec)::tail) /\ (exists l',xinv ev rec tail l' u) /\Yei en u ev rec/\ Yg95 u bs tx msg fence first/\ forall parent prev,List.In(parent,prev)tail -> (forall b len,YcH u parent b len ->YcH en parent b len) ->packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->packet_live u u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo.
Definition YgAR(code:N):Prop:=forall en,YgAQ code en.
Lemma YgAS head x y j pc(b:word 8):mapped start ->reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Head(dec_clock x) ->source_work YE YR(dec_clock x)=Some j -> ~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->YgAQ(w2n b)(Ybj(YaX(dec_clock x))pc) ->Head y.
Proof.
intros M At Past On Step Live W NC Pc Fetch Handle.
assert(Loop:reached QG.entry_call start Yb9 x)by exact(reached_trans _ _ _ _ _ _ At(Ycl head x Past)).
destruct(Yfe x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Ykn _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct Live as(Rd&Witness&Sep).
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&_).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaH(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &_).
pose proof(CR ev rec tail Cs)as Cc.
destruct(YlZ(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(YgW(dec_clock x)pc pc b byte Pc Pc Fetch B0)as Eq.
set(en:=Ybj(YaX(dec_clock x))pc)in*.
assert(Bn:eval en Yaq=Some(ValWord(n2w(w2n b))))by(change(eval en Yaq=Some(ValWord(n2w(w2n byte))))in B0;rewrite<-Eq in B0;exact B0).
assert(Men:mapped en)by exact Mx.
assert(Xen:xinv ev rec tail l en)by exact(Ygk(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs).
assert(Cen:Ycx en bs tx msg fence first((ev,rec)::tail))by exact(YiH(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Cc).
destruct(Handle u root stack ev rec tail l Site Bn Men Nest Xen Cen(owned_packet_frame(dec_clock x)en _ _ _ _ _ eq_refl Witness)Call)as(Cu& (ly&Xu) &Ob&Owned&Protect).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(MG:Yx y=Yx u)by exact(f_equal(@Yx _)End).
assert(Cy:Ycx y bs tx msg fence first((ev,rec)::tail))by exact(YiH u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail ly y)by exact(Ygk u y root stack ev rec tail ly Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:Yei(dec_clock x)y ev rec)by(intros a Cond;change(memory(Yj y)a=memory(dec_clock x)a);rewrite End;exact(Ob a Cond)).
split;[exact(YfWd start(dec_clock x)y ev rec tail ly bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].
destruct(YXf start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp&_).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End Owned). }
intros e r tail'(E&R&Ch).
pose proof(proj1(proj1 Xy))as(Et&Crt&_).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(Ymx y ev rec _ Sp _ Ch)as Agree;injection Agree as<-.
apply(Yg9A u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
pose proof(Yg9A(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Sep ev rec tail Cs))as Earlier.
intros parent prev I.
destruct(Ymd _ _ _ _ _ Nest parent prev I)as(Above&Fp).
assert(Hi:YpI en u ev).
{ pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros a Xhi;apply Ob;split;[right;exact Xhi|].
intro Ex;subst a;rewrite Yo in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Protect parent prev I(Y4h en u ev parent prev Hi Fp Above(proj1(proj2(proj1(proj2 Xen)))parent prev I)) (Earlier parent prev I)).
Qed.
End Stable.
End QbSG.
Module QbSH.
Import QcI Qcp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa4 FrameIterationWork Qap Qaz QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Qah Qbq Qbd QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qa4 QbE Qar Qci Qai Qaw Qcm QY.
Import Qam Qaf Q5T BBPc QnG QlF Ql9 Qao Qaq Qb6 QJ QaF QbT Qac Qcp QbW.
  Lemma YgAT input ctxt s0 k lower head x y j pc0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j -> ~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc0 ->let a:=Ybj(YaX(dec_clock x))pc0 in(forall u,reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->mapped a ->YZ a ->forall ev rec,YaC a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->YdO a u ev rec/\Yae u ev) ->YbZ start y.
Proof.
intros D start U P At Past On Run Cut Bx W NC P0 a Handle.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C1.
pose proof(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)as C2.
assert(M:mapped start)by(split;[exact C1|exact C2]).
pose proof(QY.reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
destruct(Qb6.Yfe x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(Yg4v _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(pc&u&Pc&Site&Body&Ey)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done&Fm&FinRun& ->).
destruct(YaB YE Ybo mid)as(j' &J').
apply(YCr(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
pose proof(Ymi start x Yb9 lower M(Yac _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(subst y;exact Cut).
assert(Init:Yg4j(w2n fp)(globals(Ybj(YaX(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybj(YaX(dec_clock x))pc)p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->YZ s).
{ intros p s args Sub Here Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg4i start s p lower M(Yac _ _ _ D)U P Al(QY.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg4q _ u(w2n fp)lower None(YJ _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
subst y;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
rewrite P0 in Pc;injection Pc as<-.
exact(Yg5Y start x y u _ Bx Run Ey P2(Handle u Site Body(path_mapped _ _ _ _ M Site)Arena)).
Qed.
End QbSH.
Module QbSI.
Import QaC.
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
Import QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qvx Qae QmN QaK QeG Qb9F QP6 QDO Qbi Qcy QaE Qng Qau Qat QbQw Qv8 Qad.
  Lemma Y6g {F}(s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:YbL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L -> (forall r,List.In r L ->Yav(YcH s parent)r) ->packet_live s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior& (rn&N&Cap&Dir&T&Rt&O&Ext&Cv) &Floor)Apart.
exists prior;split;[exists rn,L;exact(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj Ext Cv)))))))|].
split;[exact Floor|].
intros hp r H Ready Reg.
destruct(Cv _ Reg)as(q&I&E).
destruct Rt as(h&old&fresh&warm&Lay).
pose proof(proj1(YD0 s bs pl rows n bo arr tx log builder msg fence first L q Ext I h old fresh warm Lay))as Rq.
assert(q=r)by exact(Ya9 s h hp q r Rq Ready E);subst q;exact(Apart r I).
Qed.
Import Qbl Qdi QaT QbC Qa0 QZ Qaa.
  Lemma YgAU {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall row,List.In row(block_rows++[YaJ]) ->Yl t bs(record_offset row)=Yl s bs(record_offset row)) -> (forall a,YC tx 72 a ->memory t a=memory s a) -> (forall a,YC msg 176 a ->memory t a=memory s a) -> (forall r b len a,List.In r((old++fresh)++warm) ->YV r b len ->YC b len a ->memory t a=memory s a) ->Yg0 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm.
Proof.
intros(H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Stop Al Span BG TG Dom Byte Fields KeepTx KeepMsg Keep.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- clear Tx Warm Gr Unique Bounds Keep. revert Fields.
induction Block as[|row item more tail Entry Rest IH];intro Fields;constructor.
+destruct Entry as((D&V) &Width&Stride);split;[split;[rewrite Dom;exact D|rewrite(Fields _(or_introl eq_refl));exact V]|exact(conj Width Stride)].
+apply IH;intros row' In;exact(Fields row' (or_intror In)).
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact KeepTx]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact KeepMsg]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yly s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
exact(Keep r b len a I Seg Word).
Qed.
Theorem YgAV {F}(s t:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop:packet_live s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall row,List.In row(block_rows++[YaJ]) ->Yl t bs(record_offset row)=Yl s bs(record_offset row)) -> (forall a,YC tx 72 a \/YC msg 176 a \/YC log YP a ->memory t a=memory s a) -> (forall b len a,w2n bs+80<=w2n b ->w2n b+len<=w2n hp ->YC b len a -> (forall base size,YS bs pl rows n bo arr tx log builder fence first base size ->YU base size b len) ->memory t a=memory s a) -> (forall b len,YcH t parent b len ->YcH s parent b len \/w2n hp<=w2n b) ->packet_live t t parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Live H Pt At Span Before After Dom Byt Keys Fields Keep Segments Alloc.
destruct(YMR s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live)as(L&Rows&Apart).
pose proof Rows as(prior& (rn&_&_&_&_& (hq&old&fresh&warm&Lay) &_&Ext&_) &_).
change(Yg0 s bs pl rows n bo arr tx log builder msg fence first hq old fresh warm)in Lay.
pose proof(Ydf s hp hq H(proj1 Lay))as E;subst hq.
pose proof Lay as(_&_&_&_&TX&FM&MF&FH&_).
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
assert(Row:forall r,List.In r(L++(old++fresh)++warm) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a).
{ intros r I b len a Seg Cell.
pose proof(Yf2X s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext I Seg).
destruct(proj1(proj1 Gr r I))as(B&W&Wide&Rep).
destruct(YcI s hp _ _ _ _ Rep B Wide b len Seg)as(_&_&End).
apply(Segments b len a);[assumption|exact End|exact Cell|].
intros base size Own;exact(proj2(proj1 Gr r I)_ _ _ _ Own Seg). }
assert(Layt:Yg0 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(YgAU s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt At Span(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byt Fields).
- intros a C;apply Keep;now left.
- intros a C;apply Keep;right;now left.
- intros r b len a I;exact(Row r(in_or_app _ _ _(or_intror I))b len a). }
apply(Y6g t parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L).
2:{ intros r I b len c k A Seg;destruct(Alloc b len A)as[Old|New];[exact(Apart r I b len c k Old Seg)|].
destruct(proj1(YD0 s bs pl rows n bo arr tx log builder msg fence first L r Ext I hp old fresh warm Lay))as(B&W&Wide&Rep).
destruct(YcI s hp _ _ _ _ Rep B Wide c k Seg)as(_&_&End);right;lia. }
apply(Yf2O s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L Rows Lay Layt(proj1 Span)After Dom Byt Keys).
- intros a Cell;apply Keep;now left.
- intros a Cell;apply Keep;right;now right.
- intros _;split.
2:{ intros r I;apply(Row r);apply in_app_or in I;apply in_or_app;destruct I as[I|I];[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:Ydd t stop(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(Yly s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;exact(Row r I b len x Seg Cell). }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Ydf t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybi t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybi t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yzk t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yzk t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yzk t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
Theorem packet_interval {F}(s t:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop:packet_live s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) -> (forall b len,YcH t parent b len ->YcH s parent b len \/w2n hp<=w2n b) ->packet_live t t parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Live H Pt At Span Before After Dom Byt Keys Keep Alloc.
pose proof Live as(prior& (rn&L&_&_&_&_& (hq&old&fresh&warm&Ptr&_&_&_&Tx&FM&MF&FH&_) &_) &_).
pose proof(Ydf s hp hq H Ptr)as E;subst hq.
apply(YgAV s t parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop Live H Pt At Span Before After Dom Byt Keys);[| | |exact Alloc].
- intros row I.
assert(R:record_offset row+8<=80)by(apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity]).
unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros a C;apply Keep;unfold YC in C;lia.
- intros b len a Lo Hi C _;apply Keep;unfold YC in C;lia.
Qed.
End QbSI.
Module QbSJ.
Import QT Qad QbRr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import Qah Qbd Qaa QaF QQ Qae.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qb4l Qe0 Q94 Q0J QbEC Qay Qayy Qzy Qzm Qgr Qag Qby Qa9 Qbl Qdi QaT QZ Qao Qkj QdZ QsB QbW QSn Qai Qa7.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydx Yz=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgAW op:op=64 \/op=92 ->YT0(n2w op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Theorem YgAX input ctxt s0 k sys lower bs log:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n(YD bs)+64<=w2n log.
Proof.
intros D start Sys Time U P Bs J.
destruct(YeW9 input ctxt s0 k sys lower D Sys Time U P)as(key&log0&bo&Gap&Hi&Bo&G).
destruct(YIi input ctxt s0 k sys D Sys)as(bs' &Bs' &K).
rewrite Bs in Bs';injection Bs' as<-.
destruct(G _ _(reached_root _ _))as(J0&_&S1);destruct(K _ _(reached_root _ _))as(_&S2).
rewrite J in J0;injection J0 as<-;rewrite S2 in S1;injection S1 as<-;exact Gap.
Qed.
  Theorem lookup_effects input ctxt s0 k(a out:state 64 HostMemory.HostMemory)ev rec op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a -> (op=64 \/op=92) ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YaC a ev rec ->Yg95 a bs tx msg fence first ->evaluate(Yz,a)=(None,out) ->Yal bs tx/\ (forall k,List.In k Yjb ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\ (forall row,List.In row(block_rows++[YaJ]) ->Yl out bs(record_offset row)=Yl a bs(record_offset row)) /\ (forall hp,Yn a hp ->forall addr,w2n bs+80<=w2n addr ->w2n addr+8<=w2n hp -> (w2n addr+8<=w2n(YD bs) \/w2n(YD bs)+64<=w2n addr) ->memory out addr=memory a addr).
Proof.
intros D start Site Cases Fetch M Fe Gap Sx(P&Rp&Pfx&Pk)Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YcS a ev rec Sx)as Low.
pose proof Rp as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&Ts&_).
change(w2n Yy)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
pose proof(YfP input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yy)with scratchStart;lia))as(Ok1&Ok2).
split;[exact(conj Ok1 Ok2)|].
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
destruct Cases as[->| ->].
- pose proof ancestor_byte_checked as Check.
destruct(YfLi start a out ev rec(n2w 64)bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_&Keys&Wint).
split;[exact Keys|split].
2:{ intros hp Hp addr A1 A2 _;unfold Yn in Hp,Hp0;rewrite Hp0 in Hp;injection Hp as<-;apply Wint;lia. }
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
intros row In;unfold Yl.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yjg 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yo;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(Cls:YmS ev rec x).
{ pose proof Fe as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf.
split;[left;lia|intros i I E;apply(f_equal(@w2n 64))in E;rewrite Yo in E by(cbn in I;change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I;intuition lia]. }
assert(Hd:Ye9 ev rec x).
{ pose proof Fe as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
split;[intros i I E;apply(f_equal(@w2n 64))in E;rewrite Yo in E by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I;intuition lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rm:w2n x<w2n bs+56 \/w2n bs+72<=w2n x)by lia.
assert(Bx:YuS a ev x)by(intros b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;left;lia).
exact(YfLf start a out ev rec x bs(n2w 64)Ms Site Check Fetch Fe Gap Cls Hd Bs Lb Rm(conj Sx(conj Bx eq_refl))Call).
- destruct(YLN input ctxt s0 k a D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u R;destruct(Yk2 input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(YD bs)+52<=scratchStart)by lia.
destruct(Y9f input ctxt s0 k a out ev rec kb(YD bs)D Site Fetch Fe Low Gap(proj1 Sx)Kb Sk KF SF Call)as(_&Keys&Wint).
split;[exact Keys|split].
+intros row In;unfold Yl.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yjg 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yo;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(Kx:YU0 kb(YD bs)x)by(split;[right|left];lia).
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x Kx X8).
+intros hp Hp addr A1 A2 A3.
unfold Yn in Hp,Hp0;rewrite Hp0 in Hp;injection Hp as<-.
assert(Kx:YU0 kb(YD bs)addr)by(split;[right|];lia).
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr Kx X8).
Qed.
End QbSJ.
Module QbSK.
Import Base Classical.
Import words.
Import Qb4l Q4y Q9c QL8.
Open Scope N_scope.
Lemma YgAY(b:N):List.In b YfWf ->YfHg(n2w b)=true/\Y2l(n2w b)=true/\YT0(n2w b)=true.
Proof. intros[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;repeat split;reflexivity. Qed.
End QbSK.
Module QbSL.
Import QcI QbRr Qcp QaE Qbz QaG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaG QaH QJ QY Qa4 FrameIterationWork Qb6 Qap Qaz QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qac QbT FrameIterationWork Qaj.
Import Parameters.
Import SourceSemantics.
Import QbRt QbN Q4y Qhw Qa3 Qah Qcm Qbq Qbd Qaa QaF QQ Qae.
Local Opaque evaluate Yi dispatcher guestAst.
Import QfC QbRs QnC Qb4l Qxf Qe0 QbRt QbW Qsf Qbz Qb5 Qfs Qvt QVj QUP QOA QlQ Qa4 Qo9 QdU Qgz QmI QbRv QeC.
Theorem YgAZ {F}(s t:state 64 F)ev rec tail root stack(op:word 8)bs pl rows n bo arr tx log buf address msg fence first lo:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yeqw op ->YT0(w2w op)=true ->Yei s t ev rec ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->YaC s ev rec ->YyV s tail ->evaluate(Yz,s)=(None,t) ->Y20 s tail bs pl rows n bo arr tx log buf address msg fence first lo ->Y20 t tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After Price Check Obs Fetch M N Exec Tl Run Sep p r I.
pose proof(Sep p r I)as Live.
pose proof Live as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Exec)as Low.
destruct(YGV s t ev rec hp op(or_introl Price)Fetch M Fr Low Gap(proj1 Exec)H Max Run)as(_&K&W).
destruct(Ymd _ _ _ _ _ N p r I)as(Above&Fp).
assert(Hi:YpI s t ev).
{ pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros x X;apply Obs;split;[right;exact X|].
intro Ex;subst x;rewrite Yo in X by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(YT4 s t _ M Fetch Check Run)as J.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Yg98 bs pl rows n bo arr tx log buf address msg fence first lo s t p hp hp Live); [|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After|].
- constructor;[exact H|unfold Yn;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact D|exact B|exact W].
- intros b len U;left;exact(Y4h s t ev p r Hi Fp Above(Tl p r I)b len U).
Qed.
Definition YgAa {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->YfWe(dec_clock x)y j ->Head y).
Theorem YgAb input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->YgAa start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yg9M start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start Before After At Next x y j Past On Step Active Time Live Bx W Un.
destruct(classic(YbH(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W(or_introl Clean))|].
destruct Un as[Clean|(pc&b&Pc&Fetch&Bad)];[contradiction|].
destruct(classic(w2n b=53 \/w2n b=86 \/w2n b=87))as[Cases|Other].
2:{ apply(Next x y j Past On Step Active Time Live Bx W);right;exists pc,b;tauto. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Loop:reached QG.entry_call start Yb9 x)by exact(reached_trans _ _ _ _ _ _ At(Ycl head x Past)).
destruct(Yfe x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Ykn _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct Live as(Rd&Witness&Sep).
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&_).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaH(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &_).
pose proof(CR ev rec tail Cs)as Cc.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YlZ(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(YgW(dec_clock x)pc pc b byte Pc Pc Fetch B0)as Eq.
set(en:=Ybj(YaX(dec_clock x))pc)in*.
assert(Men:mapped en)by exact Mx.
assert(Xen:xinv ev rec tail l en)by exact(Ygk(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs).
assert(Cen:Ycx en bs tx msg fence first((ev,rec)::tail))by exact(YiH(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Cc).
assert(Test:w2n byte=53 \/exists c,w2n byte=YGL c).
{ rewrite<-Eq;destruct Cases as[H|[H|H]];[now left|right;exists false;exact H|right;exists true;exact H]. }
assert(Price:Yeqw byte)by(unfold Yeqw;tauto).
assert(Key:YT0(w2w byte)=true).
{ change(YT0(n2w(w2n byte))=true);apply Yeri;lia. }
assert(Post:Ycx u bs tx msg fence first((ev,rec)::tail) /\xinv ev rec tail l u/\Yei en u ev rec).
{ change(eval en Yaq=Some(ValWord(n2w(w2n byte))))in B0.
destruct Test as[D53|(c&Bc)].
- rewrite D53 in B0.
exact(conj(YfLJ input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site B0 Men Nest Xen Call Cen) (conj(YfLM input ctxt s0 k en u root stack ev rec tail l D Site B0 Men Nest Xen Call) (proj2(YfKn input ctxt s0 k en u ev rec D Site B0 Men Fr Gap(proj1 Xen)Call)))).
- rewrite Bc in B0.
exact(conj(YfKv c en u root stack ev rec tail l bs tx msg fence first B0 Men Nest Xen Call Cen) (conj(YfKz c en u root stack ev rec tail l B0 Men Nest Xen Call) (proj2(YfJo c en u ev rec B0 Men Fr Gap(proj1 Xen)Call)))). }
destruct Post as(Cu&Xu&Ob).
assert(MG:Yx y=Yx u)by exact(f_equal(@Yx _)End).
assert(Cy:Ycx y bs tx msg fence first((ev,rec)::tail))by exact(YiH u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail l y)by exact(Ygk u y root stack ev rec tail l Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:Yei(dec_clock x)y ev rec)by(intros a A;change(memory(Yj y)a=memory(dec_clock x)a);rewrite End;exact(Ob a A)).
split;[exact(YfWd start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].
destruct(YXf start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp&_).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End(Yg96 en u bs tx msg fence first ev rec byte Price B0 Men Fr Gap L Call(owned_packet_frame(dec_clock x)en _ _ _ _ _ eq_refl Witness))). }
intros e r tail'(E&R&Ch).
pose proof(proj1(proj1 Xy))as(Et&Crt&_).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(Ymx y ev rec _ Sp _ Ch)as Agree;injection Agree as<-.
apply(Yg9A u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
apply(YgAZ en u ev rec tail root stack byte bs pl rows n bo arr tx log buf address msg fence first lo Before After Price Key Ob B0 Men Nest(proj1 Xen)(proj1(proj2(proj1(proj2 Xen))))Call).
exact(Yg9A(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Sep ev rec tail Cs)).
Qed.
End QbSL.
Module QbSM.
Import QcI Qas QbRr Qcp QaE Qbz QaG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaG QaH QJ QY Qa4 FrameIterationWork Qb6 Qap Qaz QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qac QbT FrameIterationWork Qaj.
Import Parameters.
Import SourceSemantics.
Import QbRt QbN Q4y Qhw Qa3 Qah Qcm Qbq Qbd Qaa QaF QQ Qae.
Local Opaque evaluate Yi dispatcher guestAst.
Import QnC Qb4l Qe0 QbRt Qsf Qbz Qvt QlQ Qa4 Qo9 QdU Qgz QmI QeC QbSI QbSK QbSL QbEB Qzq QaQ Qnl QlC.
Definition YgAc {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->YfWg(dec_clock x)y j ->Head y).
Theorem YgAd input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->YgAc start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->YgAa start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start Before After At Next x y j Past On Step Active Time Live Bx W Un.
destruct Un as[Clean|(pc&b&Pc&Fetch&Bad&N86&N87&N53)];[exact(Next x y j Past On Step Active Time Live Bx W(or_introl Clean))|].
destruct(in_dec N.eq_dec(w2n b)YfWf)as[Ar|NAr]; [|exact(Next x y j Past On Step Active Time Live Bx W(or_intror(ex_intro _ pc(ex_intro _ b(conj Pc(conj Fetch(conj Bad(conj N86(conj N87(conj N53 NAr)))))))))) ].
destruct(classic(YbH(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W(or_introl Clean))|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Loop:reached QG.entry_call start Yb9 x)by exact(reached_trans _ _ _ _ _ _ At(Ycl head x Past)).
destruct(Yfe x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Ykn _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct Live as(Rd&Witness&Sep).
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&_).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaH(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &_).
pose proof(CR ev rec tail Cs)as Cc.
destruct(YlZ(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(YgW(dec_clock x)pc pc b byte Pc Pc Fetch B0)as Eq.
set(en:=Ybj(YaX(dec_clock x))pc)in*.
destruct(YgAY(w2n b)Ar)as(Ck&Pz&Check).
assert(Bn:eval en Yaq=Some(ValWord(n2w(w2n b))))by(change(eval en Yaq=Some(ValWord(n2w(w2n byte))))in B0;rewrite<-Eq in B0;exact B0).
assert(Men:mapped en)by exact Mx.
assert(Xen:xinv ev rec tail l en)by exact(Ygk(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs).
assert(Cen:Ycx en bs tx msg fence first((ev,rec)::tail))by exact(YiH(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Cc).
destruct Witness as(Pw&Rp&Pfx&Pk).
assert(Rpe:Y7 en bs tx msg fence first Pw)by exact(Yje(dec_clock x)en bs tx msg fence first Pw Rp eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)).
pose proof(YfSU input ctxt s0 k en u root stack ev rec tail l(n2w(w2n b))bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Call(ex_intro _ Pw(conj Rpe Pfx))Cen)as Cu.
pose proof(YfSS input ctxt s0 k en u root stack ev rec tail l(n2w(w2n b))bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Cen Call)as Xu.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj2(YU9 input ctxt s0 k en u ev rec(n2w(w2n b))D Site Pz Bn Men Fr Gap(proj1 Xen)Call))as Ob.
pose proof(YcS en ev rec(proj1 Xen))as Low.
destruct(Y76 input ctxt s0 k en D Site)as(bsg&ws&Bs&Ws&Fit).
pose proof Rpe as(hp&_&_&_&H&A&Max&_&_&_&_&_&Bslot&_).
rewrite Bslot in Bs;injection Bs as<-.
destruct(YfSR input ctxt s0 k en u ev rec _ ws D Site Ck Bn Fr Low Gap(proj1(proj1 Xen))Ws Call)as(_&Keys&Wint).
pose proof(YT4 en u _ Men Bn Check Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
assert(Top:Yn u hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
assert(Clear:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory en a).
{ change(w2n hp<=scratchStart)in Max;intros a Lo Hi;apply Wint;lia. }
assert(Owned:Yg95 u bs tx msg fence first).
{ exists Pw;split;[|exact(conj Pfx Pk)].
apply(YfST en u bs tx msg fence first Pw Pw(w2n bs)Rpe Rpe Pfx(N.le_refl _)); [apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|].
intros h Hh;unfold Yn in Hh,H;rewrite H in Hh;injection Hh as<-;exact Clear. }
assert(MG:Yx y=Yx u)by exact(f_equal(@Yx _)End).
assert(Cy:Ycx y bs tx msg fence first((ev,rec)::tail))by exact(YiH u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail l y)by exact(Ygk u y root stack ev rec tail l Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:Yei(dec_clock x)y ev rec)by(intros a Cond;change(memory(Yj y)a=memory(dec_clock x)a);rewrite End;exact(Ob a Cond)).
split;[exact(YfWd start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].
destruct(YXf start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp&_).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End Owned). }
intros e r tail'(E&R&Ch).
pose proof(proj1(proj1 Xy))as(Et&Crt&_).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(Ymx y ev rec _ Sp _ Ch)as Agree;injection Agree as<-.
apply(Yg9A u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
pose proof(Yg9A(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Sep ev rec tail Cs))as Earlier.
intros parent prev I.
destruct(Ymd _ _ _ _ _ Nest parent prev I)as(Above&Fp).
assert(Hi:YpI en u ev).
{ pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros a Xhi;apply Ob;split;[right;exact Xhi|].
intro Ex;subst a;rewrite Yo in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(packet_interval en u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp hp(Earlier parent prev I)H Top A(conj(N.le_refl _)Max)Before After Dom Be).
- intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[apply J;cbn;tauto|apply Keys;cbn;tauto].
- exact Clear.
- intros base len Alloc;left;exact(Y4h en u ev parent prev Hi Fp Above(proj1(proj2(proj1(proj2 Xen)))parent prev I)base len Alloc).
Qed.
End QbSM.
Module QbSN.
Import QcI QCW Qas Qcp QaE Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa4 FrameIterationWork Qap Qaz QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Q4y Qah Qbq Qbd QQ Qae.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qb4l Qbz Qa4 QdU Qgz QmI QeC QbSI Qzq QbSJ QbSG QbSM Q94 Q0J QbEC QU3 QL8 Qay Qat QaC.
Theorem YgAe input ctxt s0 k bs pl rows n bo arr tx log buf address msg fence first lo op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log -> (op=64 \/op=92) ->YgAR start bs pl rows n bo arr tx log buf address msg fence first lo op.
Proof.
intros D start Before After Key Cases en u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness Call.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(lookup_effects input ctxt s0 k en u ev rec op bs tx msg fence first D Site Cases Bn Men Fr Gap(proj1 Xen)Witness Call)as(Order&Keys&Fields&Keep).
pose proof(YT4 en u _ Men Bn(YgAW op Cases)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Witness as(Pw&Rpe&Pfx&Pk).
assert(Ret:Ycx u bs tx msg fence first((ev,rec)::tail) /\xinv ev rec tail l u/\Yei en u ev rec).
{ destruct Cases as[->| ->].
- pose proof ancestor_byte_checked as Ck.
assert(Pz:Y2l(n2w 64)=true)by(vm_compute;reflexivity).
exact(conj(YfLl input ctxt s0 k en u root stack ev rec tail l(n2w 64)bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Call(ex_intro _ Pw(conj Rpe Pfx))Cen) (conj(YfLk input ctxt s0 k en u root stack ev rec tail l(n2w 64)bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Cen Call) (proj2(YU9 input ctxt s0 k en u ev rec(n2w 64)D Site Pz Bn Men Fr Gap(proj1 Xen)Call)))).
- exact(conj(YfSm input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site Bn Men Nest Xen Call Witness Cen) (conj(YfSl input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site Bn Men Nest Xen Cen Call) (proj2(YfSV input ctxt s0 k en u ev rec D Site Bn Men Fr Gap(proj1 Xen)Call)))). }
destruct Ret as(Cu&Xu&Ob).
refine(conj Cu(conj(ex_intro _ l Xu)(conj Ob(conj _ _)))).
- exists Pw;split;[|exact(conj Pfx Pk)].
apply(YfSk en u bs tx msg fence first Pw Pw Rpe Rpe Pfx Pk Order); [apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|exact Fields|exact Keep].
- intros parent prev I Back Live.
pose proof Rpe as(hp&_&_&_&H&A&Max&BT&TF&FM&MF&FH&_).
assert(Top:Yn u hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
apply(YgAV en u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp hp Live H Top A(conj(N.le_refl _)Max)Before After Dom Be).
+intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[apply J;cbn;tauto|apply Keys;cbn;tauto].
+exact Fields.
+intros a Cell;apply(Keep hp H);unfold YC in Cell;lia.
+intros b len a Low Hi Cell Apart.
assert(Reg:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first(YD bs)64)by(left;left;right;right;right;left;left;left;split;reflexivity).
specialize(Apart _ _ Reg);apply(Keep hp H);unfold YC,YU in*;lia.
+intros b len Alloc;left;exact(Back b len Alloc).
Qed.
Definition YgAf {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->YfWh(dec_clock x)y j ->Head y).
Definition YgAg {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->YfWh(dec_clock x)y j ->Head y/\ (Yr0(dec_clock x)y j ->YbZ start y)).
Theorem YgAh input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->reached QG.entry_call start driver head ->YgAf start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->YgAc start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start Before After Key At Next x y j Past On Step Active Time Live Bx W Un.
destruct(classic(YbH(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W(or_introl Clean))|].
destruct Un as[Clean|(pc&b&Pc&Fetch&Bad&N86&N87&N53&NAr)];[contradiction|].
destruct(classic(w2n b=64 \/w2n b=92))as[Cases|Other].
2:{ apply(Next x y j Past On Step Active Time Live Bx W);right;exists pc,b;tauto. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
exact(YgAS start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch(YgAe input ctxt s0 k bs pl rows n bo arr tx log buf address msg fence first lo _ D Before After Key Cases _)).
Qed.
End QbSN.
Module QbSO.
Import Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import Qbd QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qb4l Qbz QbE Qar Qe0 Qmp QGv QkE QdU QeC Qgz QaF.
Import ListNotations.
Lemma YgAi wide:YT0(n2w(Y8n wide))=true.
Proof. destruct wide;vm_compute;reflexivity. Qed.
  Theorem YgAj wide(en u:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:eval en Yaq=Some(ValWord(n2w(Y8n wide))) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->Ycx en bs tx msg fence first((ev,rec)::tail) ->YZ en ->Yae en ev ->YMh(memory en)ev=true ->evaluate(Yz,en)=(None,u) ->Ycx u bs tx msg fence first((ev,rec)::tail) /\xinv ev rec tail l u/\Yei en u ev rec/\ (forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k) /\ forall a,w2n a+8<=scratchStart ->memory u a=memory en a.
Proof.
intros Bn Men Nest Xen Cen Arena Buf Check Call.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Ye2V en ev rec Fr(proj1(proj1 Xen))Buf Check)as(cur&gas&Lc&Gc&GM&Alc&Rfc).
pose proof(proj2(proj1(YfMj wide en u ev rec cur gas Bn Men Fr Gap(proj1 Xen)Buf Arena Lc Gc GM Alc Rfc Call)))as Ob.
pose proof(YcS en ev rec(proj1 Xen))as Low.
destruct wide.
- exact(conj(YfNB en u root stack ev rec tail l bs tx msg fence first cur gas Bn Men Nest Xen Buf Arena Lc Gc GM Alc Rfc Call Cen) (conj(YfNA en u root stack ev rec tail l bs tx msg fence first cur gas Bn Men Nest Xen Cen Buf Arena Lc Gc GM Alc Rfc Call) (conj Ob(proj2(YfN9 en u ev rec cur gas Bn Men Fr Low Gap(proj1 Xen)Buf Arena Lc Gc GM Alc Rfc Call))))).
- exact(conj(YfN1 en u root stack ev rec tail l bs tx msg fence first cur gas Bn Men Nest Xen Buf Arena Lc Gc GM Alc Rfc Call Cen) (conj(YfN0 en u root stack ev rec tail l bs tx msg fence first cur gas Bn Men Nest Xen Cen Buf Arena Lc Gc GM Alc Rfc Call) (conj Ob(proj2(YfMz en u ev rec cur gas Bn Men Fr Low Gap(proj1 Xen)Buf Arena Lc Gc GM Alc Rfc Call))))).
Qed.
End QbSO.
Module QbSP.
Import QbSI QbRr Qas QcI QCW Qcp QaE Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa4 FrameIterationWork Qap Qaz QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Q4y Qah Qbq Qbd QQ Qae.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qb4l Qbz Qa4 QmI QbSG QbSN Qmh QWg QbE Qar Qci Qai Qaw Qcm QbEB QbRs Qe0 QaG QY QbSO QFi QkE QGv QdU QeC Qgz QaF QbT.
Import ListNotations.
Lemma YgAk:YT0(n2w 81)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgAl {F}(en u:state 64 F)(bs hp:word 64) (P Q R S:Prop):w2n hp<=scratchStart -> (P/\Q/\R/\S/\forall a,w2n a+8<=scratchStart ->memory u a=memory en a) -> (P/\Q/\R/\S/\forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory en a).
Proof.
intros Max(A&B&C&D&Low);refine(conj A(conj B(conj C(conj D _)))).
intros a _ Ha;apply Low;lia.
Qed.
  Theorem YgAm(start:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo en code:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YT0(n2w code)=true -> (forall u root stack ev rec tail l,reached QG.entry_call start Yz en ->eval en Yaq=Some(ValWord(n2w code)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->Ycx en bs tx msg fence first((ev,rec)::tail) ->Yg95 en bs tx msg fence first ->forall hp,Yn en hp ->w2n hp<=scratchStart ->evaluate(Yz,en)=(None,u) ->Ycx u bs tx msg fence first((ev,rec)::tail) /\xinv ev rec tail l u/\Yei en u ev rec/\ (forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k) /\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory en a) ->YgAQ start bs pl rows n bo arr tx log buf address msg fence first lo code en.
Proof.
intros Before After Ck LocalStep u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness Call.
pose proof(YT4 en u _ Men Bn Ck Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Witness as(Pw&Rpe&Pfx&Pk).
pose proof Rpe as(hp&_&_&_&H&A&Max&_).
destruct(LocalStep u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness hp H Max Call)as(Cu&Xu&Ob&Keys&Keep).
refine(conj Cu(conj(ex_intro _ l Xu)(conj Ob(conj _ _)))).
- exists Pw;split;[|exact(conj Pfx Pk)].
apply(YfST en u bs tx msg fence first Pw Pw(w2n bs)Rpe Rpe Pfx(N.le_refl _)); [apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|].
intros h Hp a Lower Bound;unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-;exact(Keep a Lower Bound).
- intros parent prev I Back Live.
assert(Top:Yn u hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
apply(packet_interval en u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp hp Live H Top A(conj(N.le_refl _)Max)Before After Dom Be).
+intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[apply J;cbn;tauto|apply Keys;cbn;tauto].
+exact Keep.
+intros b len Alloc;left;exact(Back b len Alloc).
Qed.
Theorem YgAn start bs pl rows n bo arr tx log buf address msg fence first lo en code:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ en ->(forall ev,YF en ev ->Yae en ev) -> (code=81 \/exists wide,code=Y8n wide/\ forall ev,YF en ev ->YMh(memory en)ev=true) ->YgAQ start bs pl rows n bo arr tx log buf address msg fence first lo code en.
Proof.
intros Before After Arena BufAt Kind.
apply(YgAm start bs pl rows n bo arr tx log buf address msg fence first lo en code Before After).
- destruct Kind as[->|(wide& -> &_)];[exact YgAk|apply YgAi].
- intros u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness hp H Max Call.
apply(YgAl en u bs hp _ _ _ _ Max).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(BufAt ev(proj1(proj1(proj1 Xen))))as Buf.
destruct Kind as[->|(wide& -> &Check)].
+exact(conj(YfM6 en u root stack ev rec tail l bs tx msg fence first Bn Men Nest Xen Buf Arena Call Cen) (conj(YfM5 en u root stack ev rec tail l bs tx msg fence first Bn Men Nest Xen Cen Buf Arena Call) (conj(proj2(YfLc en u ev rec Bn Men Fr Gap(proj1 Xen)Buf Arena Call)) (proj2(YfM2 en u ev rec Bn Men Fr(YcS en ev rec(proj1 Xen))Gap(proj1(proj1 Xen))Buf Arena Call))))).
+exact(YgAj wide en u root stack ev rec tail l bs tx msg fence first Bn Men Nest Xen Cen Arena Buf(Check ev(proj1(proj1(proj1 Xen))))Call).
Qed.
Definition YgAo {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->Q4y.after_mload_cases(dec_clock x)y j -> (YbH(dec_clock x)y j \/forall wide,~YfTd wide(dec_clock x)) ->Head y/\ (Yr0(dec_clock x)y j ->YbZ start y)).
Theorem YgAp input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->YgAo start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->YgAg start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start U P Before After At Next x y j Past On Step Active Time Live Bx W Un.
destruct(classic(YbH(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W(or_introl Clean)(or_introl Clean))|].
destruct Un as[Clean|(pc&b&Pc&Fetch&Bad&N86&N87&N53&NAr&N64&N92)];[contradiction|].
destruct(classic(w2n b=81))as[Byte|Other].
2:{ destruct(classic(exists wide,YfTd wide(dec_clock x)))as[(wide&Ready)|NoneReady].
2:{ apply(Next x y j Past On Step Active Time Live Bx W).
- right;exists pc,b;tauto.
- right;intros wide Ready;apply NoneReady;now exists wide. }
split.
- destruct Ready as((p&Pp&Fb) &Fields);rewrite Pc in Pp;injection Pp as<-.
assert(Code:w2n b=Y8n wide).
{ unfold w2w in Fetch;rewrite Fb in Fetch;injection Fetch as Eq.
pose proof(w2n_lt b)as Small;change(dimword 8)with 256 in Small.
change(dimword 64)with 18446744073709551616 in Eq;destruct wide;cbn[Y8n]in Eq|-*;rewrite !N.mod_small in Eq by lia;lia. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(Ymi start x Yb9 lower M(Yac guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
apply(YgAS start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
apply(YgAn start bs pl rows n bo arr tx log buf address msg fence first lo(Ybj(YaX(dec_clock x))pc)(w2n b)Before After Arena).
+intros ev Act;exact(proj1(Fields ev Act)).
+right;exists wide;split;[exact Code|intros ev Act;exact(proj2(Fields ev Act))].
- intros(((_&B8) &B32) &_);destruct wide;[destruct B32|destruct B8];contradiction. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
split.
- apply(YgAS start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
rewrite Byte.
pose proof(reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(Ymi start x Yb9 lower M(Yac guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
apply(YgAn start bs pl rows n bo arr tx log buf address msg fence first lo(QbT.Ybj(YaX(dec_clock x))pc)81 Before After Arena);[|now left].
intros ev Act;change(YF x ev)in Act.
destruct Bx as(e&r&tail&root&stack&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;unfold YF in E,Act;rewrite E in Act;injection Act as<-;exact Buf.
- intros((((_& [Clean|NotLoad]) &_) &_) &_);[contradiction|].
exfalso;apply NotLoad;exists pc;split;[exact Pc|].
unfold w2w in Fetch;rewrite Byte in Fetch;exact Fetch.
Qed.
End QbSP.
Module QbSQ.
Import Qae QbRr QcI QCW Qcp QaE Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa4 FrameIterationWork Qap Qaz QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Q4y Qah Qbq Qbd QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qb4l Qbz Qa4 QmI QbSG QbE Qar Qci Qai Qaw Qcm Qe0 QaG QY QFi QdU QeC Qgz QaF QbT.
Import ListNotations.
Import QbSP QbSH Qgk QhK QbQq Ql9 Qao QbW Qam.
Lemma YgAq rev:YT0(n2w(YMP rev))=true.
Proof. destruct rev;vm_compute;reflexivity. Qed.
  Lemma YgAr input ctxt s0 k lower head x y j pc(b:word 8)bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j -> ~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->let en:=Ybj(YaX(dec_clock x))pc in eval en Yaq=Some(ValWord(w2w b)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YT0(n2w(w2n b))=true -> (forall u,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->mapped en ->YZ en ->forall ev rec,YaC en ev rec ->Yae en ev ->YH ev ->w2n rec+104<=w2n ev ->YdO en u ev rec/\Yae u ev) -> (forall u root stack ev rec tail l,reached QG.entry_call start Yz en ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->Ycx en bs tx msg fence first((ev,rec)::tail) ->Yg95 en bs tx msg fence first ->forall hp,Yn en hp ->w2n hp<=scratchStart ->Yae en ev ->YZ en ->evaluate(Yz,en)=(None,u) ->Ycx u bs tx msg fence first((ev,rec)::tail) /\xinv ev rec tail l u/\Yei en u ev rec/\ (forall key,List.In key[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)key=FLOOKUP(globals en)key) /\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory en a) ->Head y/\YbZ start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Fetch Before After Check Bank Effects.
split;[|exact(YgAT input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc Bank)].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(Ymi start x Yb9 lower M(Yac guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
apply(YgAS start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
apply(YgAm start bs pl rows n bo arr tx log buf address msg fence first lo en _ Before After Check).
intros u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness hp H Max Call.
apply(Effects u root stack ev rec tail l Site Men Nest Xen Cen Witness hp H Max);[|exact Arena|exact Call].
destruct Bx as(e&r&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1(proj1 Xen)))as Act;change(YF x ev)in Act.
pose proof(proj1(proj1 L))as E;unfold YF in E,Act;rewrite E in Act;injection Act as<-;exact Buf.
Qed.
Definition YgAs {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->Q4y.after_mload_cases(dec_clock x)y j -> (YbH(dec_clock x)y j \/forall wide,~YfTd wide(dec_clock x)) -> (YbH(dec_clock x)y j \/forall rev,~YfWi rev(dec_clock x)) ->Head y/\ (Yr0(dec_clock x)y j ->YbZ start y)).
Theorem YgAt input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->YgAs start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->YgAo start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start U P Before After At Next x y j Past On Step Active Time Live Bx W Un Store.
destruct(classic(YbH(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W Un Store(or_introl Clean))|].
destruct(classic(exists rev,YfWi rev(dec_clock x)))as[(rev&pc&Pc&Fetch)|No].
2:{ apply(Next x y j Past On Step Active Time Live Bx W Un Store);right;intros rev O;apply No;now exists rev. }
pose(b:=n2w(YMP rev):word 8).
assert(Byte:w2n b=YMP rev)by(destruct rev;reflexivity).
set(en:=Ybj(YaX(dec_clock x))pc)in*.
assert(Fb:eval en Yaq=Some(ValWord(w2w b)))by(unfold w2w;now rewrite Byte).
assert(Check:YT0(n2w(w2n b))=true)by(rewrite Byte;apply YgAq).
refine(let R:=YgAr input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo D U P At Past On Step Time Live Bx W NC Pc Fb Before After Check _ _ in conj(proj1 R)(fun _=>proj2 R)).
- intros u Site Call Men Arena ev rec L Buf Fr Gap.
exact(Yg5X input ctxt s0 k en u rev ev rec D Site Fetch Men Fr Gap L Buf Arena Call).
- intros u root stack ev rec tail l Site Men Nest Xen Cen Witness hp H Max Buf Arena Call.
apply(YgAl en u bs hp _ _ _ _ Max).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
exact(conj(YfNb input ctxt s0 k en u rev root stack ev rec tail l bs tx msg fence first D Site Fetch Men Nest Xen Buf Arena Call Cen) (conj(YfNa input ctxt s0 k en u rev root stack ev rec tail l bs tx msg fence first D Site Fetch Men Nest Xen Cen Buf Arena Call) (conj(proj2(YfNZ input ctxt s0 k en u rev ev rec D Site Fetch Men Fr Gap(proj1 Xen)Buf Arena Call)) (proj2(YfNX input ctxt s0 k en u rev ev rec D Site Fetch Men Fr(YcS en ev rec(proj1 Xen))Gap(proj1 Xen)Buf Arena Call))))).
Qed.
End QbSQ.
Module QbSR.
Import QcI QCW Qcp QaE Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa4 FrameIterationWork Qap Qaz QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Q4y Qah Qbq Qbd QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qb4l Qbz Qa4 QmI Qai Qaw Qe0 QFi QaF QbT.
Import ListNotations.
Import Qam.
Import QbSQ BBCopy Ql8 Qnu QbQr QbQs QmA QbQt Qns QbEz Qan.
Lemma YgAu code:List.In code[55;57;62;94;32] ->YT0(n2w code)=true.
Proof. intros[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.
Definition YgAv {F}(s:state 64 F) (code:N):= (List.In code[55;57;62;94] /\Yer s) \/code=32.
Definition YgAw {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->Q4y.after_mload_cases(dec_clock x)y j -> (YbH(dec_clock x)y j \/forall wide,~YfTd wide(dec_clock x)) -> (YbH(dec_clock x)y j \/forall rev,~YfWi rev(dec_clock x)) -> (YbH(dec_clock x)y j \/forall pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) -> ~YgAv(dec_clock x)(w2n b)) ->Head y/\ (Yr0(dec_clock x)y j ->YbZ start y)).
Theorem YgAx input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->YgAw start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->YgAs start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start U P Floor Before After At Next x y j Past On Step Active Time Live Bx W Un Store Out.
destruct(classic(YbH(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W Un Store Out(or_introl Clean))|].
destruct(classic(exists pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) /\ YgAv(dec_clock x)(w2n b)))as[(pc&b&Pc&Fetch&Ready)|NoneReady].
2:{ apply(Next x y j Past On Step Active Time Live Bx W Un Store Out);right;intros pc b Pc Fetch R;apply NoneReady;exists pc,b;tauto. }
set(en:=Ybj(YaX(dec_clock x))pc)in*.
assert(Check:YT0(n2w(w2n b))=true)by(apply YgAu;unfold YgAv in Ready;cbn[List.In]in Ready|-*;intuition congruence).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac guestAst _ s0 D)as Base.
refine(let R:=YgAr input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo D U P At Past On Step Time Live Bx W NC Pc Fetch Before After Check _ _ in conj(proj1 R)(fun _=>proj2 R)).
- intros u Site Call Men Arena ev rec L Buf Fr Gap.
unfold w2w in Fetch;pose proof(YcS en ev rec L)as Low.
destruct Ready as[(Mem&Rdy)|Eq].
+destruct(Yvx en ev Buf Arena(Rdy ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Mem as[E|[E|[E|[E|[]]]]];rewrite<-E in Fetch.
*exact(Yg5h input ctxt s0 k en u true ev rec _ _ D Site Fetch Men Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Call).
*exact(Yg5h input ctxt s0 k en u false ev rec _ _ D Site Fetch Men Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Call).
*exact(Yg5e input ctxt s0 k en u ev rec _ _ D Site Fetch Men Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Call).
*exact(Yg5k input ctxt s0 k en u ev rec _ _ D Site Fetch Men Fr Gap Low L Buf Arena Lc Gc Gc2 Alc Rfc Call).
+rewrite Eq in Fetch;exact(Yg5n input ctxt s0 k en u ev rec D Site Fetch Men Fr Gap Low L Buf Arena(YUk start en M Base Site)Call).
- intros u root stack ev rec tail l Site Men Nest Xen Cen Witness hp H Max Buf Arena Call.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS en ev rec(proj1 Xen))as Low.
unfold w2w in Fetch;destruct Ready as[(Mem&Rdy)|Eq].
+destruct(Yvx en ev Buf Arena(Rdy ev(proj1(proj1(proj1 Xen)))))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Mem as[E|[E|[E|[E|[]]]]];rewrite<-E in Fetch.
*pose proof(copy_reserved input ctxt s0 k en u true root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Buf Arena Lc Gc Gc2 Alc Rfc Call Cen)as Cu.
pose proof(YfOF input ctxt s0 k en u true root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Cen Buf Arena Lc Gc Gc2 Alc Rfc Call)as Xu.
pose proof(proj2(proj1(Yg5h input ctxt s0 k en u true ev rec _ _ D Site Fetch Men Fr Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call)))as Ob.
destruct(proj2(YfOD input ctxt s0 k en u true ev rec _ _ D Site Fetch Men Fr Low Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call))as(Keys&Keep).
refine(conj Cu(conj Xu(conj Ob(conj Keys _))));intros a _ End;apply Keep;lia.
*pose proof(copy_reserved input ctxt s0 k en u false root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Buf Arena Lc Gc Gc2 Alc Rfc Call Cen)as Cu.
pose proof(YfOF input ctxt s0 k en u false root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Cen Buf Arena Lc Gc Gc2 Alc Rfc Call)as Xu.
pose proof(proj2(proj1(Yg5h input ctxt s0 k en u false ev rec _ _ D Site Fetch Men Fr Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call)))as Ob.
destruct(proj2(YfOD input ctxt s0 k en u false ev rec _ _ D Site Fetch Men Fr Low Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call))as(Keys&Keep).
refine(conj Cu(conj Xu(conj Ob(conj Keys _))));intros a _ End;apply Keep;lia.
*pose proof(YfNy input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Buf Arena Lc Gc Gc2 Alc Rfc Call Cen)as Cu.
pose proof(YfNx input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Cen Buf Arena Lc Gc Gc2 Alc Rfc Call)as Xu.
pose proof(proj2(proj1(Yg5e input ctxt s0 k en u ev rec _ _ D Site Fetch Men Fr Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call)))as Ob.
destruct(proj2(YfNv input ctxt s0 k en u ev rec _ _ D Site Fetch Men Fr Low Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call))as(Keys&Keep).
refine(conj Cu(conj Xu(conj Ob(conj Keys _))));intros a _ End;apply Keep;lia.
*pose proof(YfU5 input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Buf Arena Lc Gc Gc2 Alc Rfc Call Cen)as Cu.
pose proof(YfU4 input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Cen Buf Arena Lc Gc Gc2 Alc Rfc Call)as Xu.
pose proof(proj2(proj1(Yg5k input ctxt s0 k en u ev rec _ _ D Site Fetch Men Fr Gap Low(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call)))as Ob.
destruct(proj2(YfU2 input ctxt s0 k en u ev rec hp _ _ D Site Fetch Men Fr Low Gap(proj1 Xen)Buf Arena H Lc Gc Gc2 Alc Rfc Call))as(Keys&Keep).
refine(conj Cu(conj Xu(conj Ob(conj Keys _))));intros a _ End;apply Keep;lia.
+rewrite Eq in Fetch.
pose proof(YUk start en M Base Site)as Rdy.
destruct Witness as(Pw&Rpe&Pfx&Pk).
pose proof(YfWa input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site Fetch Men Nest Xen Buf Arena Call(ex_intro _ Pw(conj Rpe Pfx))Cen)as Cu.
pose proof(YfWZ input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site Fetch Men Nest Xen Cen Buf Arena Call)as Xu.
pose proof(proj2(YfWY input ctxt s0 k en u ev rec D Site Fetch Men Fr Gap Low(proj1 Xen)Buf Arena Rdy Call))as Ob.
destruct(proj2(YfWX input ctxt s0 k en u ev rec hp D Site Fetch Men Fr Low Gap(proj1 Xen)Buf Arena H Rdy Call))as(Keys&Keep).
refine(conj Cu(conj Xu(conj Ob(conj Keys _))));intros a Start End;apply Keep;lia.
Qed.
End QbSR.
Module QbSS.
Import QwD QaQ Qae QcI QCW Qcp QaE Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa4 FrameIterationWork Qap Qaz QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Q4y Qah Qbq Qbd QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qbz Qa4 QmI QbSG Qai Qe0 QaG QFi QdU QeC QaF QbT.
Import ListNotations.
Import QbSH Ql9 Qao Qam QN4 Qgp Q8V QUP Q94 QUg QfC QAt Qsf QsB QaG QZ Qae QbRs Qnl Qaa QQ QdZ Qb5.
Lemma YgAy ev rec i:YH ev ->w2n rec+104<=w2n ev ->(i=8 \/i=88 \/i=136 \/i=232) ->YNQ ev(ev+n2w i)%w/\Ye9 ev rec(ev+n2w i)%w.
Proof.
intros(_&Roof&_)Gap Choice;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split;split.
- intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia.
- rewrite Off by lia;lia.
- intros k In E;apply(f_equal w2n)in E;cbn in In;rewrite !Off in E by lia;lia.
- intro E;apply(f_equal w2n)in E;rewrite Off,Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YgAz start bs pl rows n bo arr tx log buf address msg fence first lo en(op:word 8):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (YsF en op \/Yss en op) ->YgAQ start bs pl rows n bo arr tx log buf address msg fence first lo(w2n op)en.
Proof.
intros Before After Short out root stack ev rec tail l Site Fetch M N Live C Witness Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof Ps as(Act&Tl&_).
pose proof(YcS en ev rec Sx)as Low.
destruct Witness as(Pw&Rt&Prefix).
pose proof Rt as(hp&_&_&_&Hp&Al&Hi&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YfeT en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(J&Cells).
assert(Foot:(forall k,List.In k Yjb ->FLOOKUP(globals out)k=FLOOKUP(globals en)k) /\ forall a,w2n a+8<=scratchStart ->memory out a=memory en a).
{ destruct Short as[E|S].
- exact(proj2(Yeqy en out ev rec op E Fetch M Fe Low Gap(proj1 Sx)Call)).
- exact(proj2(Yeqr en out ev rec op S Fetch M Fe Low Gap(proj1 Sx)Call)). }
destruct Foot as(Keys&W).
assert(Fields:forall i,i=8 \/i=88 \/i=136 \/i=232 ->Yl out ev i=Yl en ev i).
{ intros i I;destruct(YgAy ev rec i Fe Gap I);now apply Cells. }
assert(Bank:YdO en out ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(YfeR en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold YF in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as<-.
exact(Yg2L en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo&Obs).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
assert(Own:forall a,Yev en ev a ->memory out a=memory en a).
{ intros a A;destruct(YzP en ev rec hp a(Yfi en ev rec Act)Fe Hp A)as[X|X].
- apply W;lia.
- destruct(YfLj ev rec a Fe Low Gap X)as(_&Hd&_).
destruct X as[(_&Lt&_)|[->| ->]];[|apply Fields;auto|apply Fields;auto].
apply Cells;[split;[|lia]|exact Hd].
intro E;subst a;rewrite Yo in Lt by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(High:forall a,w2n ev+280<=w2n a ->memory out a=memory en a).
{ intros a X;apply Obs;split;[right;exact X|].
intro Ex;subst a;rewrite Yo in X by(pose proof(w2n_lt ev);lia);lia. }
assert(Khp:FLOOKUP(globals out)(strlit "heap_ptr")=FLOOKUP(globals en)(strlit "heap_ptr"))by(apply Keys;vm_compute;tauto).
assert(Banks:xinv ev rec tail l out).
{ split;[exact Wo|split].
- apply(YUv en out root stack ev rec tail hp N Ps Hp Dom);[|exact Own|exact High|].
+intros low(h&H&Bd);exists h;rewrite Khp;exact(conj H Bd).
+intros p r b len I Rs a Cell.
destruct(YIc en p r b len a(Yfi en p r(Tl p r I))Rs Cell)as(h&H&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-;apply W;lia.
- split;[intros b c B Cap;rewrite Fields in B,Cap by auto;exact(Pl b c B Cap)|rewrite Fields by auto;exact L88]. }
assert(Tables:forall owns,Y7 en bs tx msg fence first owns ->Y7 out bs tx msg fence first owns).
{ intros owns R;exact(Yje en out bs tx msg fence first owns R Dom Be Keys W). }
refine(conj _(conj(ex_intro _ l Banks)(conj Obs(conj(ex_intro _ Pw(conj(Tables Pw Rt)Prefix))_)))).
- destruct C as(owns&T&Res);exists owns;split;[exact(Tables owns T)|].
intros p r[E|I]b len Seg.
+injection E as E1 E2;subst p r;apply(Res ev rec(or_introl eq_refl)b len);exact(YfGq en out ev rec b len Act Own Seg).
+destruct(Ymd _ _ _ _ _ N p r I)as(Above&Fr).
pose proof(Yfi en p r(Tl p r I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fr as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
apply(Res p r(or_intror I)b len);apply(YCc en out p tab' b len Q136);[|intros i Ii|exact Seg].
*apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*apply High;rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
- intros parent prev I Back Packet.
apply(Yg98 bs pl rows n bo arr tx log buf address msg fence first lo en out parent hp hp Packet); [|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After|].
+constructor;[exact Hp|unfold Yn;rewrite Khp;exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be|intros a Bound;apply W;lia].
+intros b len Alloc;left;exact(Back b len Alloc).
Qed.
Import QbSR.
Definition YgB0 {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->Q4y.after_mload_cases(dec_clock x)y j -> (YbH(dec_clock x)y j \/forall wide,~YfTd wide(dec_clock x)) -> (YbH(dec_clock x)y j \/forall rev,~YfWi rev(dec_clock x)) -> (YbH(dec_clock x)y j \/forall pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) -> ~YgAv(dec_clock x)(w2n b)) -> (YbH(dec_clock x)y j \/forall pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) -> ~YsF(dec_clock x)b/\ ~Yss(dec_clock x)b) ->Head y/\ (Yr0(dec_clock x)y j ->YbZ start y)).
Theorem YgB1 input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->YgB0 start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->YgAw start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start U P Before After At Next x y j Past On Step Active Time Live Bx W Un Store Out Copy.
destruct(classic(YbH(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W Un Store Out Copy(or_introl Clean))|].
destruct(classic(exists pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) /\ (YsF(dec_clock x)b \/Yss(dec_clock x)b)))as[(pc&b&Pc&Fetch&Case)|No].
2:{ apply(Next x y j Past On Step Active Time Live Bx W Un Store Out Copy);right;intros pc b Pc Fetch.
split;intro E;apply No;exists pc,b;tauto. }
set(en:=Ybj(YaX(dec_clock x))pc)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
split.
- exact(YgAS start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch(YgAz start bs pl rows n bo arr tx log buf address msg fence first lo en b Before After Case)).
- intros(_&Alt);destruct Case as[E|S].
+apply(YgAT input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Arena ev rec L Buf Fr Gap.
exact(conj(YfeR en u ev rec b E Fetch Men Fr Gap L Call)(YfeS en u ev rec b E Fetch Men Fr Gap L Buf Call)).
+exfalso;destruct Alt as[Cl|Bad];[contradiction|apply Bad;exists pc,b;tauto].
Qed.
End QbSS.
Module QeO.
Import QcI QCW Qcp QaE Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa4 FrameIterationWork Qap Qaz QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Q4y Qah Qbq Qbd QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qbz Qa4 QmI QbSG Qe0 QaF QbT.
Import ListNotations.
Import Qgp QQ Qb5 Qb4l QbSS QbSP QbFZ QbFY Qzq QlC QLW QbT Qam.
Lemma YgB2 op:List.In op YfZY ->YT0(n2w op)=true.
Proof. intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Theorem YgB3 input ctxt s0 k head x y j pc(b:word 8)bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->source_work YE YR(dec_clock x)=Some j -> ~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->let en:=Ybj(YaX(dec_clock x))pc in eval en Yaq=Some(ValWord(w2w b)) ->List.In(w2n b)YfZY ->Head y/\(Yr0(dec_clock x)y j ->YbZ start y).
Proof.
intros D start Before After At Past On Step Head Live W NC Pc en Fetch Byte.
split.
2:{ intros(((([Cl|(_&NA)] &_) &_) &_) &_);[contradiction|].
exfalso;apply NA;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
destruct Byte as[<-|[<-|[]]];cbn;tauto. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
apply(YgAS start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
apply(YgAm start bs pl rows n bo arr tx log buf address msg fence first lo en _ Before After(YgB2 _ Byte)).
intros u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness hp H Max Call.
destruct(YfZZ _ Byte)as(Ck&Pz).
destruct Witness as(Pw&Rpe&Pfx&Pk).
pose proof(YfZX input ctxt s0 k en u root stack ev rec tail l(n2w(w2n b))bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Call(ex_intro _ Pw(conj Rpe Pfx))Cen)as Cu.
pose proof(YfZV input ctxt s0 k en u root stack ev rec tail l(n2w(w2n b))bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Cen Call)as Xu.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj2(YU9 input ctxt s0 k en u ev rec(n2w(w2n b))D Site Pz Bn Men Fr Gap(proj1 Xen)Call))as Ob.
pose proof(YcS en ev rec(proj1 Xen))as Low.
destruct(Y76 input ctxt s0 k en D Site)as(bsg&ws&Bs&Ws&Fit).
pose proof Rpe as(_&_&_&_&_&_&_&_&_&_&_&_&Bslot&_).
rewrite Bslot in Bs;injection Bs as<-.
destruct(YfZU input ctxt s0 k en u ev rec _ ws D Site Ck Bn Fr Low Gap(proj1(proj1 Xen))Ws Call)as(_&Keys&Wint).
refine(conj Cu(conj Xu(conj Ob(conj _ _)))).
- intros key I;apply Keys;apply in_or_app;left;exact I.
- intros a Lo Hi;apply Wint;lia.
Qed.
Import QuV BBCopy QGv QkE.
  Definition YfS:list N:=[49;59;60;63;71;84;85;93;160;161;162;163;164;240;241;242;244;245;250;255].
Definition YgB4:list N:=[55;57;62;82;83;94].
Lemma YgB5 n:List.In n Yg4W ->List.In n YfS \/List.In n YgB4 \/n=32 \/n=243 \/n=253.
Proof.
assert(Check:forallb(fun x=>existsb(N.eqb x)(YfS++YgB4++[32;243;253]))Yg4W=true).
{ rewrite funded_residual_bytes_checked;vm_compute;reflexivity. }
intro I;pose proof(proj1(forallb_forall _ _)Check n I)as Found.
apply existsb_exists in Found as(v&In&Eq);apply N.eqb_eq in Eq;subst v.
apply in_app_iff in In as[W|R];[now left|right].
apply in_app_iff in R as[C|[E|[E|[E|[]]]]];[now left|right;now left|right;right;now left|right;right;now right].
Qed.
Import Qbu QaG.
  Definition YgB6 {F}(s:state 64 F)code:=exists ev,YF s ev/\ (w2n(Y8(memory s)ev 32)mod 32<>0 \/ (List.In code[82;83] /\18446744073709551615<=w2n(Y8(memory s)ev 64)) \/ (List.In code[55;57;62;94] /\200000000<w2n(Y8(memory s)ev 64))).
Definition YgB7 {F}(s t:state 64 F)j:=YbH s t j \/ (~YbH s t j/\exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) /\ ~YsF s b/\ ~Yss s b/\ (List.In(w2n b)YfS \/List.In(w2n b)YgB4/\YgB6 s(w2n b))).
Definition YgB8 {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->YgB7(dec_clock x)y j ->Head y/\YbZ start y).
Theorem YgB9 input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->YgB8 start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->YgB0 start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start Before After At Next x y j Past On Step Active Time Live Bx W Un Store Out Copy Short.
assert(Rest:YgB7(dec_clock x)y j ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo y/\ (Yr0(dec_clock x)y j ->YbZ start y)).
{ intro R;destruct(Next x y j Past On Step Active Time Live Bx W R);auto. }
destruct(classic(YbH(dec_clock x)y j))as[Clean|NC];[apply Rest;now left|].
destruct Un as[Cl|(pc&b&Pc&Fetch&Bad&N86&N87&N53&NAr&N64&N92&N81)];[contradiction|].
destruct(in_dec N.eq_dec(w2n b)YfZY)as[Ar|NAr2].
{ exact(YgB3 input ctxt s0 k head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo D Before After At Past On Step Live W NC Pc Fetch Ar). }
destruct Short as[Cl|Sh];[contradiction|];destruct(Sh pc b Pc Fetch)as(NE&NS).
destruct Copy as[Cl|Cp];[contradiction|];specialize(Cp pc b Pc Fetch).
destruct Out as[Cl|Out];[contradiction|];destruct Store as[Cl|Store];[contradiction|].
apply Rest;right;split;[exact NC|exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact NE|split;[exact NS|]]]]].
assert(In:List.In(w2n b)Yg4W).
{ apply filter_In;split.
- apply in_map_iff;exists(N.to_nat(w2n b));split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;pose proof(w2n_lt b);change(dimword 8)with 256 in*;lia|].
now rewrite N2Nat.id,Bad.
- assert(A:existsb(N.eqb(w2n b))YfSn=false).
{ destruct(existsb _ _)eqn:E;[|reflexivity];exfalso;apply existsb_exists in E as(v&I&Eq);apply N.eqb_eq in Eq;subst v.
clear - I N92 N53 N64 NAr NAr2;unfold YfSn in I;unfold YfWf in NAr;unfold YfZY in NAr2;cbn[List.In]in I,NAr,NAr2;intuition congruence. }
apply N.eqb_neq in N86,N87,N81;unfold Yg4V;now rewrite N86,N87,A,N81. }
unfold w2w in Fetch.
destruct(YgB5 _ In)as[I|[R|[K|[Ret|Rev]]]].
- now left.
- right;split;[exact R|].
destruct Bx as(ev&rec&_&_&_&L0&_&_&_&_&Buf0&_).
assert(Ev:YF(dec_clock x)ev)by exact(proj1(proj1 L0)).
exists ev;split;[exact Ev|].
destruct(N.eq_dec(w2n(Y8(memory(dec_clock x))ev 32)mod 32)0)as[A|A];[right|now left].
assert(Prep:forall wide,w2n b=Y8n wide ->18446744073709551615<=w2n(Y8(memory(dec_clock x))ev 64)).
{ intros wide Code;apply N.nlt_ge;intro Low;apply(Store wide);split.
- exists pc;split;[exact Pc|now rewrite Code in Fetch].
- intros e Act;unfold YF in Act,Ev;rewrite Ev in Act;injection Act as<-.
split;[exact Buf0|unfold YMh;apply andb_true_iff;split;[now apply N.eqb_eq|now apply N.ltb_lt]]. }
destruct(N.eq_dec(w2n b)82)as[X|X];[left;split;[left;auto|exact(Prep true X)]|].
destruct(N.eq_dec(w2n b)83)as[Y|Y];[left;split;[right;left;auto|exact(Prep false Y)]|].
assert(CopyByte:List.In(w2n b)[55;57;62;94]).
{ clear - R X Y;unfold YgB4 in R;cbn[List.In]in R|-*;intuition congruence. }
right;split;[exact CopyByte|apply N.nle_gt;intro G].
apply Cp;left;split;[exact CopyByte|].
intros e Act;unfold YF in Act,Ev;rewrite Ev in Act;injection Act as<-.
unfold Yzt;apply andb_true_iff;split;[now apply N.eqb_eq|now apply N.leb_le].
- exfalso;apply Cp;now right.
- exfalso;apply(Out false);exists pc;split;[exact Pc|rewrite Ret in Fetch;exact Fetch].
- exfalso;apply(Out true);exists pc;split;[exact Pc|rewrite Rev in Fetch;exact Fetch].
Qed.
End QeO.
Module Qgw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Open Scope N_scope.
Import Qb5 QeO QbCB QbFZ QTm Ql9 Qwg QCs QuV.
Import ListNotations.
Definition Yk4(op:word 8):=List.In(w2n op)YfHk \/List.In(w2n op)YfZY.
Definition YgBA:list N:=[53;64;86;87;92]++YfHk++YfZY.
Definition YgBB:=List.filter(fun n=>negb(existsb(N.eqb n)YgBA))YfT2.
Import Qbd.
Lemma YgBC(op:word 8):List.In(N.to_nat(w2n op))YAT.
Proof. apply List.in_seq;pose proof(w2n_lt op)as Small;change(dimword 8)with 256 in Small;lia. Qed.
Local Opaque YAT.
Lemma YgBD:forall n,List.In n YgBB ->n=81 \/List.In n Yg4W.
Proof.
assert(Check:forallb(fun x=>existsb(N.eqb x)(81::Yg4W))YgBB=true).
{ unfold YgBB;rewrite remaining_bank_bytes_checked,funded_residual_bytes_checked;vm_compute;reflexivity. }
intros n I;pose proof(proj1(forallb_forall _ _)Check n I)as Found.
apply existsb_exists in Found as(v&In&Eq);apply N.eqb_eq in Eq;subst v.
destruct(List.in_inv In)as[H|H];[left;now symmetry|now right].
Qed.
Definition YH7(n:N):Prop:=List.In n YfS \/List.In n YgB4 \/n=81 \/n=32 \/n=243 \/n=253.
Lemma YgBE {A} (f:A->bool)x xs:List.In x xs ->f x=true ->List.In x(List.filter f xs).
Proof. intros I E;apply filter_In;auto. Qed.
Lemma YgBF {A B} (f:A->B)x xs y:f y=x ->List.In y xs ->List.In x(List.map f xs).
Proof. intros<- I;now apply in_map. Qed.
Theorem YgBG {F}(s:state 64 F)(op:word 8): ~Yk4 op ->w2n op<>64 ->w2n op<>92 ->~Yfd s op ->YH7(w2n op).
Proof.
intros No B T Price.
assert(Unpriced:~Yeqw op)by(intro P;apply Price;now left).
assert(Bad:Yq0(w2n op)=false).
{ destruct(Yq0 _)eqn:E;[|reflexivity].
exfalso;apply Unpriced;unfold Yq0,YdC0,YdBG in E.
repeat rewrite orb_true_iff in E;repeat rewrite N.eqb_eq in E;repeat rewrite andb_true_iff in E;repeat rewrite N.leb_le in E.
destruct E as[[A|A]|[Sw|[Push|Static]]];unfold Yeqw.
- right;right;right;right;right;exists false;exact A.
- right;right;right;right;right;exists true;exact A.
- right;right;now left.
- right;now left.
- now left. }
assert(In:List.In(w2n op)YgBB).
{ refine(YgBE(fun n=>negb(existsb(N.eqb n)YgBA)) (w2n op)YfT2 _ _).
- unfold YfT2;refine(YgBF N.of_nat(w2n op) (List.filter(fun i=>negb(Yq0(N.of_nat i)))YAT) (N.to_nat(w2n op)) (N2Nat.id _)_).
refine(YgBE(fun i=>negb(Yq0(N.of_nat i))) (N.to_nat(w2n op))YAT _ _);[exact(YgBC op)|].
now rewrite N2Nat.id,Bad.
- apply Bool.negb_true_iff;destruct(existsb _ _)eqn:E;[|reflexivity].
apply existsb_exists in E as(v&Iv&Eq);apply N.eqb_eq in Eq;subst v;exfalso.
unfold YgBA in Iv;apply in_app_iff in Iv as[Bytes|Ar].
+destruct Bytes as[H|[H|[H|[H|[H|[]]]]]];try congruence;apply Unpriced;right;right;right.
*now left.
*right;left;exists false;now symmetry.
*right;left;exists true;now symmetry.
+apply No;now apply in_app_iff in Ar. }
destruct(YgBD _ In)as[H|H];[right;right;now left|].
destruct(YgB5 _ H)as[A|[A|A]];[now left|right;now left|right;right;now right].
Qed.
End Qgw.
Module QbST.
Import QbSE QbSF QY Qa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QaG QaH QJ FrameIterationWork QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF FrameIterationWork.
Import Parameters.
Import QgR QnR QeY Qpe QaF Qb5.
Import Qjl QbEB QbFY QbFZ QbCB QlC Qlb Qae QsB QbSD QbCK Q9c.
Import SourceSemantics.
Import Qgw.
Section Arithmetic.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@YmQ HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix:= (fun x:state 64 HostMemory.HostMemory=>Ye0 x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation RH:= (YuC(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first).
Definition YgBH(head:state 64 HostMemory.HostMemory)lower:Prop:= (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->Y0j head a b ->~YeuT a -> ~Ya b(strlit "go")(n2w 0) ->RH a ->RH b) /\ (forall a b(op:word 8),reached driver head Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Y0j head a b ->RH a -> (~Yk4 op ->w2n op<>64 ->w2n op<>92 ->~Yden a op ->~Yfd a op ->YH7(w2n op) -> (forall ev,YF a ev ->Ybn a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\ (Ix b ->~Yk4 op ->w2n op<>64 ->w2n op<>92 ->~Yf6F a op ->~Yfd a op ->YH7(w2n op) ->W b)).
Lemma arithmetic_reads input ctxt s0 k s t op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Yk4 op ->eval s Yaq=Some(ValWord(w2w op)) ->RH s ->evaluate(Yz,s)=(None,t) ->RH t.
Proof.
intros D start Site Check Fetch(I&Warm)Call.
split.
- destruct Warm as(ev&rec&a&b&Fr&Lo&Gap&St&Tables&_).
destruct(Y76 input ctxt s0 k s D Site)as(block&ws&B&Wk&Fit).
pose proof Tables as(hp&old&fresh&warm&H&Al&Max&_&_&_&_&_&Bs&_).
rewrite Bs in B;injection B as<-.
assert(Keep:(forall key,List.In key Yjb ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall p,w2n ws+640<=w2n p ->w2n p+8<=scratchStart ->memory t p=memory s p).
{ destruct Check as[C|C].
+exact(proj2(YfSR input ctxt s0 k s t ev rec _ ws D Site(proj1(forallb_forall _ _)arithmetic_dispatch_bytes _ C)Fetch Fr Lo Gap St Wk Call)).
+exact(proj2(YfZU input ctxt s0 k s t ev rec _ ws D Site(proj1(YfZZ _ C))Fetch Fr Lo Gap St Wk Call)). }
destruct Keep as(Keys&Mem).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
apply(YfZB s t bs pl rows n bo arr tx log builder msg fence first hp hp I H).
+unfold Yn;rewrite Keys by(cbn;auto);exact H.
+exact Al.
+exact(conj(N.le_refl _)Max).
+apply Keys;cbn;auto.
+apply Keys;cbn;auto.
+exact Dom.
+exact Byte.
+intros p A Z;apply Mem;change(w2n hp<=scratchStart)in Max;lia.
- destruct Check as[C|[C|[C|[]]]].
+exact(YfHm input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site C Fetch Warm Call).
+exact(QbSD.leaf8 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site(eq_sym C)Fetch Warm Call).
+exact(QbSD.leaf74 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site(eq_sym C)Fetch Warm Call).
Qed.
Theorem YgBI input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YgBH head lower ->Yg9T bs pl rows n bo arr tx log builder msg fence first head lower.
Proof.
intros D start Root(Finish&Other);split;[exact Finish|].
intros a b op At Fetch Run Time Origin Live.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(classic(Yk4 op))as[Ar|No].
- destruct(arithmetic_reads input ctxt s0 k a b op D Site Ar Fetch Live Run)as(I&A).
split;intros;assumption.
- destruct(Other a b op At Fetch Run Time Origin Live)as(Index&Next).
destruct(N.eq_dec(w2n op)64)as[H|N64].
+split.
*intros;refine(YgAO input ctxt s0 k a b bs pl rows n bo arr tx log builder msg fence first D Site _(proj1 Live) (proj2 Live)Run).
unfold w2w in Fetch;now rewrite H in Fetch.
*intros;exact(QbSD.leaf64 input ctxt s0 k a b op bs pl rows n bo arr tx log builder msg fence first D Site H Fetch(proj2 Live)Run).
+destruct(N.eq_dec(w2n op)92)as[H|N92].
*split.
-- intros;refine(YgAP input ctxt s0 k a b bs pl rows n bo arr tx log builder msg fence first D Site _(proj1 Live) (proj2 Live)Run).
unfold w2w in Fetch;now rewrite H in Fetch.
-- intros;exact(YfI8 input ctxt s0 k a b op bs pl rows n bo arr tx log builder msg fence first D Site H Fetch(proj2 Live)Run).
*split.
-- intros NI NP;exact(Index No N64 N92 NI NP(YgBG a op No N64 N92 NP)).
-- intros Ib NW NP;exact(Next Ib No N64 N92 NW NP(YgBG a op No N64 N92 NP)).
Qed.
End Arithmetic.
End QbST.
Module Qep.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeO Qas Qa4 QaR QaH Qbq Qb6.
Open Scope N_scope.
Import QgI QfF Qa3 QGj QRC FrameIterationWork QaG Qcl Qem QZ Qbu BBCopy QkE Qab.
Local Opaque evaluate guestAst.
  Definition YDz {F}(s:state 64 F)base credit:Prop:=Ye5 s credit/\exists ev rec,YF s ev/\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ YdK s ev/\chain_aligned s base rec ev/\ Yl s base 16=panSem.Word(n2w 0).
Definition Yln {F}(s:state 64 F):Prop:=exists base credit,YDz s base credit/\credit<=30000002.
Lemma YgBJ {F}(head:state 64 F): (exists n,YAo 1 head=Some n/\n<=30000002) -> (forall ev,YF head ev ->YdK head ev) ->Yln(Yc9 head).
Proof.
intros(n&Pot&Limit)Al.
destruct(YdYB head n Pot)as(ev&rec&E&C&Kind).
assert(G:Ye5 head n)by(apply Y0t;exists 1%nat;exact Pot).
exists rec,n;split;[split;[exact(YK9 head(Yc9 head)n eq_refl eq_refl G)|]|exact Limit].
exists ev,rec;split;[exact E|split;[exact C|split;[exact(Al ev E)|split;[constructor|exact Kind]]]].
Qed.
Definition YgBK {F}(x y:state 64 F):Prop:=forall base credit,YDz x base credit ->credit<=30000002 ->exists next,YDz y base next/\next<=credit.
Definition meter_steps {F}(head:state 64 F)cut:Prop:=forall x y,driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut<clock y ->YgBK x y.
Lemma YgBL {F}(head:state 64 F)cut:Yln(Yc9 head) ->meter_steps head cut ->forall x,driver_prefix head x ->Yan Yar x=true ->cut<clock x ->Yln x.
Proof.
intros Entry Next x Past;induction Past as[|x y Past IH On Step];[intros;exact Entry|].
intros Active Time.
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock y<=clock x-1)in Le.
destruct(IH On ltac:(lia))as(base&n&Live&Limit).
destruct(Next x y Past On Step Active Time base n Live Limit)as(m&P&Bound).
exists base,m;split;[exact P|lia].
Qed.
Lemma YrF {F}(x s:state 64 F):Yln x ->Yj s=Yj x ->Yer s/\(forall ev,YF s ev ->YMh(memory s)ev=true) /\ (forall op,~YgB6 s op).
Proof.
intros(base&credit& (Gas&ev&rec&Act&C&Al&_) &Limit)Frame.
destruct(Yayl x credit Gas)as(e&rc&tail&E&R&_&Weight).
unfold YF in Act;rewrite Act in E;injection E as<-.
assert(Cap:w2n(Y8(memory x)ev 64)<=30000002).
{ assert(L:Ybn x ev 64<=credit).
{ rewrite Weight;change(Ybn x ev 64<=Ybn x ev 64+Ybn x ev 192+1+Ygv x ev rc+Yg1 x tail);lia. }
unfold Ybn in L;rewrite Ybt in L;change(w2n(Y8(memory x)ev 64)<=credit)in L;lia. }
assert(Actual:forall v,YF s v ->v=ev).
{ intros v A;unfold YF in A;rewrite(f_equal(@globals 64 _)Frame:globals s=globals x),Act in A;now injection A. }
assert(Mem:memory s=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(Len:w2n(Y8(memory x)ev 32)mod 32=0).
{ destruct Al as(w&Word&Al);rewrite Ybt in Word;injection Word as<-;exact Al. }
split;[|split].
- intros v A;rewrite(Actual v A),Mem;unfold Yzt;apply andb_true_iff;split;[now apply N.eqb_eq|apply N.leb_le;lia].
- intros v A;rewrite(Actual v A),Mem;apply Ye2T;[exact Al|lia].
- intros op(v&A&Bad);rewrite(Actual v A),Mem in Bad;intuition lia.
Qed.
End Qep.
Module QlR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QaG QJ Qep Qa3 Qem QZ QPj QAk QaJs Qbm Qar0 Qx2 Qx5 Q87 QxS Qex FrameIterationWork Qa4 Qbq QaH Qcm QcI QQ QG QY Qar Qci Qai Qab Qac QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YCo {F}(s:state 64 F)base:Prop:=exists ev rec,YF s ev/\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ YdK s ev/\chain_aligned s base rec ev/\Yl s base 16=panSem.Word(n2w 0).
  Definition YFZ {F}(x y:state 64 F)credit:Prop:=forall e,Ys0(dec_clock x)y e ->YQP e ->YQ2 e=false ->YQF e=false ->exists next,Ye5 y next/\next<=credit.
Lemma YgBM {F}(start x y:state 64 F)credit:mapped x ->YZ x ->YbZ start x ->evaluate(YR,dec_clock x)=(None,y) ->Ye5 x credit ->YFZ x y credit ->exists next,Ye5 y next/\next<=credit.
Proof.
intros M Arena(ev&rec&tail&root&stack&Stack&Nest&Ch&_)Run Gas Other.
assert(Head:YdzD x)by(exists ev,rec,tail,root,stack;auto).
assert(Geo:Yaz5 x).
{ intros a b rest Current;destruct(YcCI _ _ _ _ Current)as(d&I).
apply YcC9;exact(proj1(YdzE x d a b rest Head I)). }
assert(Operands:Ybtb x).
{ intros a b rest Current;destruct(YcCI _ _ _ _ Current)as(d&I).
destruct Arena as(hp&fp&sp&Ptr&Order).
exact(YcCD x a b rest hp fp sp Ptr Order(proj2(proj2(YdzE x d a b rest Head I)hp fp sp Ptr))). }
destruct(classical_dec(exists next,Ye5 y next/\next<=credit))as[Done|No];[exact Done|].
destruct(YdzC x y credit M(proj1(proj2(proj2(proj1 Stack))))Geo(fun _ _ _=>Operands) (fun _ _ _=>conj Operands Arena) (fun e E Need Push Imm _=>False_rect _(No(Other e E Need Push Imm)))Run Gas)as(m&P&Bound).
exists m;split;[exact P|lia].
Qed.
Definition YgBN {F}(start head:state 64 F)cut:Prop:=forall x y,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut<clock y ->YbZ start x ->YZ x ->forall base credit,YDz x base credit ->credit<=30000002 ->YCo y base/\YFZ x y credit.
Theorem YgBO {F}(start head:state 64 F)lower cut:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=cut -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->YbZ start x) ->YgBN start head cut ->meter_steps head cut.
Proof.
intros M B Root U P Le Earlier Steps x y Prefix On Run Next Time base credit Live Cap.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
pose proof(reached_trans _ _ _ _ _ _ Root(Ycl head x Prefix))as At.
pose proof(Ymi start x Yb9 lower M B U P eq_refl At ltac:(lia))as Ar.
pose proof(Earlier x Prefix On ltac:(lia))as Head.
destruct(Steps x y Prefix On Run Next Time Head Ar base credit Live Cap)as(Al&Other).
destruct(YgBM start x y credit(path_mapped _ _ _ _ M At)Ar Head Run(proj1 Live)Other)as(m&Gas&Bound).
exists m;exact(conj(conj Gas Al)Bound).
Qed.
End QlR.
Module QbSU.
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
Import Qq0 Q1V QNz QBj QZ QT Ql8 QqB QU QbW QiH Qcl Qaa Qao QbE Qzn Qbn QTJ QQ QbCr Qnu QbEQ QbCs QzB Qbb QfP Qbd Qff QhK Qac Qaq QJ QbD Qaj Qbu QY QN QG QdS QHJ QGa Qmp Qae Qak Qo3 Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YgBP {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(ev rec:word 64)(P:state 64 F->Prop)o:Yjp mark(effect_function YX8 5)body=true ->panSem.code start=Yi ->reached QG.entry_call start body e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,(YAm f=true \/f=strlit "charge_gas") ->YN site f args ->YcR body e P site f args) -> (forall u z amount rv,reached QG.entry_call start Ydc u ->mapped u ->P u ->YaC u ev rec ->Yae u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydc,u)=(Some(panSem.Return rv),z) ->P z) -> (forall q,mark q=true ->forall x r z,reached body e q x ->YjC e x ev rec ->evaluate(q,x)=(r,z) ->YaZ r ->globals z=globals x/\YdV x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32))) -> (forall x z,globals z=globals x ->YdV x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->Yae x ev ->YaC x ev rec ->YaC z ev rec ->P x ->P z) ->P e ->YaC e ev rec ->Yae e ev ->YZ e ->evaluate(body,e)=(o,y) ->YaZ o ->P y.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\YjC e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YDK e x z ev rec D Bx))).
refine(proj1(YBB body e Q T _(Yp0 _ _ Q T YX8 _ M 5)M mark _ body Check e o y(reached_root _ _) (conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YX8 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Pop|Chg]|Pca]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkU body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGv Look)as ->.
exact(Y6m(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args(or_intror eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkU body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkU body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YO8 Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRh _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk6 _(YkF 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkF 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px&Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G&W).
pose proof Bx as(Bk&Bf&Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:YjC e z ev rec)by(apply(Y71 e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.
Lemma YgBQ {F}(start e y:state 64 F)(ev rec hp0 cur gas:word 64)(P:state 64 F->Prop)o:panSem.code start=Yi ->reached QG.entry_call start Ywy e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,(YAm f=true \/f=strlit "charge_gas") ->YN site f args ->YcR Ywy e P site f args) -> (forall u z amount rv,reached QG.entry_call start Ydc u ->mapped u ->P u ->YaC u ev rec ->Yae u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydc,u)=(Some(panSem.Return rv),z) ->P z) -> (forall x z,globals z=globals x ->(forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a) ->YaC x ev rec ->YaC z ev rec ->P x ->P z) ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->Yn e hp0 ->w2n hp0<=scratchStart ->P e ->YaC e ev rec ->Yae e ev ->YZ e ->evaluate(Ywy,e)=(o,y) ->YaZ o ->P y.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT L G G2 Al Lim He High Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\YjC e x ev rec/\Yn x hp0).
assert(T2:forall x z,Yx z=Yx x ->Q x ->Q z).
{ intros x z D(Px&Bx&Hx);split;[exact(Same x z D Px)|split;[exact(YDK e x z ev rec D Bx)|unfold Yn in*;rewrite(f_equal snd D:globals z=globals x);exact Hx]]. }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine(proj1(YBB Ywy e Q T _(Yp0 _ _ Q T YfTr _ M 5)M YfJe _ Ywy mcopy_rule_checked e o y(reached_root _ _) (conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))He))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfTr,YX8 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Cost].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkU Ywy e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGv Look)as ->.
exact(Y6m(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
*unfold Yn in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args(or_intror eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkU Ywy e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
*unfold Yn in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkU Ywy e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
*unfold Yn in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YO8 Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRh _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk6 _(YkF 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yn in*;rewrite Kz by(vm_compute;tauto);exact Hx.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkF 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSA(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Vx(Ybt _ _ _)Body)as(Mf&Gf).
apply(T2 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact(conj Px(conj(conj Bk(conj Bf Ba))Hx))].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
- intros q Check x r z At(Px&Bx&Hx)Body Fl;apply YfJf in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
pose proof(YfTq x z r Cx Body Fl)as ->.
destruct(YfTp x z hp0 Cx Hx Body)as(Hz&Ko).
assert(Gz:globals z=globals x).
{ apply fmap_eq_flookup;intro key;destruct(decide(key=strlit "heap_ptr"))as[->|Nk];[|exact(Ko key Nk)].
unfold Yn in Hz,Hx;rewrite Hz,Hx;reflexivity. }
pose proof Bx as(Bk&Bf&Ba).
pose proof(proj1(proj2(proj1 Bk)))as(bb&cc&tp&_&_&Tp&Tr&_).
assert(Keep:forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a).
{ intros a Prot.
refine(temporary_record_cell x ev rec hp0 tp Mx Fr Gap Tp _ z None a Body Fl(conj(proj1(proj1 Bk))Bf)Prot).
intros q args x' AtQ Mark Here' Stack Spx a' Prot'.
destruct mcopy_scope as(Outside&Closed&RootS).
pose proof(YNU _ _ _ _ _ _ Outside Closed RootS(proj1 M)(reached_trans _ _ _ _ _ _ At AtQ)Mark)as Lex.
exact(mcopy_record_word e x' q args ev rec _ cur _ gas _ hp0 a' tp M Fr(proj1(proj1 Se))(Ybt _ _ _)(Ybt _ _ _)L(Ybt _ _ _)G G2 Al Lim He High Lex Here'(proj2 Stack)(proj2(proj2(proj2(proj1 Stack))))Spx Tr Rlo Prot'). }
assert(Bz:YjC e z ev rec)by(apply(Y71 e x z ev rec Fr Gap Gz);[intros a A;apply Keep;right;exact A|exact Bx]).
split;[exact(HT x z Gz Keep(proj1 Bk)(proj1(proj1 Bz))Px)|split;[exact Bz|exact Hz]].
Qed.
End QbSU.
Module QbSV.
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
Import QzC QbI8 QbI7 QZ QT QU QfD Qf6 QJO QbW QaF Qao QbE QaU Qxf Qbn QQ Qbd QhK Qgk Qaz Qbm QJ Qab QN QG Qap Qa3 Qf3 QuN Qc2 Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import ListNotations.
Lemma YgBR {F}(x z:state 64 F)ev rec err rv:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YaC x ev rec ->Ya x(strlit "err")err ->evaluate(Yh guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap((Ev&Cur& (empty&Empty) &_) &_)Arg Body.
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(Ycn _ _ _ M Fr);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yl x ev 64)as[reg]eqn:R;destruct(Yl x ev 192)as[spill]eqn:S;destruct(Yl x ev 184)as[spent]eqn:P.
pose proof(Ye4 x ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(Ye4 x ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,Ybn;rewrite R,S.
exact(YayQ x z ev rec empty err reg spill spent rv(proj1 M)Ev Cur Empty Gap Room Arg Left Debt P(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.
Theorem YgBS {F}(s t:state 64 F)ev rec(op:word 64)f body: (exists cost,Yge op dispatcher=Some(cost,Some(Ykl f))) ->FLOOKUP Yi f=Some([],(body,One)) -> (forall o y,evaluate(body,set_locals FEMPTY(dec_clock(YaY s op)))=(o,y) ->YaZ o ->YaC y ev rec/\spendable y ev<=spendable s ev) ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->evaluate(Yz,s)=(None,t) ->spendable t ev<=spendable s ev.
Proof.
intros Route Fn Keep Fetch M Fr Gap Call.
set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YaC z ev rec/\spendable z ev<=spendable s ev).
{ intros z r Run Good.
apply(YzY en z _ _ _(fun x=>YaC x ev rec/\spendable x ev<=spendable s ev)r Route(Yxw _ _ Fn)eq_refl M);[| |exact Run|exact Good].
- intros x y D(W&B);split;[exact(YeB x y ev rec D W)|].
unfold spendable,Ybn,Yl;rewrite(f_equal fst D:memory y=memory x);exact B.
- intros y o Body Flow;apply(Keep o y Body);destruct o;exact Flow||contradiction. }
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&B);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
change(spendable(Yj t)ev<=spendable s ev);rewrite End.
exact(N.le_trans _ _ _(YgBR entry u ev rec err v Mz Fr Gap Lz Arg Body)B).
Qed.
Theorem YgBT {F}(start s t:state 64 F)(rev:bool)ev rec:mapped start ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w(YMP rev))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Yae s ev ->YZ s ->evaluate(Yz,s)=(None,t) ->spendable t ev<=spendable s ev.
Proof.
intros Ms Root Fetch M Fr Gap Live Buf Arena Call.
pose proof(YffH start s t _ _ _(output_nullary rev) (output_code rev)Root Fetch M Call)as Hit.
refine(YgBS s t ev rec _ _ _(output_nullary rev)(output_code rev)_ Fetch M Fr Gap Call).
intros o y Body Flow;split.
- exact(proj1(YffG start _ y rev ev rec o Ms Hit M Fr Gap Buf Arena Live Body Flow)).
- exact(YffK start _ y rev ev rec o Ms Hit M Fr Gap Buf Arena(proj1 Live)Body Flow).
Qed.
End QbSV.
Module QbSW.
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
Import QeU Qq0 Q1V QNz QgP QBj QT Qa2 Ql8 QU QbW QiH Qan Qaa Qao QbE Qzn QCS Qbn QQ QzB Qbd Qff QhK Qac Qaq QJ QbD Qaj QY QN QG QdS QHJ QGa Qae Qak Qo3 Qar Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YgBU {F}(start e y:state 64 F)(ev rec hp0 st pad:word 64)(P:state 64 F->Prop)o:panSem.code start=Yi ->reached QG.entry_call start Ysn e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,(YAm f=true \/f=strlit "charge_gas") ->YN site f args ->YcR Ysn e P site f args) -> (forall u z amount rv,reached QG.entry_call start Ydc u ->mapped u ->P u ->YaC u ev rec ->Yae u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydc,u)=(Some(panSem.Return rv),z) ->P z) -> (forall x z,w2n hp0+32<=w2n Yy ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->YaC x ev rec ->YaC z ev rec ->P x ->P z) ->Yn e hp0 ->w2n YG<=w2n hp0 ->w2n hp0<=w2n Yy ->FLOOKUP(globals e)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals e)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YG ->P e ->YaC e ev rec ->Yae e ev ->YZ e ->evaluate(Ysn,e)=(o,y) ->YaZ o ->P y.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT He Hf Hlim Ste Pde As Ap Sp Pf Pe Se Be Ae Run Flow.
pose proof Fr as(Pf0&Roof&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\YjC e x ev rec/\Yn x hp0/\ FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad)).
assert(T2:forall x z,Yx z=Yx x ->Q x ->Q z).
{ intros x z D(Px&Bx&Hx&Sx&Dx);pose proof(f_equal snd D:globals z=globals x)as G.
split;[exact(Same x z D Px)|split;[exact(YDK e x z ev rec D Bx)|]].
unfold Yn in*;rewrite G;exact(conj Hx(conj Sx Dx)). }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine(proj1(YBB Ysn e Q T _(Yp0 _ _ Q T YfNN _ M 5)M YfOH _ Ysn YfOf e o y(reached_root _ _) (conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))(conj He(conj Ste Pde))))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx&Sx&Dx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfNN in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfOg x z _ args p ls rt r(or_introl eq_refl)(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkU Ysn e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGv Look)as ->.
exact(Y6m(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Chg;subst f.
pose proof(YfOg x z _ args p ls rt r(or_intror(or_introl eq_refl))(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args(or_intror eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkU Ysn e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YO8 Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRh _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk6 _(YkF 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof(YfOh x z args Ydc ls rt r(proj1 Mx)Enter Body)as Ks.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yn in*;rewrite Kz by(vm_compute;tauto);rewrite !Ks by(cbn;tauto);exact(conj Hx(conj Sx Dx)).
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkF 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Check x r z At(Px&Bx&Hx&Sx&Dx)Body Fl;apply YfOI in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
assert(HLv:w2n Yy=2952790016)by reflexivity.
change scratchStart with 2952790016 in Rlo.
assert(RB:forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->Q y').
{ intros y' L32 Gy Ky.
assert(Bz:YjC e y' ev rec)by(apply(Y71 e x y' ev rec Fr Gap Gy);[intros a A;apply Ky;right;lia|exact Bx]).
split;[exact(HT x y' L32 Gy Ky(proj1(proj1 Bx))(proj1(proj1 Bz))Px)|split;[exact Bz|]].
unfold Yn in*;rewrite Gy;exact(conj Hx(conj Sx Dx)). }
assert(RPush:YS0 Ysn e Q(strlit "stack_push")).
{ unfold YS0;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "stack_push")args)(strlit "stack_push")args)by exact(conj eq_refl eq_refl).
pose proof(HS _(strlit "stack_push")args(or_introl eq_refl)Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)as Pu.
pose proof(YkU Ysn e e ev rec _(strlit "stack_push")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0)as Bku.
pose proof(YfOj y0 u args b ls sh o0(proj1 My)Enter Body0)as K.
assert(Kf:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals y0)(strlit "frame_mem_ptr")).
{ pose proof Enter as(vs&_&L&_);rewrite(proj1 My)in L.
assert(Kc:preserves_key(strlit "frame_mem_ptr")8(strlit "stack_push")=true)by(vm_compute;reflexivity).
exact(YbK(strlit "frame_mem_ptr")8(strlit "stack_push")Kc vs b ls sh L(set_locals ls(dec_clock y0))u o0(proj1 My)Body0). }
destruct(YEj y0 args b ls sh(proj1 My)Enter)as(-> &Width).
pose proof(proj1(proj1 Bk))as(Vy&_&_&Sty).
pose proof(Ydc1(set_locals ls(dec_clock y0))u ev o0 My Fr Vy Sty Width Body0 Fl0 Bf)as Bfu.
destruct o0 as[[| | | |rv|tag ex|evt]|];try contradiction Fl0.
- split;[exact Pu|split;[split;[exact Bku|split;[exact Bfu|exact(YfOi(set_locals ls(dec_clock y0))u rv My Ba Body0)]]|]].
unfold Yn in*;rewrite !K by(cbn;tauto);exact(conj Hy(conj Sy Dy)).
- change(tag=strlit "EvmErr")in Fl0;subst tag.
destruct Sty as(base&sp&cap&fp&top&B8&S16&C232&Le& (Pos&Le1024) &_).
destruct(YRt(set_locals ls(dec_clock y0))u ev sp cap ex My Fr Vy S16 C232 Le Le1024 Body0)as(_&_&Eq).
exact(T2 y0 u Eq(conj Py(conj(conj Bk(conj Bf Ba))(conj Hy(conj Sy Dy))))). }
assert(RPc:YS0 Ysn e Q(strlit "pc_add")).
{ unfold YS0;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "pc_add")args)(strlit "pc_add")args)by exact(conj eq_refl eq_refl).
pose proof(YfOg y0 u _ args b ls sh o0(or_intror(or_intror eq_refl))(proj1 My)Enter Body0)as K.
split;[exact(HS _(strlit "pc_add")args(or_introl eq_refl)Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)|split;[split;[|split]|]].
- exact(YkU Ysn e e ev rec _(strlit "pc_add")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0).
- apply(Yjs y0 u ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YHH y0 u(strlit "pc_add")args b ls sh ev o0 ltac:(vm_compute;reflexivity)My(proj1(proj1(proj1 Bk)))Enter Body0).
- destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(unfold kkeys;cbn;tauto);auto.
- unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hy(conj Sy Dy)). }
exact(YfOe x z r Q Ysn e hp0 st pad Cx Hx Hf Hlim Sx Dx As Ap Sp Pf RB T2 RPush RPc At Body Fl).
Qed.
End QbSW.
Module Qhn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q0J QbFZ QbFY QbEB QL8 Qzq Q9c Q94 QOA QUP QZ QdZ Ql9 QbW QaF Qaa Qao QlC QVj Qxf Qfs QQ Qbd Qac QJ Q4y QN QG Qkj QU3 QbEC.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.
Import ListNotations.
Definition YgBV:list N:=[86;87;92;53;64;4;5;6;7;9;8;74].
Definition YgBW {F}(s:state 64 F):=exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n bs+80<=scratchStart.
Lemma YgBX input ctxt s0 k s t ev rec b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w b)) ->List.In b YgBV ->YgBW s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec/\Yl t ev 32=Yl s ev 32.
Proof.
intros D start M0 At Fetch Byte(bs&Bs&Fit)Fr Gap Live Call.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Class:YmS ev rec(ev+n2w 32)%w).
{ split;[right;lia|intros i I E;apply(f_equal w2n)in E;rewrite O in E;cbn in I;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia]. }
assert(Apart:YuS s ev(ev+n2w 32)%w).
{ intros bank c B C;destruct(proj2(proj2(proj2(proj1 Live))))as(base&h&cap&fp&top&B' &_&C' &_&_&_&L&_).
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;right;lia. }
set(addr:=(ev+n2w 32)%w).
assert(High:scratchStart<=w2n addr)by(unfold addr;pose proof(proj1 Fr);lia).
assert(Hand:Ye9 ev rec addr).
{ unfold addr;split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq;rewrite O in Eq.
- cbn in I;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Cell:cellP s ev rec addr(memory s addr))by(exact(conj Live(conj Apart eq_refl))).
assert(Jump:forall c,b=YGL c ->YdO s t ev rec/\Yl t ev 32=Yl s ev 32).
{ intros c ->;split;[exact(YfJo c s t ev rec Fetch M Fr Gap Live Call)|].
exact(YfKu c s t ev rec addr Fetch M Fr Gap Class(proj2 Class 0(or_introl eq_refl))Hand Cell Call). }
destruct Byte as[<-|[<-|[<-|[<-|[<-|Ar]]]]].
- exact(Jump false eq_refl).
- exact(Jump true eq_refl).
- split;[exact(YfSV input ctxt s0 k s t ev rec D At Fetch M Fr Gap Live Call)|].
exact(YfSZ input ctxt s0 k s t ev rec addr D At Fetch M Fr Gap Class Hand High Cell Call).
- split;[exact(YfKn input ctxt s0 k s t ev rec D At Fetch M Fr Gap Live Call)|].
destruct calldata_nullary_route as(R&Fn).
exact(YfLI input ctxt s0 k s t ev rec _ _ _ addr D R Fn(YfLH input ctxt s0 k ev rec addr(memory s addr)D Fr Gap Class High)At Fetch M Fr Gap Hand Cell Call).
- split.
+exact(YU9 input ctxt s0 k s t ev rec(n2w 64)D At ltac:(vm_compute;reflexivity)Fetch M Fr Gap Live Call).
+exact(YfLf start s t ev rec addr bs _ M0 At ancestor_byte_checked Fetch Fr Gap Class Hand Bs Fit ltac:(right;lia)Cell Call).
- destruct(Y76 input ctxt s0 k s D At)as(q&ws&B&W&Digits).
rewrite Bs in B;injection B as<-.
change(List.In b(YfWf++YfZY))in Ar.
apply in_app_iff in Ar as[A|A].
+assert(C:YfHg(n2w b)=true/\Y2l(n2w b)=true).
{ destruct A as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;split;reflexivity. }
split;[exact(YU9 input ctxt s0 k s t ev rec _ D At(proj2 C)Fetch M Fr Gap Live Call)|].
exact(YfSN input ctxt s0 k s t ev rec addr ws _ D At(proj1 C)Fetch Fr Gap Class Hand W ltac:(lia)Cell Call).
+destruct(YfZZ b A)as(C&Pr).
split;[exact(YU9 input ctxt s0 k s t ev rec _ D At Pr Fetch M Fr Gap Live Call)|].
exact(YfZQ input ctxt s0 k s t ev rec addr ws _ D At C Fetch Fr Gap Class Hand W ltac:(lia)Cell Call).
Qed.
End Qhn.
Module QbSX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QlR Qep Qem QaG Qao Qow QDy QDV Qub Qhw Qgz QZ Qaa.
Open Scope N_scope.
  Lemma YgBY {F}(s:state 64 F)base rec ev:chain_aligned s base rec ev ->YcMs ev rec base.
Proof.
intro Ch;induction Ch as[ev|rec ev parent prev Gap Fr High Room Fp P V Al Ch IH].
- now left.
- right;destruct IH as[->|[H R]];pose proof(w2n_lt parent);lia.
Qed.
Lemma YgBZ ev rec a:w2n rec+104<=w2n ev ->YLU rec ev a ->YOJ ev rec a.
Proof.
intros Gap[[Small|High]|Large].
- replace a with(rec+n2w(w2n a-w2n rec))%w.
+apply Y7l;[exact Gap|now left|lia|lia].
+apply w2n_11;rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
- split;[now right|];intro E;subst a;rewrite Yo in High by(pose proof(w2n_lt ev);lia);lia.
- replace a with(rec+n2w(w2n a-w2n rec))%w.
+apply Y7l;[exact Gap|now left|lia|lia].
+apply w2n_11;rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma YgBa {F}(s t:state 64 F)base ev rec:w2n rec+104<=w2n ev ->chain_aligned s base rec ev ->Yl s base 16=panSem.Word(n2w 0) ->Yei s t ev rec ->chain_aligned t base rec ev/\Yl t base 16=panSem.Word(n2w 0).
Proof.
intros Gap Ch Kind Keep;split.
- apply(YdGo s t base rec ev Ch);intros a M;exact(Keep a(YgBZ ev rec a Gap M)).
- unfold Yl;rewrite Keep;[exact Kind|].
apply Y7l;[exact Gap|exact(YgBY s base rec ev Ch)|lia|lia].
Qed.
Theorem YgBb {F}(s t:state 64 F)base credit ev rec:YDz s base credit ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->Yei s t ev rec ->YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) -> (Yl t ev 32=Yl s ev 32 \/YdK t ev) ->YCo t base.
Proof.
intros(_&e&r&A&C&Al&Ch&Kind)E R Gap Keep At Rt Len.
unfold YF in A,E;rewrite E in A;injection A as<-;rewrite R in C;injection C as<-.
exists ev,rec;split;[exact At|split;[exact Rt|split]].
- destruct Len as[Same|L];[exact(YsK s t ev Al Same)|exact L].
- exact(YgBa s t base ev rec Gap Ch Kind Keep).
Qed.
End QbSX.
Module QbSY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeU Qem QaH QJ Qab QZ Qf6 Qgz QbW Qwi QaF Qaa FrameIterationWork Qa4 Qao QaU Qbn Qbq QaR QQ Qbz Qbd Qff Qaz QN Qap Qkj QfN.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YgBc {F}(s t:state 64 F)ev rec op fuel:Yxy YcP fuel op=true ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->evaluate(Yz,s)=(None,t) ->Yl t ev 32=Yl s ev 32.
Proof.
intros Check Fetch M Fr Gap Live Call;set(en:=YaY s op).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Class:YmS ev rec(ev+n2w 32)%w).
{ split;[right;lia|intros i I E;apply(f_equal w2n)in E;rewrite O in E;cbn in I;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia]. }
assert(Apart:YuS s ev(ev+n2w 32)%w).
{ intros b c B C;destruct(proj2(proj2(proj2(proj1 Live))))as(base&h&cap&fp&top&B' &_&C' &_&_&_&L&_).
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;right;lia. }
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YaC z ev rec/\Yl z ev 32=Yl s ev 32).
{ intros z r Run Good;unfold Yxy in Check;destruct(Yge op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(YlE _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
assert(Flow:YaZ r)by(destruct r;exact Good||contradiction).
split;[exact(Y1t leaf en z ev rec fuel r Check M Fr(proj1 Live) (proj1(proj2 Live)) (proj2(proj2 Live))Run Flow)|].
exact(Yf8x leaf en z ev rec fuel r _ Check M Fr Gap Live Apart Class Run Flow). }
destruct(YaB YE Yz s)as(k&W).
destruct(Yg2 s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&Before);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(proj1 Lz)as(E&C&Empty&_).
destruct(QfN.exception_table_frame entry u ev rec err v Mz Empty E C Fr Gap Arg Body)as(_&Keep).
rewrite<-Before;unfold Yl;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
apply Keep;split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq;rewrite O in Eq.
+cbn in I;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
+rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbSY.
Module QbSZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeU QbSY QbI6 QfX QZ QT QU Ql9 Qe0 QbW Qwi QRI QEM Qwf QaF Qaa Qao QaU Qxf Qbn QQ Qbd Qff Qaj QlW QN QSk QLZ Qad.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.
Lemma YgBd {F}(s t:state 64 F)ev rec i j sp rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YaC s ev rec ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->Yl t ev 32=Yl s ev 32.
Proof.
intros M Fr Gap I J Height Li Lj((Ev&R&Empty&Placed) &Bank&Record)Run.
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fp&Lo&Order&End).
rewrite Height in H;injection H as<-.
destruct(Ye0Y s t ev i j sp b c rv M Fr Ev I J Height B Fit Size Li Lj Run)as(G&Keep).
unfold Yl;apply Keep;right;rewrite Yo by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition length_state {F}(origin x:state 64 F)ev rec:=YaC x ev rec/\Yl x ev 32=Yl origin ev 32.
Lemma YgBe {F}(origin x y:state 64 F)ev rec:Yx y=Yx x ->length_state origin x ev rec ->length_state origin y ev rec.
Proof.
intros D(S&K);split;[exact(YeB x y ev rec D S)|].
unfold Yl;rewrite(f_equal fst D:memory y=memory x);exact K.
Qed.
Lemma YgBf {F}(origin x y:state 64 F)ev rec stmt fuel rr:w2n rec+104<=w2n ev ->Yeh(effect_function YcP fuel)stmt=true ->mapped x ->YH ev ->length_state origin x ev rec ->evaluate(stmt,x)=(rr,y) ->YaZ rr ->length_state origin y ev rec.
Proof.
intros Gap Check M Fr((St&Bk&R) &W)E Flow;split.
- exact(Y1t stmt x y ev rec fuel rr Check M Fr St Bk R E Flow).
- exact(eq_trans(Yff2 stmt x y ev rec fuel rr Check M Fr Gap(conj St(conj Bk R))E Flow)W).
Qed.
Lemma YgBg {F} b(s t:state 64 F)ev rec r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->length_state s t ev rec.
Proof.
intros Range O M Fr Gap Live Run Flow.
refine(Ye0b ev rec(fun x=>length_state s x ev rec)_ _ _ _ b s t r Range O M Fr _ Run Flow).
- exact(fun x y=>YgBe s x y ev rec).
- intros x(S&_);exact(proj1 S).
- exact(fun stmt x y fuel rr=>YgBf s x y ev rec stmt fuel rr Gap).
- intros x y i j sp rv Mx Fx I J H Li Lj(S&W)E.
split;[exact(proj1(Ye0c x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E))|].
exact(eq_trans(YgBd x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E)W).
- exact(conj Live eq_refl).
Qed.
Lemma YgBh {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:w2n rec+104<=w2n ev ->mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->length_state origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaZ r ->length_state origin t ev rec.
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
apply(YgBe origin u(set_locals(locals s)u)ev rec eq_refl).
destruct Live as(L&W).
destruct(Ye0c en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)as(N&K).
exact(conj N(eq_trans(YgBd en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)W)).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBb(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YgBi {F} exchange(s t:state 64 F)ev rec:eval s Yaq=Some(ValWord(n2w(YMz exchange))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->evaluate(Yz,s)=(None,t) ->Yl t ev 32=Yl s ev 32.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=YaY s(n2w(YMz exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->length_state s z ev rec).
{ intros z r Run Good;destruct(Ye1r exchange)as(Route&Look).
apply(YzY en z _ _ _(fun x=>length_state s x ev rec)r Route Look eq_refl M(fun x y=>YgBe s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(S:length_state s entry ev rec)by(exact(conj Live eq_refl)).
destruct exchange; [refine(Ye1W ev rec(fun x=>length_state s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)|refine(Ye1V ev rec(fun x=>length_state s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)];first[exact(fun x(w:length_state s x ev rec)=>proj1(proj1 w)) |exact(fun x y=>YgBe s x y ev rec) |exact(fun x y a b i j sp r=>YgBh s x y ev rec a b i j sp r Gap)|idtac].
all:exact(fun stmt x y fuel rr=>YgBf s x y ev rec stmt fuel rr Gap). }
exact(Yff3 s t ev rec _ Fetch M Fr Gap Action Call).
Qed.
Theorem YgBj {F}(s t:state 64 F)ev rec hp b:Yq0 b=true ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YaC s ev rec ->evaluate(Yz,s)=(None,t) ->Yl t ev 32=Yl s ev 32.
Proof.
intros Check Fetch M Fr Low Gap Hp Hi Live Run;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+exact(YgBi false s t ev rec Fetch M Fr Gap Live Run).
+exact(YgBi true s t ev rec Fetch M Fr Gap Live Run).
- apply orb_true_iff in Old as[Swap|Other].
+apply andb_true_iff in Swap as(L&H);apply N.leb_le in L,H.
refine(Yff3 s t ev rec _ Fetch M Fr Gap _ Run).
intros z r E Flow;exact(YgBg b(YaY s(n2w b))z ev rec r(conj L H)eq_refl M Fr Gap Live E Flow).
+apply orb_true_iff in Other as[Push|Static].
*apply andb_true_iff in Push as(L&H);apply N.leb_le in L,H.
refine(Yff3 s t ev rec _ Fetch M Fr Gap _ Run).
intros z r E Flow;set(en:=YaY s(n2w b))in*.
split;[exact(proj1(YdzT b en z ev rec hp r(conj L H)eq_refl M Fr Low Gap Hp Hi Live E Flow))|].
exact(Yff6 b en z ev rec hp r(conj L H)eq_refl M Fr Low Gap Hp Hi Live E Flow).
*exact(YgBc s t ev rec _ 3 Static Fetch M Fr Gap Live Run).
Qed.
End QbSZ.
Module QbSa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbQj QbSX QlR Qep Qgw QbSZ QcI QZ Ql9 Qe0 QbW Qem QaF Qcp FrameIterationWork Qa4 QbT Qam Qcm Qbq QaR QQ QaH Qbz Qbd Qac Qaz QJ Qab Qaj QGj QTm QY QN QG Qap Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Lemma YgBk(op:word 8):Yq0(w2n op)=false ->List.In(w2n op)YfT2.
Proof.
intros Bad;unfold YfT2;refine(YgBF N.of_nat(w2n op) (List.filter(fun i=>negb(Yq0(N.of_nat i)))YAT) (N.to_nat(w2n op)) (N2Nat.id _)_).
refine(YgBE(fun i=>negb(Yq0(N.of_nat i))) (N.to_nat(w2n op))YAT _ _);[exact(YgBC op)|].
now rewrite N2Nat.id,Bad.
Qed.
Definition YgBl {F}(s t:state 64 F)j:Prop:=YbH s t j \/exists pc(b:word 8)u,eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) /\ evaluate(Yz,Ybj(YaX s)pc)=(None,u) /\ Yj t=Yj u/\List.In(w2n b)YfT2.
Theorem YgBm {F}(start s t:state 64 F)j base credit:mapped s ->YbZ start s ->YZ s ->YDz s base credit ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some j -> (YgBl s t j ->YCo t base) ->YCo t base.
Proof.
intros M(ev&rec&tail&root&stack&Live&Nest&_) (hp&fp&sp& (Hp&_) &_&Hi&_)Meter Run Work Rest.
destruct(YlZ s t j(proj1 M)Run Work)as[Finish|(pc&u&b&cost&Pc&Fetch&Call&Grade&End&Cost)].
- exact(Rest(or_introl Finish)).
- destruct(Yq0(w2n b))eqn:Check.
2:{ apply Rest;right;exists pc,b,u;exact(conj Pc(conj Fetch(conj Call(conj End(YgBk b Check))))). }
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Live)as Low.
set(en:=Ybj(YaX s)pc)in*.
destruct(Ye1v en u ev rec hp(w2n b)Check Fetch M Fr Low Gap Hp Hi Live Call)as(Next&Keep).
destruct(proj1(YeB u t ev rec(f_equal(@Yx _)End)Next))as(Et&Rt&_).
destruct(proj1 Live)as(E&R&_).
refine(YgBb s t base credit ev rec Meter E R Gap _ Et Rt _).
+intros a W;rewrite(f_equal(@memory 64 F)End:memory t=memory u);exact(Keep a W).
+left;unfold Yl;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(YgBj en u ev rec hp(w2n b)Check Fetch M Fr Low Gap Hp Hi Live Call).
Qed.
Definition YgBn {F}(start head:state 64 F)cut:Prop:=forall x y,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut<clock y ->YbZ start x ->YZ x ->forall base credit,YDz x base credit ->credit<=30000002 -> (forall j,source_work YE YR(dec_clock x)=Some j ->YgBl(dec_clock x)y j ->YCo y base) /\YFZ x y credit.
Theorem YgBo {F}(start head:state 64 F)cut:mapped start ->reached QG.entry_call start driver head ->YgBn start head cut ->YgBN start head cut.
Proof.
intros M Root Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap.
destruct(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap)as(Other&Gas).
split;[|exact Gas].
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root(Ycl head x Prefix)))as Mx.
assert(Tick:YDz(dec_clock x)base credit).
{ destruct Meter as(G&ev&rec&E&C&Al&Ch&Kind).
split;[exact(YK9 x(dec_clock x)credit eq_refl eq_refl G)|].
exists ev,rec;split;[exact E|split;[exact C|split;[exact Al|split;[|exact Kind]]]].
exact(YdGo x(dec_clock x)base rec ev Ch(fun _ _=>eq_refl)). }
destruct(YaB YE YR(dec_clock x))as(j&W).
exact(YgBm start(dec_clock x)y j base credit Mx(Yg4r start x Bank)Arena Tick Run W(Other j W)).
Qed.
End QbSa.
Module QbSb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlF QJg QbD4 QLW QkL Qvt Q2D QlR QcI QOA QbEH QT5 QAk QxS Ql9 Qy2 Qex Qih Qcp FrameIterationWork Qa4 QbK QbT QbJ Qx2 Qx5 QbEL QbEF QaR QQ Qbz Qb6 Qbd Qaz QJ QgI QbEK QbEG Q4O QVQ QN QG Qap Qa3 QbEE QU3 Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.
  Theorem YgBp input ctxt s0 k s t e d n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YbZ start s ->YZ s ->reached QG.entry_call start Yb9 s ->mapped s ->YmD s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ys0(dec_clock s)t e ->YQP e ->YQ2 e=false ->YQF e=false ->YAo d s=Some n ->source_work YE YR(dec_clock s)=Some j -> ~YfSp(dec_clock s)t j ->exists depth,YcCJ depth t n=true.
Proof.
intros D start Bank Arena At M On Tick Run Event Need Push Immediate Input Work Outside.
assert(NC:~YbH(dec_clock s)t j)by(intro C;apply Outside;now left).
destruct(YfE9 _ _(YfzE start s Bank))as(ev&rec&tail&origin&stack&Live&Nest&Spill&_).
pose proof Live as((Es&Rs&_) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Iter:reached QG.entry_call start YR(dec_clock s)).
{ destruct On as(w&Guard&Pos);exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard Pos Tick)). }
assert(Obs:YdO(dec_clock s)t ev rec).
{ destruct(classic(YfSo(dec_clock s)))as[Fetch|Off].
{ destruct(YfSq input ctxt s0 k _ t ev rec j D Iter M Fr Gap Live Run Work Fetch)as[C|B];[contradiction|exact B]. }
assert(NoJumpRest:~YfJp(dec_clock s)t j)by(intro J;apply Outside;right;auto).
destruct(classic(YfDz(dec_clock s)t j))as[U0|U0].
- destruct(YfJq(dec_clock s)t ev rec j M Fr Gap Live Run Work U0);congruence.
- destruct(YfE0(dec_clock s)t ev rec j M Fr Gap Live Arena Run Work)as[Bad|Placed];[contradiction|exact Placed]. }
destruct Obs as(Next&Watch).
destruct Next as((Et&Rt&_) &_).
destruct(YDb(dec_clock s)t j Run Work)as[Finish|Ready];[contradiction|].
assert(Em:empty_word s)by exact(YeV input ctxt s0 k _ _ s(strlit "evm_empty")D At ltac:(cbn;auto)).
assert(Pay:Y3E(dec_clock s)t ev rec e=true).
{ destruct e as[q|b q|b q h].
- exfalso;apply NC;exact(YCr(dec_clock s)t j q(proj1 M)Run Work Event).
- destruct(classic(In(w2n b)YfSn))as[Member|No].
{ unfold Y3E;apply orb_true_iff;left;apply N.ltb_lt;destruct Member as[Byte|[Byte|Member]].
- pose proof(YfSW input ctxt s0 k b q _ t j ev rec D Iter Run Work NC(eq_sym Byte)Fr(proj1 Live)Event);lia.
- pose proof(YfKo input ctxt s0 k b q _ t j ev rec D Iter Run Work NC(eq_sym Byte)Fr(proj1 Live)Event);lia.
- pose proof(YfKk input ctxt s0 k b q _ t j ev rec D Iter Run Work NC Member Fr(proj1 Live)Event);lia. }
assert(NoJumpRest:~YfJp(dec_clock s)t j).
{ intro J;apply Outside;right;split;[exact J|];intros(p&byte&P0&B0&Yes);apply No.
destruct Event as(pc&z&rv&Pc&B&_);rewrite(YgW(dec_clock s)pc p b byte Pc P0 B B0);exact Yes. }
destruct(classic(YfDz(dec_clock s)t j))as[Unplaced|H].
{ destruct(YfTW _ _ _ _ _ Event Unplaced NoJumpRest)as[B|B];unfold Y3E;apply orb_true_iff;left;apply N.ltb_lt;first[pose proof(YfTQ false(dec_clock s)t b q ev rec B M Fr(proj1 Live)Event)as PayJump;lia|pose proof(YfTQ true(dec_clock s)t b q ev rec B M Fr(proj1 Live)Event)as PayJump;lia]. }
destruct(classic(144<=w2n b<=159))as[Range|OtherByte].
+pose proof(YfT1(dec_clock s)t b q ev Range M Fr Es(proj2(proj2(proj2(proj1 Live))))Event)as Debit.
unfold Y3E;apply orb_true_iff;left;apply N.ltb_lt;lia.
+pose proof(YfT7(dec_clock s)t b q j Event Need Push Immediate H)as Member.
pose proof(YfT9 _ Member OtherByte)as Unpaid.
destruct(YfTA(w2n b))eqn:Test.
*assert(InList:In(w2n b)YfTB)by(apply filter_In;split;[exact Unpaid|exact Test]).
unfold Y3E;apply orb_true_iff;left;apply N.ltb_lt;exact(YfTK(dec_clock s)t b q ev rec InList M Fr(proj1 Live)Event).
*unfold YfTA in Test;rewrite n2w_w2n in Test;destruct(YfK2 2 b)as[fee|]eqn:Q;[|discriminate Test].
apply N.eqb_neq in Test;pose proof(YfK7 2 b q fee(dec_clock s)t ev rec Q M Fr(proj1 Live)Event)as Debit.
unfold Y3E;apply orb_true_iff;left;apply N.ltb_lt;lia.
- destruct(YfSw(dec_clock s)t(opcode_failed b q h)j ev rec M Em Fr Gap Et Rt Run Work Event NC)as[Keep|Burn].
+exfalso;destruct Event as(pc&z&ex&Pc&Fetch&_);destruct Keep as(p&u&P0&Raise).
rewrite Pc in P0;injection P0 as<-;pose proof(YfSz(Ybj(YaX(dec_clock s))pc)_ b(proj1 M)Raise)as Revert.
apply Outside;right;split.
*right;exists pc,b;split;[exact Pc|split;[exact Fetch|]];rewrite Revert;repeat split;discriminate||reflexivity.
*intros(p&byte&Pc0&B0&Yes);rewrite<-(YgW(dec_clock s)pc p b byte Pc Pc0 Fetch B0),Revert in Yes;cbn in Yes;intuition discriminate.
+unfold Y3E;apply orb_true_iff;right;apply andb_true_iff;split;[apply N.leb_le;rewrite Burn;lia|reflexivity]. }
pose proof(YfTV(dec_clock s)t ev rec e(Ready ev rec Es Rs)Rt Event Pay)as Drop.
exact(YfTT(dec_clock s)t ev rec tail origin stack d n Nest(conj Es(conj Rs Spill))Et Rt Watch Drop Input).
Qed.
Theorem YgBq input ctxt s0 k s t n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YbZ start s ->YZ s ->reached QG.entry_call start Yb9 s ->mapped s ->Yan Yar s=true ->evaluate(YR,dec_clock s)=(None,t) ->Ye5 s n ->source_work YE YR(dec_clock s)=Some j -> ~YfSp(dec_clock s)t j ->YFZ s t n.
Proof.
intros D start Bank Arena At M On Run Pot Work Outside e Event Need Push Imm.
destruct(Yfe s On)as(w&G&Pos&Tick).
destruct(proj1(Y0t _ _)Pot)as(d&Read).
destruct(YgBp input ctxt s0 k s t e d n j D Bank Arena At M(ex_intro _ w(conj G Pos))Tick Run Event Need Push Imm Read Work Outside)as(depth&Check).
unfold YcCJ in Check;destruct(YAo depth t)as[m|]eqn:R;[|discriminate].
exists m;split;[apply Y0t;exists depth;exact R|apply N.ltb_lt in Check;lia].
Qed.
End QbSb.
Module QbSc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlF QkL Qvt Q2D QlR QcI QbQC QAk Ql9 QbW Qy2 QaF Qex Qcp FrameIterationWork Qa4 QbK Qao QbT Qam QbJ QaR QQ QRw QGv Qbz Qbd Qaz QED QFi QJ QgI Q4O QVQ QN QG Qap Qa3 Qf3 QkE Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.
Theorem YgBr input ctxt s0 k(byte:word 8) (ready:state 64 HostMemory.HostMemory->Prop)s t n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n byte<>253 -> (forall s,ready s ->exists pc,eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w byte))) -> (forall s t ev rec j,mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some j -> ~YbH s t j ->YZ s ->ready s ->YdO s t ev rec) -> (forall s t(b:word 8)price ev rec,w2n b=w2n byte ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->YZ s ->ready s ->Ys0 s t(opcode_returned b price) ->spendable t ev<spendable s ev) ->YbZ start s ->YZ s ->reached QG.entry_call start Yb9 s ->mapped s ->Yan Yar s=true ->evaluate(YR,dec_clock s)=(None,t) ->Ye5 s n ->source_work YE YR(dec_clock s)=Some j -> ~YbH(dec_clock s)t j ->ready(dec_clock s) ->YFZ s t n.
Proof.
intros D start NotRevert FetchHead Observe Charge Bank Arena At M On Run Pot Work NC Mem e Event Need Push Imm.
destruct(proj1(Y0t _ _)Pot)as(d&Input).
destruct(YfE9 _ _(YfzE start s Bank))as(ev&rec&tail&origin&stack&Live&Nest&Spill&_).
pose proof Live as((Es&Rs&_) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Observe(dec_clock s)t ev rec j M Fr Gap Live Run Work NC Arena Mem)as(Next&Watch).
destruct Next as((Et&Rt&_) &_).
destruct(YDb(dec_clock s)t j Run Work)as[Finish|Ready];[contradiction|].
destruct(FetchHead _ Mem)as(addr&Pc0&B0).
assert(Em:empty_word s)by exact(YeV input ctxt s0 k _ _ s(strlit "evm_empty")D At ltac:(cbn;auto)).
assert(Pay:Y3E(dec_clock s)t ev rec e=true).
{ destruct e as[q|b q|b q h].
- exfalso;apply NC;exact(YCr(dec_clock s)t j q(proj1 M)Run Work Event).
- pose proof Event as(pc&z&rv&Pc&Fetch&_).
assert(Byte:w2n b=w2n byte)by exact(YgW(dec_clock s)pc addr b byte Pc Pc0 Fetch B0).
pose proof(Charge(dec_clock s)t b q ev rec Byte M Fr Gap Live Arena Mem Event)as Debit.
unfold Y3E;apply orb_true_iff;left;apply N.ltb_lt;lia.
- destruct(YfSw(dec_clock s)t(opcode_failed b q h)j ev rec M Em Fr Gap Et Rt Run Work Event NC)as[Keep|Burn].
+exfalso;destruct Event as(pc&z&ex&Pc&Fetch&_);destruct Keep as(p&u&P0&Raise).
rewrite Pc in P0;injection P0 as<-;pose proof(YfSz(Ybj(YaX(dec_clock s))pc)_ b(proj1 M)Raise)as Revert.
pose proof(YgW(dec_clock s)pc addr b byte Pc Pc0 Fetch B0)as Byte;lia.
+unfold Y3E;apply orb_true_iff;right;apply andb_true_iff;split;[apply N.leb_le;rewrite Burn;lia|reflexivity]. }
pose proof(YfTV(dec_clock s)t ev rec e(Ready ev rec Es Rs)Rt Event Pay)as Drop.
destruct(YfTT(dec_clock s)t ev rec tail origin stack d n Nest(conj Es(conj Rs Spill))Et Rt Watch Drop Input)as(depth&Check).
unfold YcCJ in Check;destruct(YAo depth t)as[m|]eqn:R;[|discriminate].
exists m;split;[apply Y0t;exists depth;exact R|apply N.ltb_lt in Check;lia].
Qed.
Lemma YgBs input ctxt s0 k s t n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YbZ start s ->YZ s ->reached QG.entry_call start Yb9 s ->mapped s ->Yan Yar s=true ->evaluate(YR,dec_clock s)=(None,t) ->Ye5 s n ->source_work YE YR(dec_clock s)=Some j -> ~YbH(dec_clock s)t j ->YfSs(dec_clock s) ->YFZ s t n.
Proof.
intros D start;apply(YgBr input ctxt s0 k(n2w 81)YfSs s t n j D ltac:(discriminate) (fun s Ready=>proj1 Ready) (@YfSt HostMemory.HostMemory)).
intros a z b price ev rec Byte M Fr Gap Live Arena Ready Event.
destruct Ready as(_&Buf);pose proof(YfLG a z b price ev rec Byte M Fr(proj1 Live)(Buf ev(proj1(proj1 Live)))Arena Event);lia.
Qed.
Lemma YgBt wide input ctxt s0 k s t n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YbZ start s ->YZ s ->reached QG.entry_call start Yb9 s ->mapped s ->Yan Yar s=true ->evaluate(YR,dec_clock s)=(None,t) ->Ye5 s n ->source_work YE YR(dec_clock s)=Some j -> ~YbH(dec_clock s)t j ->YfTd wide(dec_clock s) ->YFZ s t n.
Proof.
intros D start;apply(YgBr input ctxt s0 k(n2w(Y8n wide)) (YfTd wide)s t n j D ltac:(destruct wide;discriminate) (fun s Ready=>ltac:(destruct wide;exact(proj1 Ready))) (@YfTi HostMemory.HostMemory wide)).
intros a z b price ev rec Byte M Fr Gap Live Arena(_&Ready)Event.
destruct(Ready ev(proj1(proj1 Live)))as(Buf&Check).
destruct(Ye2V a ev rec Fr(proj1 Live)Buf Check)as(cur&gas&Len&Gas&Cap&Align&Roof).
assert(ByteEq:w2n b=Y8n wide)by(destruct wide;exact Byte).
pose proof(Yg2W wide a z b price ev rec cur gas ByteEq M Fr Gap(conj(conj Live(fun _ _=>eq_refl))(conj Buf Arena))Len Gas Cap Align Roof Event);lia.
Qed.
End QbSc.
Module QbSd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QLW QbSa QlR QbSb QbSc Qep QcI QaF Qcp FrameIterationWork Qa4 QbT QuV Qam QaG QbE Qcm Qbq QaR QQ QaH QGv Qbd Qac Qaz QED QJ QY QN QG Qap Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Definition YgBu:=List.filter(fun v=>negb((v=?82)||(v=?83)))Yg4W.
Lemma YgBv:YgBu= [32;49;55;57;59;60;62;63;71;84;85;93;94;160;161;162;163;164;240;241;242;243;244;245;250;253;255].
Proof. unfold YgBu;rewrite funded_residual_bytes_checked;reflexivity. Qed.
Definition YgBw {F}(s t:state 64 F)j:Prop:=YbH s t j \/exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) /\ List.In(w2n b)YgBu.
Lemma YgBx input ctxt s0 k s t base n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YbZ start s ->YZ s ->reached QG.entry_call start Yb9 s ->mapped s ->Yan Yar s=true ->evaluate(YR,dec_clock s)=(None,t) ->YDz s base n ->n<=30000002 ->source_work YE YR(dec_clock s)=Some j -> (YgBw(dec_clock s)t j ->YFZ s t n) ->YFZ s t n.
Proof.
intros D start Bank Arena At M On Run Live Limit Work Rest.
destruct(classical_dec(YbH(dec_clock s)t j))as[Done|NC];[exact(Rest(or_introl Done))|].
destruct(classical_dec(YfSp(dec_clock s)t j))as[Other|Known].
2:{ exact(YgBq input ctxt s0 k s t n j D Bank Arena At M On Run(proj1 Live)Work Known). }
assert(Buf:forall ev,YF(dec_clock s)ev ->Yae(dec_clock s)ev).
{ intros ev E;destruct Bank as(e&rec&tail&root&stack& ((A&_) &_) &_&_&_&_&B&_).
change(YF s ev)in E;unfold YF in E,A;rewrite A in E;injection E as<-;exact B. }
destruct(classical_dec(YfSr(dec_clock s)))as[ReadyLoad|No].
{ exact(YgBs input ctxt s0 k s t n j D Bank Arena At M On Run(proj1 Live)Work NC(conj ReadyLoad Buf)). }
destruct(Yg4Z(dec_clock s)t j(conj Other(or_intror No)))as[Done|(pc&b&Pc&Fetch&Member)];[contradiction|].
assert(Store:forall wide,w2n b=Y8n wide ->YFZ s t n).
{ intros wide Eq;refine(YgBt wide input ctxt s0 k s t n j D Bank Arena At M On Run(proj1 Live)Work NC _).
split;[exists pc;split;[exact Pc|rewrite<-Eq;exact Fetch]|].
intros ev E;split;[exact(Buf ev E)|].
exact(proj1(proj2(YrF s(dec_clock s) (ex_intro _ base(ex_intro _ n(conj Live Limit)))eq_refl))ev E). }
destruct(w2n b=?82)eqn:Wide;[apply N.eqb_eq in Wide;exact(Store true Wide)|].
destruct(w2n b=?83)eqn:Byte;[apply N.eqb_eq in Byte;exact(Store false Byte)|].
apply Rest;right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
apply List.filter_In;split;[exact Member|now rewrite Wide,Byte].
Qed.
Definition YgBy {F}(start head:state 64 F)cut:Prop:=forall x y,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut<clock y ->YbZ start x ->YZ x ->forall base credit,YDz x base credit ->credit<=30000002 -> (forall j,source_work YE YR(dec_clock x)=Some j ->YgBl(dec_clock x)y j ->YCo y base) /\ (forall j,source_work YE YR(dec_clock x)=Some j ->YgBw(dec_clock x)y j ->YFZ x y credit).
Theorem YgBz input ctxt s0 k head cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head ->YgBy start head cut ->YgBN start head cut.
Proof.
intros D start M Root Steps;apply(YgBo start head cut M Root).
intros x y Prefix On Run Next Time Bank Arena base credit Meter Cap.
destruct(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap)as(Al&Gas).
split;[exact Al|].
pose proof(reached_trans _ _ _ _ _ _ Root(Ycl head x Prefix))as At.
destruct(YaB YE YR(dec_clock x))as(j&W).
exact(YgBx input ctxt s0 k x y base credit j D Bank Arena At(path_mapped _ _ _ _ M At)On Run Meter Cap W(Gas j W)).
Qed.
End QbSd.
Module QpW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ Qab Qaj QbSa QlR Qep QcI QaF Qcp FrameIterationWork Qa4 QbT Qam Qcm Qbq QaR QQ QaH Qbd Qac Qaz QJ QY QN QG Qap Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Import Qhn QbSd QbRr QbW QlQ QbT Qb6 QbSX Qbz QTm Qad.
Definition YgC0:=List.filter(fun v=>negb(existsb(N.eqb v)YgBV))YfT2.
Lemma YgC1:YgC0= [32;49;55;57;59;60;62;63;71;81;82;83;84;85;93;94;160;161;162;163;164;240;241;242;243;244;245;250;253;255].
Proof. unfold YgC0;rewrite remaining_bank_bytes_checked;reflexivity. Qed.
Definition YgC2 {F}(s t:state 64 F)j:Prop:=YbH s t j \/exists pc(b:word 8)u,eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) /\ evaluate(Yz,Ybj(YaX s)pc)=(None,u) /\ Yj t=Yj u/\List.In(w2n b)YgC0.
Lemma YgC3 {F}(s:state 64 F)bs tx msg fence first:Yg95 s bs tx msg fence first ->YgBW s.
Proof.
intros(P& (hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_) &_).
exists bs;split;[exact Bs|change(w2n Yy)with scratchStart in Hi;lia].
Qed.
Lemma YgC4 input ctxt s0 k s t base n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YbZ start s ->YgBW s ->reached QG.entry_call start Yb9 s ->Yan Yar s=true ->evaluate(YR,dec_clock s)=(None,t) ->YDz s base n ->source_work YE YR(dec_clock s)=Some j -> (YgC2(dec_clock s)t j ->YCo t base) ->YgBl(dec_clock s)t j ->YCo t base.
Proof.
intros D start M Bank Block At On Run Meter Work Rest Pending.
destruct(classical_dec(YbH(dec_clock s)t j))as[Done|NC];[exact(Rest(or_introl Done))|].
destruct Pending as[Done|(pc&b&u&Pc&Fetch&Call&End&Byte)];[contradiction|].
destruct(existsb(N.eqb(w2n b))YgBV)eqn:Test.
2:{ apply Rest;right;exists pc,b,u;split;[exact Pc|split;[exact Fetch|split;[exact Call|split;[exact End|]]]].
apply filter_In;split;[exact Byte|now rewrite Test]. }
apply existsb_exists in Test as(v&In&Eq);apply N.eqb_eq in Eq;subst v.
destruct(Yfe s On)as(w&G&Pos&Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YR(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(Ykn _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct Bank as(ev&rec&tail&root&stack&Live&Nest&_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
set(en:=Ybj(YaX(dec_clock s))pc)in*.
destruct(YgBX input ctxt s0 k en u ev rec(w2n b)D M Caller Fetch In Block Fr Gap Live Call)as((Next&Keep) &Len).
destruct(proj1(YeB u t ev rec(f_equal(@Yx _)End)Next))as(Et&Rt&_).
destruct(proj1 Live)as(E&R&_).
refine(YgBb s t base n ev rec Meter E R Gap _ Et Rt _).
- intros a W;rewrite(f_equal(@memory 64 _)End:memory t=memory u);exact(Keep a W).
- left;unfold Yl;rewrite(f_equal(@memory 64 _)End:memory t=memory u);exact Len.
Qed.
Definition YgC5 {F}(start head:state 64 F)cut:Prop:=forall x y,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut<clock y ->YbZ start x ->YZ x ->forall base credit,YDz x base credit ->credit<=30000002 -> (forall j,source_work YE YR(dec_clock x)=Some j ->YgC2(dec_clock x)y j ->YCo y base) /\ (forall j,source_work YE YR(dec_clock x)=Some j ->YgBw(dec_clock x)y j ->YFZ x y credit).
Theorem YgC6 input ctxt s0 k head cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->YgBW x) ->YgC5 start head cut ->YgBN start head cut.
Proof.
intros D start M Root Block Steps;apply(YgBz input ctxt s0 k head cut D M Root).
intros x y Prefix On Run Next Time Bank Arena base credit Meter Cap.
destruct(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap)as(Al&Gas).
split;[|exact Gas].
pose proof(reached_trans _ _ _ _ _ _ Root(Ycl head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
intros j W;exact(YgC4 input ctxt s0 k x y base credit j D M Bank(Block x Prefix On ltac:(lia))At On Run Meter W(Al j W)).
Qed.
End QpW.
Module QbSe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qaj QlR Qep QcI QaF FrameIterationWork Qa4 QbT QaG QbE Qcm Qbq QaR QQ QaH QGv Qbd Qac Qaz QJ QY QN QG Qap Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Import Qhn QbSd QbW QbT QbSX Qbz Ql9 QaG QpW QzC QWg QGv QkE Qem Qgz Qao.
Lemma YgC7 v:List.In v YgC0 ->v=81 \/v=82 \/v=83 \/List.In v YgBu.
Proof.
rewrite YgC1,YgBv.
intros I;repeat destruct I as[<-|I];try contradiction;cbn[List.In];repeat(first[left;reflexivity|right]).
Qed.
Lemma YgC8 {F}(s t:state 64 F)ev rec b:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Yae s ev ->YZ s ->YMh(memory s)ev=true ->eval s Yaq=Some(ValWord(n2w b)) ->(b=81 \/b=82 \/b=83) ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec/\YdK t ev.
Proof.
intros M Fr Gap(Live&L)Buf Arena Check Fetch Byte Run.
destruct(Ye2V s ev rec Fr(proj1 Live)Buf Check)as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct Byte as[->|[->| ->]].
- split;[exact(YfLc s t ev rec Fetch M Fr Gap Live Buf Arena Run)|].
exact(proj2(YffA s t ev rec Fetch M Fr Gap Buf Arena(conj Live L)Run)).
- split;[exact(proj1(YfMj true s t ev rec cur gas Fetch M Fr Gap Live Buf Arena Len Gas Cap Align Roof Run))|].
exact(proj2(YffE s t ev rec cur gas Fetch M Fr Gap Buf Arena Len Gas Cap Align Roof(conj Live L)Run)).
- split;[exact(proj1(YfMj false s t ev rec cur gas Fetch M Fr Gap Live Buf Arena Len Gas Cap Align Roof Run))|].
exact(proj2(YffC s t ev rec cur gas Fetch M Fr Gap Buf Arena Len Gas Cap Align Roof(conj Live L)Run)).
Qed.
Local Opaque YgBu YgC0.
Lemma YgC9 {F}(start s t:state 64 F)base credit j:mapped s ->YbZ start s ->YZ s ->YDz s base credit ->credit<=30000002 -> (YgBw(dec_clock s)t j ->YCo t base) ->YgC2(dec_clock s)t j ->YCo t base.
Proof.
intros M(ev&rec&tail&root&stack&Live&Nest&_&_&_&Buf&_)Arena Meter Limit Rest[Done|(pc&b&u&Pc&Fetch&Call&End&Byte)];[exact(Rest(or_introl Done))|].
assert(Memory:w2n b=81 \/w2n b=82 \/w2n b=83 \/List.In(w2n b)YgBu)by exact(YgC7 _ Byte).
destruct(classical_dec(List.In(w2n b)YgBu))as[In|Off].
{ apply Rest;right;exists pc,b;exact(conj Pc(conj Fetch In)). }
assert(Three:w2n b=81 \/w2n b=82 \/w2n b=83)by(destruct Memory as[A|[A|[A|A]]];[left;exact A|right;left;exact A|right;right;exact A|exfalso;exact(Off A)]).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:YdK s ev).
{ destruct Meter as(_&e&r&A&_&L&_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
pose proof(proj1(proj2(YrF s s(ex_intro _ base(ex_intro _ credit(conj Meter Limit)))eq_refl))ev E)as Check.
set(en:=Ybj(YaX(dec_clock s))pc)in*.
destruct(YgC8 en u ev rec(w2n b)M Fr Gap(conj Live Aligned)Buf Arena Check Fetch Three Call)as((Next&Keep) &Len).
destruct(proj1(YeB u t ev rec(f_equal(@Yx _)End)Next))as(Et&Rt&_).
refine(YgBb s t base credit ev rec Meter E R Gap _ Et Rt _).
- intros a W;rewrite(f_equal(@memory 64 _)End:memory t=memory u);exact(Keep a W).
- right;exact(YsK u t ev Len(f_equal(fun st:state 64 F=>memory st(ev+n2w 32)%w)End)).
Qed.
Definition YgCA {F}(start head:state 64 F)cut:Prop:=forall x y,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut<clock y ->YbZ start x ->YZ x ->forall base credit,YDz x base credit ->credit<=30000002 ->forall j,source_work YE YR(dec_clock x)=Some j ->YgBw(dec_clock x)y j ->YCo y base/\YFZ x y credit.
Theorem YgCB input ctxt s0 k head cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->YgBW x) ->YgCA start head cut ->YgBN start head cut.
Proof.
intros D start M Root Block Steps;apply(YgC6 input ctxt s0 k head cut D M Root Block).
intros x y Prefix On Run Next Time Bank Arena base credit Meter Cap.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap)as Both.
pose proof(reached_trans _ _ _ _ _ _ Root(Ycl head x Prefix))as At.
split.
- intros j W;exact(YgC9 start x y base credit j(path_mapped _ _ _ _ M At)Bank Arena Meter Cap(fun P=>proj1(Both j W P))).
- intros j W P;exact(proj2(Both j W P)).
Qed.
End QbSe.
