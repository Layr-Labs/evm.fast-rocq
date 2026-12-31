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
Module QbRB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QbR9 QcW QJ QT QN QcK Qa2 QhF QaG Qam QaH QQ QG Qac Qbs Qae Qao Qad Qavt Qbm QaU QbK Qw8 ProtectedGlobal QU.
Open Scope N_scope.
Definition Yg63:=match Yi8 with|Seq(If _(Dec _ _ _(Seq _(Dec _ _ _(Seq(panLang.Call(Some(None,Some(_,(_,h))))_ _)_))))_)_=>h|_=>panLang.Skip end.
Definition Yg64:=map strlit["create_finish";"state_restore";"refill_frame_state_gas";"frame_halt"].
Definition Yg65:=check_name(strlit "ev")(check_name(strlit "ev")(YGl(strlit "ev"))(strlit "ceil32"))(strlit "words_of").
Example deposit_keeps_ev:forallb(fun f=>call_global_check(strlit "ev")(enabled Yg65)(Yoy f))Yg64=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg66 {F}(s t:state 64 F)f args p ls rt child r:code s=Yi ->List.In f Yg64 ->QJ.entry_call s f args p ls rt ->YE s child ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->YE t child.
Proof.
intros C Member Enter Active Run;pose proof deposit_keeps_ev as Check;rewrite forallb_forall in Check.
pose proof(YEJ s f args p ls rt C Enter)as Eq.
unfold YE;rewrite(YbP _ _(@YbA7 F _ _ _(@YbA7 F _ _ _(YnB _)))p ltac:(rewrite Eq;apply Check;exact Member) (set_locals ls(dec_clock s))t r C Run);exact Active.
Qed.
Definition Yg67:=panLang.Store(YfK(strlit "ev")120)(Var Global(strlit "evm_empty")).
Definition Yg68:=panLang.Store(YfK(strlit "ev")128)(Const(n2w 0)).
Definition Yuo f args:prog 64:=panLang.Call(Some(None,None))f args.
Example deposit_handler_shape:Yg63=Seq(Yuo(strlit "state_restore")[Var Local(strlit "snapshot")]) (Seq(Yuo(strlit "refill_frame_state_gas")[])(Seq(Yuo(strlit "frame_halt")[Var Local(strlit "err")]) (Seq Yg67 Yg68))).
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma Yg69 {F}(s t:state 64 F)q frame h r:mapped s ->YE s frame ->YH frame ->Yil s(strlit "evm_empty") ->Yn s h ->alignment.aligned 3 h ->w2n h<=w2n Yy -> (q=Yg67 \/q=Yg68) ->evaluate(q,s)=(r,t) ->YaZ r ->table_heap_frame s t h h/\globals t=globals s.
Proof.
intros M Child Fr(empty&Empty)Hp Al Max Kind E Flow.
assert(Norm:r=None).
{ destruct r as[res|];[|reflexivity];destruct res;cbn in Flow;try contradiction;destruct Kind as[->| ->];unfold Yg67,Yg68 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;discriminate E. }
subst r;assert(Store:exists off val w,off<=200/\q=panLang.Store(YfK(strlit "ev")off)val/\eval s val=Some(ValWord w)).
{ destruct Kind as[->| ->];[exists 120, (Var Global(strlit "evm_empty")),empty|exists 128,(Const(n2w 0)),(n2w 0)];repeat split;try lia;assumption. }
destruct Store as(off&val&w&Bound& -> &Read).
destruct(YeSp s t _ _ E)as(_&G&_);split;[|exact G].
destruct(YbS s t _ _ _ _(YdJ s _ frame off Child)Read E)as(_&_&Keep).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);constructor;try assumption.
- unfold Yn;now rewrite G.
- exact(conj(N.le_refl _)Max).
- now rewrite G.
- now rewrite G.
- intros a A;apply Keep;apply(heap_away_child frame a Fr);[change(w2n Yy)with scratchStart in Max;lia|exact Bound].
Qed.
Import QSO QbD Qdu Qaj Qab Qaq QFR.
Definition YEj:=panLang.Call(Some(None,Some(strlit "EvmErr",(strlit "err",Yg63)))) (strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")].
Import QbRA.
Section Catch.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(child message:word 64).
Let live(s:state 64 F):=P s/\YE s child.
Hypotheses(M:mapped start)(Fr:YH child)(Empty:Yil start(strlit "evm_empty")).
Hypothesis same:forall s t,Yl t=Yl s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis heap:forall s,P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t.
Hypothesis calls:forall q f args,(f=strlit "create_finish" \/f=strlit "state_restore") ->YN q f args ->forall s p ls rt r z,reached root start q s ->P s ->YE s child -> (f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\Ya s(strlit "msg")message) ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->P z.
Lemma Yg6A q f args:List.In f Yg64 ->YN q f args ->forall s p ls rt r z,reached root start q s ->live s -> (f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\Ya s(strlit "msg")message) ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->live z.
Proof.
intros Member Here s p ls rt r z At(Ps&Act)Named Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[|exact(Yg66 s z f args p ls rt child r(proj1 Ms)Member Enter Act Run)].
destruct(decide(f=strlit "create_finish" \/f=strlit "state_restore"))as[Exp|Other].
- exact(calls q f args Exp Here s p ls rt r z At Ps Act Named Enter Run Flow).
- assert(Helper:Yg60 f).
{ unfold Yg60;cbn in Member;intuition congruence. }
destruct(heap s Ps)as(h&Hp&Al&Max).
destruct(Yg61 s z f args p ls rt child r Ms Helper Enter Fr Act Run Flow h Hp Max Al)as(H&A&I).
exact(transfer(set_locals ls(dec_clock s))z h Ms H A I(same s(set_locals ls(dec_clock s))eq_refl Ps)).
Qed.
Lemma Yg6B f args:f<>strlit "create_finish" ->List.In f Yg64 ->Yea root start live(Yuo f args).
Proof.
intros NotFinish Member;refine(Y1B root start live(fun _=>false)(fun g=>bool_decide(g=f))_ M _ _ _ _).
- intros s t Ms E D B(Ps&A);split;[exact(move s t Ms E D B Ps)|unfold YE;now rewrite(f_equal snd E:globals t=globals s)].
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;intros s p ls rt r z At Live Enter E Flow;exact(Yg6A q f es Member Here s p ls rt r z At Live ltac:(contradiction)Enter E Flow).
- cbn[Yuo Ye9 local_destination];apply bool_decide_spec;reflexivity.
Qed.
Lemma Yg6C q:(q=Yg67 \/q=Yg68) ->Yea root start live q.
Proof.
intros Kind s r t At(Ps&Ev)E Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(heap s Ps)as(h&H&A&Max).
destruct(Yg69 s t q child h r Ms Ev Fr(YrK _ _ _ _ _ At Empty)H A Max Kind E Flow)as(Fm&G).
split;[apply(transfer s t h Ms Fm);[now rewrite G|now rewrite G|exact Ps]|unfold YE;now rewrite G].
Qed.
Theorem Yg6D:forall s r t,reached root start YEj s ->live s ->Ya s(strlit "msg")message ->evaluate(YEj,s)=(r,t) ->YaZ r ->live t.
Proof.
assert(SameLive:forall s t,Yl t=Yl s ->live s ->live t).
{ intros s t E(Ps&A);split;[exact(same s t E Ps)|].
change(YE(Yl t)child);rewrite E;exact A. }
unfold YEj;apply(Yg62 root start live SameLive(fun s=>Ya s(strlit "msg")message)).
- reflexivity.
- intros s p ls rt r z At Live Named Enter E Flow.
refine(Yg6A YEj(strlit "create_finish") [Var Local(strlit "msg");Var Local(strlit "child")] (or_introl eq_refl) (conj eq_refl eq_refl)s p ls rt r z At Live _ Enter E Flow);intro;auto.
- rewrite deposit_handler_shape;repeat apply YbMc.
+apply Yg6B;[discriminate|cbn;tauto].
+apply Yg6B;[discriminate|cbn;tauto].
+apply Yg6B;[discriminate|cbn;tauto].
+apply Yg6C;now left.
+apply Yg6C;now right.
Qed.
End Catch.
End QbRB.
Module QbRC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qfx QaI QJ Qa5 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbr QaX Qcw Qeg.
Import Qcd QTh ProtectedGlobal Qa2.
Definition Yg6E:=List.map strlit["charge_state_gas";"charge_gas";"add_sat"].
Definition Yg6F:list N:=[64;72;184;192].
Example deposit_helpers_checked:forallb(YbNu(Ydx Yg6E)Yg6F)Yg6E=true/\ forallb(preserves_key(strlit "ev")4)Yg6E=true.
Proof. vm_compute;split;reflexivity. Qed.
End QbRC.
Module QbRD.
Import QbR7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaG Qao Qad Qbs Qae QJ QQ QN QT QFK Qvy.
Import QbR8 QbRB QQq Qaj QbRC Qac Qcd ProtectedGlobal QcK.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import Qbl QBh QyW Qa1 QaMy Qbj Q88 QU Qaz QrP.
Import extra.
Local Opaque evaluate Yi.
Section Return.
Context {F:Type}(P:state 64 F->Prop)(child:word 64).
Hypothesis Fr:YH child.
Hypothesis Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yn x hp/\aligned 3 hp/\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp,mapped x ->table_heap_frame x y hp hp ->FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->P x ->P y.
Local Lemma Yg6G(s t:state 64 F)f args:mapped s ->YE s child ->YpT f=true ->evaluate(panLang.Call(Some(None,None))f args,s)=(None,t) ->P s ->P t/\YE t child.
Proof.
intros M A Fee Run Ps;destruct(Ydi s t None f args Run)as(b&ls&rt&v&z&Enter&E&Last&_).
set(en:=set_locals ls(dec_clock s))in*;destruct(Heap s Ps)as(h&Ptr&Al&Max).
destruct(Yg5z s z f args b ls rt _ child h M A Fr Fee Enter E Ptr Al Max)as(H&Ac&Ix).
pose proof(Transfer en z h M H Ac Ix(Move s en M eq_refl eq_refl eq_refl Ps))as Pz.
split.
- apply(Move z t(YI _ _ _ _ E M));[exact(f_equal(@Yx F)Last)|exact(f_equal(@memaddrs _ _)Last)|exact(f_equal(@be _ _)Last)|exact Pz].
- destruct Enter as(vs&_&L&_);rewrite(proj1 M)in L.
assert(Member:Ydx Yg6E f=true)by(apply orb_true_iff in Fee as[V|V];apply bool_decide_spec in V;subst f;reflexivity).
unfold YE;rewrite(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Last:FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals z)(strlit "ev")).
rewrite(YzP _ _(proj2 deposit_helpers_checked)f Member vs b ls rt L en z _(proj1 M)E);exact A.
Qed.
Theorem Yg6H(s t:state 64 F)ret:mapped s ->YE s child ->P s ->evaluate(body,s)=(Some(panSem.Return ret),t) ->exists n c last,reached body s YEI c/\Ya c(strlit "n")n/\w2n n<=65536/\ FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\YE c child/\P c/\evaluate(YEI,c)=(Some(panSem.Return ret),last) /\ (P last ->P t).
Proof.
intros M A Ps Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v0&z0&Read0&_).
destruct(YcPF s 120 v0 Read0)as(kid&Kid).
destruct(Yg5y s t kid ret Kid Run)as(n&x&u&_&Message&Size&Nx&Cx&Dx&Same&End&Site&Tail).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Move s x M Same Dx(Qbj.reached_byte_order _ _ _ _ Site)Ps)as Px.
unfold YcQv in Tail;cbn[Yh guestFn_create_finish panLang.body]in Tail.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs&p&ls&rt&val&z&last&Args&Look&_&Words&At&Fees& ->).
lazymatch type of Fees with evaluate(_,?st)=_=>set(a:=st)in Fees,At end.
rewrite(proj1 Mx)in Look.
pose proof(YbSs(strlit "words_of")eq_refl _ _ _ _ Look(set_locals ls(dec_clock x))z _(proj1 Mx)Words)as Read.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(evaluate_invariants _ _ _ _ Words)as(D&_&B&_).
assert(Pa:P a)by(exact(Move x a Mx Read D B Px)).
assert(Aa:YE a child)by(unfold YE;change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord child));rewrite(f_equal snd Read:globals z=globals x),(f_equal snd Same:globals x=globals s);exact A).
assert(Na:Ya a(strlit "n")n)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx).
lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>destruct(YdE q rest a _ _(Ync q eq_refl)Fees)as(b&Reg&Fees')end.
lazymatch type of Fees' with evaluate(Seq ?q ?rest,_)=_=>destruct(YdE q rest b _ _(Ync q eq_refl)Fees')as(c&Bank&Install)end.
pose proof(Yg6G a b(strlit "charge_gas")_ Ma Aa eq_refl Reg Pa)as(Pb&Ab).
pose proof(Yg6G b c(strlit "charge_state_gas")_(YI _ _ _ _ Reg Ma)Ab eq_refl Bank Pb)as(Pc&Ac).
assert(Visit:reached body s YEI c).
{ lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest a b Reg))as Next end.
exact(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ b c Bank)). }
assert(Nc:Ya c(strlit "n")n).
{ unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ymr(strlit "n")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ymr(strlit "n")q eq_refl _ _ _ Reg Logic.I)end;exact Na. }
assert(McSlot:FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg")).
{ lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ymr(strlit "msg")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ymr(strlit "msg")q eq_refl _ _ _ Reg Logic.I)end.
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
End QbRD.
Module QbRE.
Import Qbz QFK QZ Qaa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaG Qaa Qao Qad Qbs Qae QJ QQ QN QT Qbz QFK Qvy.
Import QbR8 QbRB QSO Qaj Qbf QbRC Qac Qcd Qbm ProtectedGlobal QcK.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import Qb8z Qdu.
Import extra.
Local Opaque evaluate Yi.
Definition Yg6I(child a:word 64):=forall i,List.In i[64;72;184;192] ->a<>(child+n2w i)%w.
Lemma YZM child:YH child ->Yg6I child(child+n2w 112)%w.
Proof.
intros Fr off[<-|[<-|[<-|[<-|[]]]]];intro Eql;apply(f_equal w2n)in Eql;destruct Fr as(_&Top&_);change(w2n child+280<=2965299200)in Top;rewrite !Yo in Eql by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Section Caught.
Context {F:Type}(P:state 64 F->Prop)(child:word 64).
Hypothesis Fr:YH child.
Hypothesis Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yn x hp/\aligned 3 hp/\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp,mapped x ->table_heap_frame x y hp hp ->FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->P x ->P y.
Let live(x:state 64 F):=P x/\YE x child.
Local Lemma lift x y:mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->live x ->live y.
Proof. intros M H D B(Px&Ev);split;[exact(Move x y M H D B Px)|unfold YE;now rewrite(f_equal snd H:globals y=globals x)]. Qed.
Local Definition before_deposit p:=Ye9(arithmetic_read_only(arithmetic_reader 5))YpT p.
Lemma Yg6J(TransferMessage:forall x y hp,mapped x ->table_heap_frame x y hp hp ->FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") -> (forall a,Yg6I child a ->memory y a=memory x a) ->P x ->P y)p:before_deposit p=true ->forall x r z,mapped x ->live x ->evaluate(p,x)=(r,z) ->YaZ r ->live z.
Proof.
intros Check x r z M L E Fl.
refine(Y1B p x live _ _ p M lift _ _ Check x r z(reached_root _ _)L E Fl).
- intros q Test s res t At Ps Run Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(lift s t Ms(YdA _(Yb2 5)q Test s t res(proj1 Ms)Run)D B Ps).
- intros q f args Fee Here s b ls rt res t At(Ps&Ev)Enter Run Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
set(en:=set_locals ls(dec_clock s))in*;destruct(Heap s Ps)as(h&Ptr&Al&Max).
destruct(Yg5z s t f args b ls rt res child h Ms Ev Fr Fee Enter Run Ptr Al Max)as(H&A&I).
assert(Cells:forall a,(forall i,List.In i[64;72;184;192] ->a<>(child+n2w i)%w) ->memory t a=memory en a).
{ intros a Away;exact(YhB b en a(proj1 Ms) (YTd s _ _ _ _ _ child a(proj1 Ms)Ev Away Fee Enter) (_,_) (reached_root _ _)(Qbz.checked_callee _ _ _ _ _ _(proj1 Ms)Enter)res t Run). }
split;[exact(TransferMessage en t h Ms H A I Cells(Move s en Ms eq_refl eq_refl eq_refl Ps))|].
destruct Enter as(vs&_&Look&_);rewrite(proj1 Ms)in Look.
assert(Member:Ydx Yg6E f=true)by(apply orb_true_iff in Fee as[V|V];apply bool_decide_spec in V;subst f;reflexivity).
unfold YE;rewrite(YzP _ _(proj2 deposit_helpers_checked)f Member vs b ls rt Look en t res(proj1 Ms)Run);exact Ev.
Qed.
Lemma Yg6K(TransferMessage:forall x y hp,mapped x ->table_heap_frame x y hp hp ->FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->Yj y child 112=Yj x child 112 ->P x ->P y)p:before_deposit p=true ->forall x r z,mapped x ->live x ->evaluate(p,x)=(r,z) ->YaZ r ->live z.
Proof.
refine(Yg6J _ p);intros x y hp M H A I Cells;apply(TransferMessage x y hp M H A I).
exact(Cells _(YZM child Fr)).
Qed.
Lemma Yg6L p:before_deposit p=true ->forall x r z,mapped x ->live x ->evaluate(p,x)=(r,z) ->YaZ r ->live z.
Proof. apply(Yg6K(fun x y hp M H A I _=>Transfer x y hp M H A I)). Qed.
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
- injection E as -> <-;exact(proj1(Yg6L p Check s _ u M L Run eq_refl)).
- exact(Next u t err(YI _ _ _ _ Run M)(Yg6L p Check s None u M L Run I)E).
Qed.
Local Lemma caught_read k sh f args q:@Y3Y F f ->caught q ->caught(DecCall k sh f args q).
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
Theorem Yg6M:caught body.
Proof.
apply caught_decl,caught_decl,caught_seq;[reflexivity|].
apply caught_seq;[reflexivity|].
apply caught_read;[exact(Yb2 5(strlit "words_of")eq_refl)|].
apply caught_seq;[reflexivity|];apply caught_seq;[reflexivity|].
intros s t err M L E;exfalso;exact(Yf19 s t err(proj1 M)E).
Qed.
End Caught.
End QbRE.
Module QbRF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaG QQq QbR6 QbRD QbRE QU QcF QQ Qae QJ Qaj QY QaW Qbs QaU QT Qao Qad Qb90 Qac.
Open Scope N_scope.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yg6N:=forall site x fin hp len v,reached(Yh guestFn_create_finish)entry YEI site ->reached YEI site(Yh guestFn_set_code)x ->Yn site hp ->Yf1E site x hp ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->lower<=clock fin ->reg x ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return v),fin) ->reg fin/\forall a,watch a ->memory fin a=memory x a.
Theorem Yg6O(last:state 64 F)child r:mapped entry ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->YE entry child ->YH child -> (forall v,r=Some(panSem.Return v) ->Yg6N) ->evaluate(Yh guestFn_create_finish,entry)=(r,last) ->Yah r ->lower<=clock last ->reg entry ->reg last/\forall a,watch a ->memory last a=memory entry a.
Proof.
intros M Owned Room Before Active ChildPlaced Publish Run Flow Time Init.
set(P:=fun s:state 64 F=>reg s/\forall a,watch a ->memory s a=memory entry a).
assert(P0:P entry)by(exact(conj Init(fun _ _=>eq_refl))).
assert(Heap:forall s,P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy).
{ intros s((G&_) &_);destruct G as(h&old&fresh&warm&Ptr&Al&Max&_);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I(R&W);split;[exact(Yhp s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as<-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h&Ptr&Al&Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Yg6H P child ChildPlaced Move Heap Transfer entry last ret M Active P0 Run)as(len&site&done_&Path&Narg&Small&_&_&At&Exec&Close).
apply Close.
destruct(Yg5x site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _(path_mapped _ _ _ _ M Path)Owned Room Before Narg Small ltac:(intros x fin hp v Step Code Len Range Ptr Addr Rx Ex;pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Path Step))as T;rewrite Run,Ex in T;cbn[snd]in T;exact(Publish ret eq_refl site x fin hp len v Path Step Ptr Addr Code Len Small Range ltac:(lia)Rx Ex))Exec I(proj1 At))as(R&W).
exact(conj R(fun a K=>eq_trans(W a K)(proj2 At a K))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(Yg6M P child ChildPlaced Move Heap Transfer entry last err M(conj P0 Active)Run).
Qed.
End Registration.
End QbRF.
Module Q8d.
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
Import QbDq Qb4b QcF Q6K QaP Qmk Qau Qar Qi5 Qb1 Qdr Qeh Qae QJ Qap QaA Qao QbW.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yg6P:=owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence) /\ exists child h account storage,Ya call(strlit "child")child/\YH child/\ Yfp call h child account storage/\Ybi call child msg/\ let write:=fun a=>YER account a \/YER storage a in Yiy watch write/\ (forall hp parts records zones,YcV call hp dir parts records zones ->forall b len,YeE call hp dir parts records zones b len ->forall a,YA b len a ->~write a) /\ (forall hp ix,Yn call hp ->FLOOKUP(globals call)(Yaf false)=Some(ValWord(Yq ix)) ->YaC call hp ix ->forall b len,YV ix b len ->forall a,YA b len a ->~write a).
Theorem Yg6Q z rv:mapped call ->Yg6P ->evaluate(Yh guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->reg call ->reg z/\forall a,watch a ->memory z a=memory call a.
Proof.
intros M(Bs&Tx&Msg&ch&h&ac&sk&Ch&Fr&Access&Links&Watch&Directory&Index)Run(Tables&Catalog).
destruct(YaD YF(Yh guestFn_rollback_child_access)call)as(k&Work).
destruct(YfQJ call z bs tx msg fence first owns ch h ac sk rv k M Ch Fr Access Links Tables Bs Tx Msg Run Work)as(_&Post&_&Write&hp&old&fresh&Layout&Cold).
split;[split;[exact Post|]|intros a W;apply Write;exact(Watch a W)].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yeqg call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp old fresh[ac;sk]M Catalog Layout Cold _ Dom Byte _ _).
- intro key;refine(YbP key _(YbL key 12)_ _ call z _(proj1 M)Run);vm_compute;reflexivity.
- intros ps rs zs D b len Piece a C;apply Write;exact(Directory hp ps rs zs D b len Piece a C).
- intros ix Name Ready b len S a C;apply Write;exact(Index hp ix(proj1 Layout)Name Ready b len S a C).
Qed.
End Rollback.
End Q8d.
Module QvR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qdu Qbf Qab QJ.
Import QpX SiteTracker.
Import Parameters.
Import QRT QQ3 QbL QN QT ProtectedGlobal Qat Qbf Qab Qao.
Import Qb5f Q9O QaP Q9u Qb5g Qb5h QaN QcK Q2i QJ.
Import SiteTracker Qr6 QCz.
Import lemmas.
Import QT QN Qao Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import QbL.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker Qbf QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import alignment.
Import list.
Import alist.
Import QT QN QbL Qfx QaI QJ Qa5 QaR Qab.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import extra.
Import Qhv QtQ QbL SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
  Definition parent_watch(parent prev a:word 64):=YOo parent prev a \/exists i,List.In i[8;24;32;40;232;112] /\a=(parent+n2w i)%w.
Definition YM0 {F}(fin z:state 64 F)parent prev:=(forall a,parent_watch parent prev a ->memory z a=memory fin a) /\empty_word z.
  End QvR.
Module QbRG.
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
Import QaG QJ QN QT Qao Qaa Qcd QQ ProtectedGlobal Qag QfH QdH QcK Qbf QdL QeP Qj6 Qyv Qpx QdX Qcl SiteTracker Qco Qnw QaU.
Import panSem.
Import Qj6 QqR QcT Qdu QG QpX.
Import QRT QQ3 QyY QaU QaG QN QT QQ ProtectedGlobal Qat Qcd Qpx Qnw Qbf Qab Qao.
Import Qb5f Q9O QaP Q9u Qb5g Qb5h QaN QfH Qag QdX QcK Q2i QJ.
Import SiteTracker Qr6 QCz.
Import lemmas.
Import QT QN Qao QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qaa.
Import Qcd RunInvCont.
Import SiteEm QiY QdX PlacedSites Qro HandlerFam3 Qul Qag CoreSites2 Qpx Qq7 QfH QaU QcT SiteTracker Qbf QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3 Qco.
Import alignment.
Import alist.
Import QG QT QN QQ Qfx QaG QaI QJ Qa5 QaR Qab.
Import Qao Qaa FrameIterationWork.
Import QaZ Qer Qag Qcw QaU Qkc QcF Qbs Q2i QQ3 Qcd Qco Qpx Qnw QcK.
Import QdH.
Import extra.
Import Qnw Qco Qpx SiteTracker.
Import QQ3 QvR QdX QtQ Qq7.
Open Scope N_scope.
Definition Yg6R:list N:=[8;24;32;40;232;112].
Definition Yg6S(o c:N):bool:=forallb(fun w=>(w+8<=?o) ||(o+8*c<=?w))Yg6R.
  Fixpoint ev_stores_avoid(se:senv)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>ev_stores_avoid se a&&ev_stores_avoid se b|While _ b=>ev_stores_avoid se b|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid((key,sh)::se)b|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid(srem key se)b|Store dst value=>match YjY dst with|None=>true|Some offset=>match vsize se value with|Some count=>(w2n offset+8*count<=?280) &&Yg6S(w2n offset)count|None=>false end end|_=>true end.
Local Lemma Yg6T {F} p(s:state 64 F)q u se:ev_stores_avoid se p=true ->sok se s ->lchild p s q u ->exists se',ev_stores_avoid se' q=true/\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YFB _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YGa(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YGa(p,dec_clock s)r u H2 ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(Ydh2 se s _ key Shape);intros x Apart.
rewrite Yg7 by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YFB se(set_locals(locals s)u)key sh val Shape H1).
Qed.
Local Lemma Yg6U {F} root(start s:state 64 F)se p:ev_stores_avoid se root=true ->sok se start ->lreach root start p s ->exists se',ev_stores_avoid se' p=true/\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(Yg6T a u b t se' Ok Exact Edge).
Qed.
Theorem Yg6V {F} root(start s:state 64 F)se dst value offset v:ev_stores_avoid se root=true ->sok se start ->lreach root start(Store dst value)s ->YjY dst=Some offset ->eval s value=Some v ->w2n offset+8*LENGTH(flatten v)<=280/\forall i,List.In i Yg6R ->i+8<=w2n offset \/w2n offset+8*LENGTH(flatten v)<=i.
Proof.
intros Check Shape At Offset Value.
destruct(Yg6U root start s se _ Check Shape At)as(se' &Test&Exact).
cbn[ev_stores_avoid]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(Ydgv se' s value v count Exact Value Size).
apply andb_true_iff in Test as(Fit&Av);split;[apply N.leb_le;exact Fit|].
intros i I;unfold Yg6S in Av;pose proof(proj1(forallb_forall _ _)Av i I)as Ai.
apply orb_true_iff in Ai as[A|A];apply N.leb_le in A;[left|right];exact A.
Qed.
Lemma Yg6W(ev:word 64)k i ws:YH ev ->k+8*N.of_nat(length ws)<=280 ->i<280 -> (i+8<=k \/k+8*N.of_nat(length ws)<=i) ->misses_words(ev+n2w i)%w(ev+n2w k)%w ws.
Proof.
intros R;destruct(YtE ev R)as(Hi&Lo);revert k;induction ws as[|w ws IH];intros k Fit Small Out;[exact Logic.I|].
cbn[misses_words length]in*;split.
- intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq;try(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Step:(ev+n2w k+byte.bytes_in_word)%w=(ev+n2w(k+8))%w).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
rewrite Step;apply IH;lia.
Qed.
Local Opaque evaluate Yi.
Example helpers_watch_checked:forallb(fun f=>YeV f&&Ynd f&&ev_stores_avoid(params f)(Yoy f) &&checked_frame_control Yess(arithmetic_reader 5)(Yoy f) &&globals_check(strlit "evm_empty")(routine_keeps_global(strlit "evm_empty")3)(Yoy f))Yesr=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg6X(child prev parent a:word 64):YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->parent_watch parent prev a ->w2n child+280<=w2n a.
Proof.
intros(Lp&Hp&_)Gc Gp W;change(w2n parent+280<=2965299200)in Hp.
destruct W as[([(off&L& ->)|Hi] &_)|(i&I& ->)].
- rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- lia.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia);lia.
Qed.
  Theorem Yg6Y {F}(fin x z:state 64 F)f args body ls rt r cur child parent prev:Ydx Yesr f=true ->mapped x ->YE x cur ->(cur=child \/cur=parent) ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->YM0 fin x parent prev ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YM0 fin z parent prev.
Proof.
intros Pick M Ev Which FrC FrP Gc Gp(W&Em)Enter Run Flow.
apply existsb_exists in Pick as(g&In&Same);apply bool_decide_spec in Same;subst g.
pose proof(proj1(forallb_forall _ _)helpers_watch_checked f In)as Static.
repeat rewrite andb_true_iff in Static.
destruct Static as((((Quiet&Active) &Avoid) &Checked) &EmptyK).
pose proof(YEJ x f args body ls rt(proj1 M)Enter)as Name;rewrite<-Name in Avoid,Checked,EmptyK.
destruct(YcN x z f args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv& ->).
set(en:=set_locals ls(dec_clock x))in*.
split.
- intros a A;rewrite<-(W a A);change(memory z a=memory en a).
set(P:=fun u:state 64 F=>memory u a=memory en a).
refine(Y0Q body en P(proj1 M)Yess(arithmetic_reader 5)_ _ body Checked en z _(lr0 _ _)Run Logic.I eq_refl).
+intros q u name actual p locals sh At Here Read(vs&Args&Look&Tick)t v Body Word.
pose proof(Yda body en q u(proj1 M)At)as Cu;rewrite Cu in Look.
pose proof(Yb2 5 name Read vs p locals sh Look(set_locals locals(dec_clock u))t _ Cu Body)as Data.
exact(eq_trans(f_equal(fun d=>fst d a)Data)Word).
+intros q Good u t o At E End Word;destruct q;cbn[Yess]in Good;try discriminate Good.
destruct(YjY e)as[k|]eqn:Off in Good;[|discriminate Good].
destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&mem&Dst&Val&Write& ->)];[exact Word|].
refine(eq_trans _ Word);refine(YDs _ _ _ _ _ _ _ Write).
pose proof(proj1 active_writer_table)as Closed.
pose proof(YBk _ _ Closed _ _ _ _ _ _(proj1 M)Enter Active)as Keep.
pose proof(proj2(Yaj _ _ Closed body en _ _(proj1 M)Keep(Yaa _ _ _ _ At)))as G.
rewrite(Yd8s u e k cur dst Off(eq_trans G Ev)Dst).
destruct(Yg6V body en u(params f)e e0 k val Avoid(Qyv.entry_sok x f args body ls rt(proj1 M)Enter)At Off Val)as(Fit&Av).
rewrite LENGTH_length in Fit,Av.
destruct Which as[-> | ->].
*apply(YcLy child a(w2n k)(flatten val)FrC Fit);right;exact(Yg6X child prev parent a FrP Gc Gp A).
*destruct A as[Obs|(i&I& ->)].
-- apply(YcLy parent a(w2n k)(flatten val)FrP Fit);exact(Ydyg parent prev a Gp(proj1 Obs)).
-- apply(Yg6W parent(w2n k)i(flatten val)FrP Fit);[destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia|exact(Av i I)].
- pose proof(globals_check_sound(strlit "evm_empty")_(YvL(strlit "evm_empty")3)body EmptyK en z _(proj1 M)Run)as Ge.
destruct Em as(w&Ew);exists w;rewrite Ge;exact Ew.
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
Import list.
Import Parameters.
Import Qbw QJ QN QT Qao Qcd QQ ProtectedGlobal QfH QdH QcK Qj6 SiteTracker QaU QzX.
Import panSem.
Import Qj6 Qdu QG QpX.
Import QRT QOW QQ3 QaU QN QT QQ ProtectedGlobal Qat Qcd Qab Qao.
Import Qb5f Q9O QaP Q9u Qb5g Qb5h QaN QfH QcK Q2i QJ.
Import SiteTracker Qr6 QCz.
Import lemmas.
Import QT QN Qao Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qcd RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 QfH QaU Qbw SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import alignment.
Import alist.
Import QG QT QN QQ Qfx QaI QJ Qa5 QaR Qab.
Import Qao FrameIterationWork.
Import Qer Qcw QaU Qkc QcF Qbs Q2i QQ3 Qcd QcK QOW.
Import QdH.
Import extra.
Import QOW SiteTracker.
Import QtQ.
Import QvR QQ3 QzX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yg6Z {F}(fin x z:state 64 F)f args body ls rt r parent prev:Yesu f=true ->mapped x ->YM0 fin x parent prev ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YM0 fin z parent prev.
Proof.
intros R M(W&Em)Enter Run Flow.
assert(Release:exists key,Yb5J f key/\key<>strlit "evm_empty" /\YeV f=true).
{ apply orb_true_iff in R as[R|R];apply bool_decide_spec in R;subst f.
- exists(strlit "scratch_ptr");split;[exact scratch_release_decl|split;[intro E;injection E as E;discriminate E|reflexivity]].
- exists(strlit "frame_mem_ptr");split;[exact frame_release_decl|split;[intro E;injection E as E;discriminate E|reflexivity]]. }
destruct Release as(key&Decl&Away&Quiet).
destruct(YcN x z f args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv& ->).
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
destruct(Yd8 _ _ _ _ _ _ _ _ Decl Look)as(mark& -> &Arg& ->).
destruct(Yb5H key(set_locals ls(dec_clock x))z mark rv Arg Run)as(G&Mem).
split.
- intros a A;rewrite Mem;exact(W a A).
- destruct Em as(w&Ew);exists w;rewrite G,FLOOKUP_UPDATE.
destruct(decide(key=strlit "evm_empty"))as[E|_];[contradiction|exact Ew].
Qed.
  Definition finish_rest f:=finish_allow f=true/\Ydx Yesr f<>true/\Yesu f<>true/\f<>strlit "frame_exception".
End QbRH.
Module QbRI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa2 Qbz Qbd QaP Qao QZ Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import QZ.
Import Qa2 RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 Qad SiteTracker Qam QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb QvK Qo0 CoreSites3 Qa1 QaD Quj Qbz Qex Qco Qvj.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN QU Qa2 Qbz Qbd QaP Qao QZ Qer QaI FrameIterationWork QJ Qab.
Import Qo0 SiteEm QiY PlacedSites Qro HandlerFam3 Qul QiQ CoreSites2 Qn5 CoreSites3 Quj Qbb.
Import Qnw.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition Yg6a(ev a:word 64):=forall k,144<=k ->k+8<=232 ->a<>(ev+n2w k)%w.
Lemma Yg6b {F} k ve(s t:state 64 F)r(ev a:word 64):evaluate(panLang.Store(YfK(strlit "ev")k)ve,s)=(r,t) ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->(forall v,eval s ve=Some v ->exists w,v=ValWord w) ->144<=k ->k+8<=232 ->YH ev ->Yg6a ev a -> (r=Some Error \/r=None) /\memory t a=memory s a/\locals t=locals s/\globals t=globals s/\code t=code s.
Proof.
intros E Ev Vw K1 K2 Fr Ha;destruct(store_step _ _ _ _ _ E)as[(-> & ->)|(-> &dst&v&m&D&V&M& ->)]; [split;[left;reflexivity|repeat split]|].
split;[right;reflexivity|].
rewrite(YdJ s _ ev k Ev)in D;injection D as<-.
destruct(Vw v V)as(w& ->).
cbn[memory set_memory locals globals code];repeat split;try reflexivity.
refine(YDs _ _ _ _ _ _ _ M);cbn;split;[exact(Ha k K1 K2)|exact Logic.I].
Qed.
  Theorem Yg6c {F}(s t:state 64 F)(ev rec nv rd cp hp ew:word 64)ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord nv) ->w2n nv+40<dimword 64 ->Yj s ev 144=panSem.Word rd ->Yj s ev 216=panSem.Word cp ->(w2n cp=0 \/w2n rd+w2n cp<=w2n rec) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->scratchStart<=w2n rec ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->YH ev ->w2n rec+104<=w2n ev ->evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,w2n rec<=w2n a ->Yg6a ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Nfit R144 R216 Old Hp Hpl Fl Emp Fr B E a Up Ha.
pose proof(w2n_lt rec)as Rlt.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
unfold Yh in E;cbn[guestFn_set_retdata body]in E.
destruct(YMQ _ _ _ _ _ E)as[E1|(m&E1&E2)].
-   apply YcIB in E1.
destruct(YMQ _ _ _ _ _ E1)as[Es|(m1&Es&E1')]; [destruct(Yg6b 144 _ _ _ _ _ a Es Ev(Ydgd _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yg6b 144 _ _ _ _ _ a Es Ev(Ydgd _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_&M1&_&G1&_).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(YMQ _ _ _ _ _ E1')as[Es2|(m2&Es2&E2')]; [destruct(Yg6b 152 _ _ _ _ _ a Es2 Ev1(YXw _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yg6b 152 _ _ _ _ _ a Es2 Ev1(YXw _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_&M2&_&G2&_).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(YMQ _ _ _ _ _ E2')as[Es3|(m3&Es3&E3')]; [destruct(Yg6b 216 _ _ _ _ _ a Es3 Ev2(YXw _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yg6b 216 _ _ _ _ _ a Es3 Ev2(YXw _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_&M3&_&_&_).
destruct(Ydgb _ _ _ _ E3')as(Mt&_);rewrite Mt,M3,M2,M1;reflexivity.
- destruct(YdNd _ _ _ _ E1)as(g1&G1& [(_&Ex)|(Z1& ->)]).
{ exfalso;destruct(seq_none _ _ _ _ Ex)as(x1&_&Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2&_&Ex2);destruct(seq_none _ _ _ _ Ex2)as(x3&_&Ex3);destruct(Ydgb _ _ _ _ Ex3)as(_&N);exact(N eq_refl). }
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
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nv))by(unfold x2;rewrite !Yt0 by discriminate;exact Ln).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cp))by(unfold x2;rewrite Yt0 by discriminate;exact(YoO _ _ _)).
assert(Ld2:FLOOKUP(locals x2)(strlit "dst")=Some(ValWord rd))by exact(YoO _ _ _).
assert(Ev2:FLOOKUP(globals x2)(strlit "ev")=Some(ValWord ev))by exact Ev.
assert(C2:code x2=Yi)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply YaE in E4;[|vm_compute;reflexivity];destruct E4 as(w&E5&E6).
assert(Inv:memory w a=memory s a/\code w=Yi/\FLOOKUP(globals w)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(locals w)(strlit "n")=Some(ValWord nv) /\exists d,FLOOKUP(locals w)(strlit "dst")=Some(ValWord d) /\w2n d+w2n nv<=w2n rec).
{ destruct(YdNd _ _ _ _ E5)as(g2&G2& [(Nz2&Et)|(Z2& ->)]);rewrite(cmp_eval _ _ _ _ cp nv Lc2 Ln2)in G2;injection G2 as G2.
- destruct(seq_none _ _ _ _ Et)as(m1&Eac&Est).
destruct(Ydga _ _ _ _ _ Eac)as(ba&lsa&rta&va&za&Ena&Eba& ->).
assert(Ar:extra.OPT_MMAP(eval x2)[Op asm.Add[Var Local(strlit "n");Const(n2w 8)]]=Some[ValWord(nv+n2w 8)%w]).
{ cbn[extra.OPT_MMAP eval];rewrite Ln2;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. }
destruct(YdMV x2 za _ ba lsa rta(nv+n2w 8)%w va C2 Ena Ar(ex_intro _ hp(conj Hp2 Hpl))Eba)as(pp& -> &Bd).
assert(Dal:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(Yor x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>destruct(YdU en za(nv+n2w 8)%w(ValWord pp)(C2:code en=Yi)ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)as(hq&_&_&_&_&Mza&Gza)end.
rewrite wadd in Bd by(change(w2n(n2w 8:word 64))with 8;lia);change(w2n(n2w 8:word 64))with 8 in Bd.
set(m1:=set_var(strlit "dst")(ValWord pp)(set_locals(locals x2)za))in Est.
assert(Lm1:FLOOKUP(locals m1)(strlit "n")=Some(ValWord nv))by(unfold m1;rewrite Yt0 by discriminate;exact Ln2).
assert(Ldm:FLOOKUP(locals m1)(strlit "dst")=Some(ValWord pp))by exact(YoO _ _ _).
assert(Evm:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(unfold m1;cbn[globals set_var set_locals];rewrite Gza;exact Ev2).
assert(Mm1:memory m1=memory x2)by(unfold m1;cbn[memory set_var set_locals];exact Mza).
assert(Cm1:code m1=Yi)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Est)as(m2&Es1&Es2).
destruct(Yg6b 144 _ _ _ _ _ a Es1 Evm(Ydgc _ _ _ Ldm)ltac:(lia)ltac:(lia)Fr Ha)as(_&M2&L2&G2' &C2').
assert(Evm2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2';exact Evm).
destruct(Yg6b 216 _ _ _ _ _ a Es2 Evm2(Ydgc _ _ _ ltac:(rewrite L2;exact Lm1))ltac:(lia)ltac:(lia)Fr Ha)as(_&M3&L3&G3&C3).
split;[rewrite M3,M2,Mm1;reflexivity|].
split;[rewrite C3,C2';exact Cm1|].
split;[rewrite G3;exact Evm2|].
split;[rewrite L3,L2;exact Lm1|].
exists pp;split;[rewrite L3,L2;exact Ldm|change scratchStart with 2952790016 in*;lia].
- pose proof(YdNf asm.Lower cp nv g2 G2 Z2)as Fq;cbn[asm.word_cmp]in Fq.
assert(Le:w2n nv<=w2n cp).
{ destruct(N.le_gt_cases(w2n nv)(w2n cp))as[L|Lt];[exact L|apply(proj2(WORD_LO cp nv))in Lt;rewrite Lt in Fq;discriminate Fq]. }
split;[reflexivity|split;[exact C2|split;[exact Ev2|split;[exact Ln2|exists rd;split;[exact Ld2|lia]]]]]. }
destruct Inv as(Mw&Cw&Evw&Lnw&d&Ldw&Bdw).
eapply YaE in E6;[|vm_compute;reflexivity];destruct E6 as(w2&Em&E7).
destruct(call_none _ _ _ _ Em)as(bm&lsm&rtm&vm&zm&Enm&Ebm& ->).
assert(Av:YdMS w[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")]a).
{ intros d0 s0 n0 A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1&_&A3).
cbn[eval]in A1,A3;rewrite Ldw in A1;rewrite Lnw in A3;injection A1 as<-;injection A3 as<-.
rewrite Dw in*;split;[lia|split;[lia|right;lia]]. }
pose proof(YdNg w zm _ bm lsm rtm _ a Cw Enm Av Ebm)as Mz.
set(w2:=set_locals(locals w)zm)in E7.
assert(Pk:preserves_key(strlit "ev")7(strlit "memcpy")=true)by(vm_compute;reflexivity).
assert(Evw2:FLOOKUP(globals w2)(strlit "ev")=Some(ValWord ev)).
{ unfold w2;cbn[globals set_locals].
pose proof Enm as(vsm&_&Lkm&_);rewrite Cw in Lkm.
rewrite(YbL(strlit "ev")7(strlit "memcpy")Pk vsm _ _ _ Lkm(set_locals lsm(dec_clock w))zm _ Cw Ebm);exact Evw. }
assert(Lnw2:FLOOKUP(locals w2)(strlit "n")=Some(ValWord nv))by(unfold w2;cbn[locals set_locals];exact Lnw).
destruct(YMQ _ _ _ _ _ E7)as[Es|(m4&Es&Er)]; [destruct(Yg6b 152 _ _ _ _ _ a Es Evw2(Ydgc _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yg6b 152 _ _ _ _ _ a Es Evw2(Ydgc _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as(_&M4&_).
destruct(Ydgb _ _ _ _ Er)as(Mt&_);rewrite Mt,M4;unfold w2;cbn[memory set_locals];rewrite Mz;exact Mw.
Qed.
  Theorem Yg6d {F}(x z:state 64 F)args p ls rt o(ev rec d src n:word 64):code x=Yi ->entry_call x(strlit "memcpy")args p ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->w2n n+32<dimword 64 ->w2n d+w2n n<=dimword 64 ->evaluate(p,set_locals ls(dec_clock x))=(o,z) ->forall a,w2n d+w2n n<=w2n a ->memory z a=memory x a.
Proof.
intros C En A Nb Db Run a Up.
assert(Av:YdMS x args a).
{ intros d' src' n' A';rewrite A in A';injection A' as<- <- <-;split;[exact Nb|split;[exact Db|right;lia]]. }
exact(YhB p(set_locals ls(dec_clock x))a C(YdMT x args p ls rt a C En Av)(p,set_locals ls(dec_clock x))(reached_root _ _)(Qbz.checked_callee _ _ _ _ _ _ C En)o z Run).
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
Import Qj6 Qke.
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
Import QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QbL.
Import QaU Qmn QdO.
Import QeR Qul PlacedSites.
Import QgT Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import QZ Qeg.
Import Classical.
Import Qk1 QbJ Qkz Qom.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import Qau QEc.
Import Qiq QSz QaT QjZ QCy QRp.
Import Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import Qmn QdO.
Import QgT RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ QbL QZ Qfx QaI QJ Qa5 QaR Qab.
Import Qao FrameIterationWork QeR.
Import Qer Qcw QaU Qkc QcF Qbs Q2i QQ3 QcK.
Import QbL SiteTracker.
Import QtQ QQ3.
Import QvR Qmn QgT QeR QdO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Example push_empty_checked:globals_check(strlit "evm_empty")(routine_keeps_global(strlit "evm_empty")6)(Yh guestFn_stack_push)=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma Yg6e {F}(fin x z:state 64 F)args body ls rt r cur base sp cap parent prev:mapped x ->YH cur ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord cur) ->Yj x cur 8=panSem.Word base ->Yj x cur 16=panSem.Word sp ->Yj x cur 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n sp+32<dimword 64 -> (forall a,parent_watch parent prev a ->Ymu(w2n base+32*w2n sp)32 a/\a<>(cur+n2w 16)%w) ->YM0 fin x parent prev ->QJ.entry_call x(strlit "stack_push")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YM0 fin z parent prev.
Proof.
intros M Fr Ev Base Sp Cap Room Lim Fit Sep(W&Em)Enter Run Flow.
destruct(YEa x args body ls rt(proj1 M)Enter)as(-> &Width).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(globals_check_sound _ _(YvL _ 6)_ push_empty_checked en z _(proj1 M)Run)as Ge.
assert(Ez:empty_word z)by(destruct Em as(w&Ew);exists w;rewrite Ge;exact Ew).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- split;[|exact Ez];intros a A;destruct(Sep a A)as(O&N16);rewrite<-(W a A).
exact(Y0f en z cur base cap sp rv M Fr Ev Base Sp Cap Room Lim Fit Width Run a O N16).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YQ9 en z cur sp cap exn M Fr Ev Sp Cap ltac:(lia)Lim Run)as(_&_&Eq).
split;[|exact Ez];intros a A;rewrite<-(W a A);now rewrite(f_equal fst Eq:memory z=memory en).
Qed.
End QbRJ.
Module QwH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa2 QaP Qao Qaa QZ Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ Qaa QbL.
Import Qa2 RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 QaU SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN Qa2 QaP Qao Qaa QZ Qer QaI FrameIterationWork QJ Qab.
Import Qo0 SiteEm QiY PlacedSites Qro HandlerFam3 Qul QiQ CoreSites2 Qn5 CoreSites3 Qbb QaU.
Import asm.
Import Qj6 Qke.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN Qa2 QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QbL.
Import QaU.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import QZ Qeg Qa2.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QvH QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import Qau QEc.
Import Qiq QSz QaT QjZ QCy QRp.
Import Qj6 Qdu QpX.
Import QRT ProtectedGlobal Qat.
Import Qb5f Q9O QaP Q9u Qb5g Qb5h QaN.
Import SiteTracker Qr6 QCz.
Import QG QT QN QQ QbL QZ Qfx QaI QJ Qa5 QaR Qab.
Import Qao Qaa FrameIterationWork.
Import QaZ Qer Qcw QaU Qkc QcF Qbs Q2i QQ3 QcK.
Import QbL SiteTracker.
Import QtQ QQ3 QT QN QZ Qao QaZ QQ Qbb Qa2 QbY QuP QE7.
Import QbRI QvR QUk QbEi QqN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Example retdata_empty_checked:preserves_key(strlit "evm_empty")12(strlit "set_retdata")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg6f(parent prev a:word 64):YH parent ->w2n prev+104<=w2n parent ->parent_watch parent prev a ->w2n prev<=w2n a/\Yg6a parent a.
Proof.
intros(Lp&Hp&_)Gp W;change(w2n parent+280<=2965299200)in Hp.
destruct W as[([(off&L& ->)|Hi] &_)|(i&I& ->)].
- assert(Po:w2n(prev+n2w off)%w=w2n prev+off)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[lia|intros k K1 K2 E;apply(f_equal(@w2n 64))in E;rewrite Po,Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia].
- split;[lia|intros k K1 K2 E;subst a;rewrite Yo in Hi by(change(dimword 64)with 18446744073709551616;lia);lia].
- assert(Pi:w2n(parent+n2w i)%w=w2n parent+i)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia);reflexivity).
split;[rewrite Pi;lia|intros k K1 K2 E;apply(f_equal(@w2n 64))in E;rewrite Pi,Yo in E by(change(dimword 64)with 18446744073709551616;lia);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia].
Qed.
  Lemma Yg6g {F}(fin x z:state 64 F)args body ls rt r parent prev rd cp hp:mapped x ->YH parent ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord parent) ->Yj x parent 144=panSem.Word rd ->Yj x parent 216=panSem.Word cp ->(w2n cp=0 \/w2n rd+w2n cp<=w2n prev) ->FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->YM0 fin x parent prev ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YM0 fin z parent prev.
Proof.
intros M Fr Gp Low Ev R144 R216 Old Hp Hpl(W& (ew&Emp))Enter Run Flow.
pose proof Enter as(vs&_&Lk&_);rewrite(proj1 M)in Lk.
pose proof(YbL(strlit "evm_empty")12(strlit "set_retdata")retdata_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
destruct(YfUg x args body ls rt(proj1 M)Enter)as(p&nv&_& -> &Ln).
set(en:=set_locals ls(dec_clock x))in*.
assert(Ez:empty_word z)by(exists ew;rewrite Ge;exact Emp).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- pose proof(Ydef en z nv rv M Ln Run)as Lb.
assert(He:heapEnd<=4611686018427387904)by(apply N.leb_le;vm_compute;reflexivity).
assert(Nfit:w2n nv+40<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split;[|exact Ez];intros a A;rewrite<-(W a A).
destruct(Yg6f parent prev a Fr Gp A)as(Up&Off).
exact(Yg6c en z parent prev nv rd cp hp ew rv(proj1 M)Ev Ln Nfit R144 R216 Old Hp Hpl Low Emp Fr Gp Run a Up Off).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yk2 _(YkB 4)(Yh guestFn_set_retdata)ltac:(vm_compute;reflexivity)en z _(proj1 M)Run).
Qed.
End QwH.
Module Qjy.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ Qa5 FrameIterationWork Qbr Qcw Qof Qj5 Qab QT QaX QaI QZ QaR.
Import alignment.
Import Qao Qgq Qve QbZ Qc1.
Import lemmas.
Import Qef QB8 Qu5 QC1 Qa3 QbF.
Import QT QaP Qao QZ Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import QZ Qef Qa6 QDw QtQ QbZ Qwf Qj5 Qa3 QbF QPa Qgi Qkh Qbr QaR Qa5.
Import SourceSemantics.
Import QC1 QB8 Qu5.
Import panSem.
Import Qu5 QB8 QbF QcP Qef Qao QZ Qa3 Qab QT QdP.
Import asm.
Import Qp5.
Import QlW.
Import QjF QfC.
Import Qr6 QEN Qsu Qcw.
Import QP5 Qef.
Import FrameIterationWork.
Import Qzs.
Import Qa3 QnV QJ Qau Qa7 QK1 QaN QIs QCE.
Import QC1 QbI Qc1 QGW.
Import Q4O QT QZ Qa6 Qao.
Import QcP ProtectedGlobal Qab.
Import QPh QD2.
Import ffi.
Import QyQ Qvv.
Import ProtectedGlobal.
Import Qc1 QPh Qnr QD2.
Import QDw Qwf QbF Qa3 Qj5 Qa5 Qgi QtQ.
Import QT Qao QZ Qer QaI FrameIterationWork QJ Qab.
Import QcP RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import list.
Import alist.
Import Qo0 SiteEm QiY PlacedSites Qro HandlerFam3 Qul QiQ CoreSites2 Qn5 CoreSites3 Qbb.
Import Qj6 Qke.
Import Base.
Import QT QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qef Qul PlacedSites.
Import QcP Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT Qc1 QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QvH QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import Qau.
Import Qiq QSz QaT QjZ QCy QRp.
Import Qj6 Qdu QpX.
Import QRT QyY ProtectedGlobal Qat.
Import Qb5f Q9O QaP Q9u Qb5g Qb5h QaN.
Import SiteTracker Qr6 QCz.
Import QT QZ Qfx QaI QJ Qa5 QaR Qab.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import SiteTracker.
Import QtQ QQ3 QT QZ Qao Qbb QbY QuP QE7 QvR Q07 QcM QbZ QwH QcP Qu5 QB8.
Open Scope N_scope.
  Lemma Yg6h {F}(s:state 64 F)root stack child rec tail:nested_frames root stack((child,rec)::tail) ->spill_chain s child rec((child,rec)::tail) ->parked_banks(memory s)tail=true ->Yj s rec 16<>Word(n2w 0) ->exists parent prev kind msg rest,tail=(parent,prev)::rest/\Yjd s rec parent prev kind msg/\ kind<>n2w 0/\ YH child/\w2n rec+104<=w2n child/\ w2n child+280<=w2n prev/\YH parent/\w2n prev+104<=w2n parent/\YfDb(memory s)parent prev rest=true.
Proof.
intros N Chain Park K;inversion Chain as[ev0 rec0 Z|ev0 rec0 parent prev kind msg tail0 Nk Link Up];subst;[contradiction|].
destruct(spill_head s parent prev tail Up)as(rest& ->).
inversion N as[|root0 stack0 parent0 prev0 tail2 child0 rec1 Np Fc Gap Ord];subst.
destruct(YfRo root stack0 parent prev rest Np)as(Fp&Op).
apply andb_true_iff in Park as[P _];exists parent,prev,kind,msg,rest;auto 12.
Qed.
Theorem Yg6i {F}(x:state 64 F)child rec tail root stack fp:YaB x child rec ->nested_frames root stack((child,rec)::tail) ->spill_chain x child rec((child,rec)::tail) ->parked_banks(memory x)tail=true ->FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->parked_buffers(memory x)fp((child,rec)::tail)=true ->Yj x rec 16<>Word(n2w 0) ->exists parent prev rest(base sp cap:word 64),tail=(parent,prev)::rest/\ (forall a,parent_watch parent prev a ->Yek(w2n a)(globals x)) /\ FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\ memory x rec=Word parent/\Yj x rec 8=panSem.Word prev/\Yj x rec 0=panSem.Word parent/\ YH child/\YH parent/\w2n child+280<=w2n prev/\w2n prev+104<=w2n parent/\scratchStart<=w2n prev/\ Yg1 x parent/\ Yj x parent 8=panSem.Word base/\Yj x parent 16=panSem.Word sp/\Yj x parent 232=panSem.Word cap/\ w2n sp<w2n cap/\w2n cap<=1024/\w2n base+32*w2n cap<=w2n parent/\(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) /\ Yad x parent/\w2n fp<=w2n prev/\scratchStart<=w2n rec/\w2n rec+104<=scratchEnd.
Proof.
intros((Act&Cur&Emp&Pl) &Bank&Rec)N Chain Park Fm Buf K.
destruct(Yg6h x root stack child rec tail N Chain Park K)as(parent&prev&kind&msg&rest& -> &Link&Nk&Fc&Ord&Gap&Fp&Gp&Pk).
assert(Le:w2n child<=w2n parent)by lia.
pose proof(proj1(YfRp x x child parent prev rest Pl Le Pk(fun _ _=>eq_refl)(fun _ _=>eq_refl)))as PlP.
pose proof Pk as Pk';unfold YfDb in Pk';apply Bool.andb_true_iff in Pk' as[PkS _].
destruct(proj1(YcNQ x parent prev rest)PkS)as[(base&sp&cap&B&S&C&_&Stop&End)Fit].
unfold YiV,Ybk in Fit;rewrite S,C in Fit.
pose proof(Yfyj x fp child rec parent prev rest Fm Buf)as PB.
destruct Pl as(b0&s0&c0&fp0&top&_&_&_&_&_&_&_&T&F0&Lo&Fo&Hi).
rewrite Fm in F0;injection F0 as<-.
destruct Rec as(ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi1&_).
assert(E1:rec1=rec)by(rewrite Cur in Cur1;injection Cur1 as ->;reflexivity);subst rec1.
pose proof Fc as(FcL&FcH&_).
exists parent,prev,rest,base,sp,cap;split;[reflexivity|].
split.
{ intros a A;pose proof(proj1(Yg6f parent prev a Fp Gp A))as Up.
exists fp,top;split;[exact Fm|split;[exact T|lia]]. }
split;[exact Act|split;[exact Cur|]].
split;[exact(proj1 Link)|split;[exact(proj1(proj2 Link))|split;[unfold Yj;rewrite(proj1 WORD_ADD_0);exact(proj1 Link)|]]].
split;[exact Fc|].
split;[exact Fp|split;[exact Gap|split;[exact Gp|split;[lia|]]]].
split;[exact PlP|split;[exact B|split;[exact S|split;[exact C|]]]].
split;[lia|split;[lia|split;[exact Stop|split;[exact End|]]]].
split;[exact PB|split;[lia|split;[exact Rlo|lia]]].
Qed.
End Qjy.
Module QbRK.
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
Import QPR QTG SiteTracker QE7 QeN Qr6 Qjk Quz Qzs Ql8 QC0 QZ Qao QaG Qaq Qef QQ Qae QN QT QJ Qac Qab.
Import QSg Q4i Qto.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yg6j {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->YH parent ->Yg1 e parent ->Yj e parent 144=panSem.Word rd ->Yj e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yn e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yef ds ->memory ds=memory e ->evaluate(Yir,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yef ds ->memory ds=memory e ->evaluate(Ydl,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yef ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/YE u parent/\Yj u parent 16=Yj e parent 16.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(Yfrb e u q args Site Here)as[Creation|(ds&Pds&Mem&EvF&Keys&Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Yg1 ds parent)by(apply(Yfrc e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(R144d:Yj ds parent 144=panSem.Word rd)by(unfold Yj;rewrite Mem;exact R144).
assert(R216d:Yj ds parent 216=panSem.Word cp)by(unfold Yj;rewrite Mem;exact R216).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&Ea&Ex)].
- assert(Acc:evaluate(YoL,a)=(None,c)).
{ unfold YoL;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yn ds hp)by(unfold Yn;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YfRa ds a c u parent prev rd cp hp ew Ms Evds Fr R144d R216d Old Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea)Acc Ex)as(W&K).
split;[exact(YJc _ _ _ K Evds)|unfold Yj;rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity].
- destruct(Merge ds a Pds Mem Ea)as(Pa&hp' &Hp' &Hpl').
destruct(YfRb ds a u parent prev rd cp hp' ew Ms Evds Fr R144d R216d Old Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W&K).
split;[exact(YJc _ _ _ K Evds)|unfold Yj;rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity].
Qed.
Theorem Yg6k {F}(e u:state 64 F)q args(rec parent prev ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall sn mid,lreach(Yh guestFn_finish_child)e YcA sn ->Yl sn=Yl e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yg1 mid parent/\YrO mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj e parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yef ds ->evaluate(Yir,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yef ds ->evaluate(Ydl,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yef ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->YE u parent/\Yj u parent 16=Yj e parent 16.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(Yg5e e u q args Site Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8&Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid&Room& (hp&Hp&Hpl) &Hmid).
set(x:=set_var(strlit "empty")v ds)in*.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YE x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:Yg1 x parent)by(apply(Yfrc mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:YrO x parent prev)by exact(YfRk mid x parent prev Memx Room).
assert(Csn:code sn=Yi)by(change(code(Yl sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Yg5l sn mid None Csn F4);change(FLOOKUP(globals(Yl sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yn x hp)by(unfold Yn;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&y&cargs&body&ls&rt&val&z&Ea&Ey&En&Run& ->)].
- assert(Acc:evaluate(YoL,a)=(None,c)).
{ unfold YoL;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YfRg x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea)Acc Ex)as(W&K).
split;[exact(YJc _ _ _ K Evx)|unfold Yj;rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid].
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys Ydl _ _ _(proj1 Mx)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YI _ _ _ _ Ea Mx)as Ma.
destruct(Yg5i a y parent ew(proj1 Ma)(YJc _ _ _ Ka Evx)Fr(YfRZ _ _ _ Ka Empx)Ey)as(Wy&Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(Yg5h y z cargs body ls rt val Cy En Run)as(Mz&Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:YfRD x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(YfRJ _ _ _ _(YfRH _ _ _ Pa)Wy a0 H0). }
assert(K:YRA x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(YfRY _ _ _ Ka Ky k I). }
split;[exact(YJc _ _ _ K Evx)|unfold Yj;rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid].
Qed.
Theorem Yg6l {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->YH parent ->Yg1 e parent ->Yj e parent 144=panSem.Word rd ->Yj e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yn e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yef ds ->memory ds=memory e ->evaluate(Yir,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yef ds ->memory ds=memory e ->evaluate(Ydl,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)e YcA sn ->Yl sn=Yl e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yg1 mid parent/\YrO mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj e parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yef ds ->evaluate(Yir,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yef ds ->evaluate(Ydl,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->YE u parent/\Yj u parent 16=Yj e parent 16.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(Yg6j e u q args rec parent prev rd cp hp ew M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here)as[Kind|Done];[|exact Done].
pose proof(proj1 M)as _;exact(Yg6k e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End QbRK.
Module QbRL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke.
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
Import Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QaU QdO.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import QZ Qeg.
Import Classical.
Import QbJ Qkz Qom.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import Qau QEc.
Import Qiq QSz QaT QjZ QCy QRp.
Import Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import QdO.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ QZ Qfx QaG QaI QJ Qa5 QaR Qab.
Import Qao Qaa FrameIterationWork.
Import QaZ Qer Qcw QaU Qkc QcF Qbs Q2i QQ3 QcK.
Import SiteTracker.
Import QtQ QQ3.
Import QbRJ QvR QdO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yg6m {F}(fin x z:state 64 F)args body ls rt r parent prev base sp cap:mapped x ->YH parent ->w2n prev+104<=w2n parent ->Yj fin parent 8=panSem.Word base ->Yj fin parent 16=panSem.Word sp ->Yj fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) ->YE x parent ->Yj x parent 16=Yj fin parent 16 ->YM0 fin x parent prev ->QJ.entry_call x(strlit "stack_push")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YM0 fin z parent prev.
Proof.
intros M Fr Gp B0 S0 C0 Room Lim Below Side Act H16 Wk Enter Run Flow.
pose proof Fr as(Lp&Hp&_);change(w2n parent+280<=2965299200)in Hp.
assert(Cell:forall i,List.In i[8;24;32;40;232;112] ->Yj x parent i=Yj fin parent i).
{ intros i I;unfold Yj;exact(proj1 Wk _(or_intror(ex_intro _ i(conj I eq_refl)))). }
assert(Bx:Yj x parent 8=panSem.Word base)by(rewrite(Cell 8)by(cbn;tauto);exact B0).
assert(Cx:Yj x parent 232=panSem.Word cap)by(rewrite(Cell 232)by(cbn;tauto);exact C0).
assert(Sx:Yj x parent 16=panSem.Word sp)by(rewrite H16;exact S0).
refine(Yg6e fin x z args body ls rt r parent base sp cap parent prev M Fr Act Bx Sx Cx Room Lim _ _ Wk Enter Run Flow).
- change(dimword 64)with 18446744073709551616;lia.
- intros a A.
assert(P16:w2n(parent+n2w 16)%w=w2n parent+16)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct A as[([(off&L& ->)|Hi] &_)|(i&I& ->)].
+assert(Po:w2n(prev+n2w off)%w=w2n prev+off)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[unfold Ymu;rewrite Po;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite Po,P16 in E;lia].
+split;[unfold Ymu;right;lia|intro E;subst a;rewrite P16 in Hi;lia].
+assert(Pi:w2n(parent+n2w i)%w=w2n parent+i)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia);reflexivity).
split;[unfold Ymu;rewrite Pi;right;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite Pi,P16 in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia].
Qed.
End QbRL.
Module QbRM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa2 QaP Qao Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qa2 RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 QaU SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN Qa2 QaP Qao Qer QaI FrameIterationWork QJ Qab.
Import Qo0 SiteEm QiY PlacedSites Qro HandlerFam3 Qul QiQ CoreSites2 Qn5 CoreSites3 Qbb QaU.
Import asm.
Import Qj6 Qke.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN Qa2 QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QaU.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qym QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg Qa2.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QvH QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import Qau QEc.
Import Qiq QSz QaT QjZ QCy QRp.
Import Qj6 Qdu QpX.
Import QRT ProtectedGlobal Qat.
Import Qb5f Q9O QaP Q9u Qb5g Qb5h QaN.
Import SiteTracker Qr6 QCz.
Import QG QT QN QQ Qfx QaI QJ Qa5 QaR Qab.
Import Qao FrameIterationWork.
Import Qer Qcw QaU Qkc QcF Qbs Q2i QQ3 QcK.
Import QtQ QQ3 QT QN Qao QQ Qa2 QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QaU SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import Qym QIe LinDom LinRel.
Import QwH QbRI QvR QEg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yg6n {F}(x:state 64 F)args p ls rt:code x=Yi ->QJ.entry_call x(strlit "memcpy")args p ls rt ->exists d src n,extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n].
Proof.
intros C(vs&Args&Look&_);rewrite C in Look.
assert(D:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite D in Look;destruct(_&&_)%bool eqn:A in Look;[|discriminate Look].
apply Bool.andb_true_iff in A as[_ Shape];apply bool_decide_spec in Shape.
inversion Shape as[|p1 v1 ps1 vs1 E1 T1];subst.
inversion T1 as[|p2 v2 ps2 vs2 E2 T2];subst.
inversion T2 as[|p3 v3 ps3 vs3 E3 T3];subst.
inversion T3;subst.
destruct(YePz v1(eq_sym E1))as(d& ->);destruct(YePz v2(eq_sym E2))as(src& ->);destruct(YePz v3(eq_sym E3))as(n& ->).
exists d,src,n;exact Args.
Qed.
Example memcpy_empty_checked:preserves_key(strlit "evm_empty")12(strlit "memcpy")=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma Yg6o {F}(fin x z:state 64 F)args body ls rt r parent prev:mapped x ->YH parent ->w2n prev+104<=w2n parent -> (forall d src n,extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->w2n d+w2n n<=w2n prev/\w2n n+32<dimword 64/\w2n d+w2n n<=dimword 64) ->YM0 fin x parent prev ->QJ.entry_call x(strlit "memcpy")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YM0 fin z parent prev.
Proof.
intros M Fr Gp Site(W& (ew&Emp))Enter Run Flow.
pose proof Enter as(vs&_&Lk&_);rewrite(proj1 M)in Lk.
pose proof(YbL(strlit "evm_empty")12(strlit "memcpy")memcpy_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
destruct(Yg6n x args body ls rt(proj1 M)Enter)as(d&src&n&Av).
destruct(Site d src n Av)as(B&Nb&Db).
split;[|exists ew;rewrite Ge;exact Emp].
intros a A;rewrite<-(W a A).
apply(Yg6d x z args body ls rt r prev prev d src n(proj1 M)Enter Av Nb Db Run a).
pose proof(proj1(Yg6f parent prev a Fr Gp A))as Up;lia.
Qed.
End QbRM.
Module QbRN.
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
Import QPR Qr6 Qye QsH QaG Qaa Qao Qbn QZ SiteTracker QbR1 QJ QQ QT QN Qaq Qac Qbv Qcq Qc2 Quz Qzs Qag ProtectedGlobal Qcl.
Import QaP.
Import QJ7 QbI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yg6p {F}(en u:state 64 F)q args(rec parent prev fp:word 64):mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->memory en rec=panSem.Word parent ->YH parent ->let base:=Y8(memory en)parent 24 in let off:=Y8(memory en)rec 72 in let size:=Y8(memory en)rec 80 in(0<w2n size ->scratchStart<=w2n base/\ w2n base+w2n off<dimword 64) ->holds(suspended_output parent rec)(memory en) ->Yad en parent ->FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev ->w2n prev+104<=w2n parent -> (forall ds arm s len,lreach(Yh guestFn_finish_child)en Yef ds ->memory ds=memory en ->YE ds parent -> (arm=Yke \/arm=YlQ) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)en Ys8 s ->eval s(YlK 128)=Some(ValWord len) ->0<w2n len ->0<w2n size ->Yj s parent 24=Yj ds parent 24) ->lreach(Yh guestFn_finish_child)en q u ->YN q(strlit "memcpy")args ->forall d src n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord src;ValWord n] ->w2n d+w2n n<=w2n prev/\w2n n+32<dimword 64/\w2n d+w2n n<=dimword 64.
Proof.
intros M Cur Parent Fr base off size Fits Sus Buf Fpe FpP Gp Keep Site Here d src n Av.
destruct(YfrW en u q args Site Here)as(ds&arm&s&Dispatch&Mem&Active&Which&Run&Scope&Copy).
assert(Word:Yj en rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
pose proof(Active rec parent Cur Word)as Ev.
destruct(Yg5S en s rec off size Cur(Ybs _ _ _) (Ybs _ _ _)Scope)as(Off&Size).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Scope))as Ms.
destruct(YfrQ s u q args size(proj1 Ms)Size Copy Here d src n Av)as(len&Len&Min&Pos&Dst).
assert(Sz:0<w2n size)by lia;assert(Ln:0<w2n len)by lia.
pose proof(Keep ds arm s len Dispatch Mem Ev Which Run Scope Len Ln Sz)as Same.
assert(Es:YE s parent).
{ assert(K:keeps_key(strlit "ev")Ynd arm=true)by(destruct Which as[->| ->];vm_compute;reflexivity).
unfold YE;rewrite(Yap _ _(proj1 active_writer_table)(arm,ds) (Yda _ _ _ _(proj1 M)Dispatch)K None s Run);exact Ev. }
assert(Cell:Yj s parent 24=panSem.Word base).
{ rewrite Same;unfold Yj;rewrite Mem;apply(Ybs en parent 24). }
pose proof(Ye1 s parent 24 base Es(Ycm s parent 24 Ms Fr ltac:(lia)eq_refl)Cell)as Base.
rewrite(Dst base off Base Off);destruct(Fits Sz)as(Low&Fit).
destruct Sus as(_&_& [Z|Win]);[exfalso;unfold size in Sz;rewrite Z in Sz;cbn in Sz;lia|].
unfold Yad in Buf;cbv zeta in Buf;destruct Buf as(fp' &Fp' &Lo&Lc&Bc).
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
End QbRN.
Module QbRO.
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
Import Qbv Qr6 Quz Qzs QC0 Qau.
Import QT QN Qao QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 QaU SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import alignment.
Import list.
Import alist.
Import QT QN QaP Qao QaG Qer QaI FrameIterationWork QJ Qab.
Import Qo0 SiteEm QiY PlacedSites Qro HandlerFam3 Qul QiQ CoreSites2 Qn5 CoreSites3 Qbb QaU.
Import asm.
Import Qj6 Qke.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import QaU.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM Qcq.
Import QCH Qkq LowCells QJn.
Import Qbv QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QvH QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import Qau QEc.
Import Qiq QSz QaT QjZ QCy QRp.
Import Qj6 Qdu QpX.
Import QRT ProtectedGlobal Qat.
Import Qb5f Q9O QaP Qbv Q9u Qb5g Qb5h QaN.
Import SiteTracker Qr6 QCz.
Import QG QT QN QQ Qfx QaG QaI QJ Qa5 QaR Qab.
Import Qao FrameIterationWork.
Import Qer Qcw QaU Qkc QcF Qbs Qae Q2i QQ3 QcK.
Import SiteTracker.
Import QtQ QQ3 QT QN Qao QaG QQ Qbb QbY QuP QE7.
Import Qto QwH QvR Qcq Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yg6q {F}(ds a c:state 64 F)(parent prev hp ew:word 64):mapped ds ->YE ds parent ->YH parent ->YrO ds parent prev ->Yn ds hp ->FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew) ->evaluate(Yir,ds)=(None,a) ->parent_fields ds a parent ->evaluate(YoL,a)=(None,c) ->mapped c/\YE c parent/\YrO c parent prev/\Yn c hp/\FLOOKUP(globals c)(strlit "evm_empty")=Some(ValWord ew).
Proof.
intros M Ev Fr Room Hp Emp Roll Pa Acc.
pose proof(YI _ _ _ _ Roll M)as Ma;pose proof(YI _ _ _ _ Acc Ma)as Mc.
pose proof(pre_keys Yir _ _ _(proj1 M)ltac:(cbn;tauto)Roll)as Ka.
pose proof(pre_keys YoL _ _ _(proj1 Ma)ltac:(cbn;tauto)Acc)as Kc.
pose proof(YfRL a c parent None(proj1 Ma)(YJc _ _ _ Ka Ev)Fr Acc)as Pc.
pose proof(YfRI _ _ _ _ Pa Pc)as Pac.
split;[exact Mc|split;[exact(YJc _ _ _(YfRY _ _ _ Ka Kc)Ev)|split;[exact(YfRP _ _ _ _ Pac Room)|split]]].
- unfold Yn;rewrite(YfRX YoL _ _ _(proj1 Ma)(or_intror eq_refl)Acc),(YfRX Yir _ _ _(proj1 M)(or_introl eq_refl)Roll);exact Hp.
- exact(YfRZ _ _ _(YfRY _ _ _ Ka Kc)Emp).
Qed.
  Lemma Yg6r {F}(fin x z:state 64 F)args body ls rt r parent prev hp:mapped x ->YH parent ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord parent) ->YrO x parent prev ->Yn x hp ->w2n hp<=scratchStart ->YM0 fin x parent prev ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YM0 fin z parent prev.
Proof.
intros M Fr Gp Low Ev Room Hp Hpl Wk Enter Run Flow.
destruct Room as[Z|(rd&cp&A&B&C)].
- exact(Yg6g fin x z args body ls rt r parent prev(Y8(memory x)parent 144)(n2w 0)hp M Fr Gp Low Ev(Ybs _ _ _)Z(or_introl eq_refl)Hp Hpl Wk Enter Run Flow).
- exact(Yg6g fin x z args body ls rt r parent prev rd cp hp M Fr Gp Low Ev A B(or_intror C)Hp Hpl Wk Enter Run Flow).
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
Import QT QN Qa2 QaP Qao Qaa Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qaa QbL.
Import Qa2 RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 QaU SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3 Qex Qvj.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN Qa2 QaP Qao Qaa Qer QaI FrameIterationWork QJ Qab.
Import Qo0 SiteEm QiY PlacedSites Qro HandlerFam3 Qul QiQ CoreSites2 Qn5 CoreSites3 Qbb QaU.
Import Qnw.
Import asm.
Import Qj6 Qke.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN Qa2 QaP Qao.
Import Qaa Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QbL.
Import QaU.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qex Qvj Qnw Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qex Qkq.
Import Qeg Qa2.
Import Classical.
Import QbJ Qkz QeN Qex Qom.
Import QvH QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import Qau QEc.
Import Qiq QSz QaT QjZ QCy QRp.
Import Qj6 Qdu QpX.
Import QRT ProtectedGlobal Qat.
Import Qb5f Q9O QaP Q9u Qb5g Qb5h QaN.
Import SiteTracker Qr6 QCz.
Import QG QT QN QQ QbL Qfx QaI QJ Qa5 QaR Qab.
Import Qao Qaa FrameIterationWork.
Import Qer Qcw QaU Qkc QcF Qbs Q2i QQ3 Qnw QcK.
Import QbL SiteTracker.
Import QtQ QQ3 QT QN Qao QQ Qbb Qa2 QbY QuP QE7 Qnw.
Import QwH QbRI QbRG QvR QbEi QqN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yg6s {F}(s t:state 64 F)(ev ew:word 64)ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord(n2w 0)) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->YH ev ->evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,Yg6a ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Emp Fr E a Ha.
unfold Yh in E;cbn[guestFn_set_retdata body]in E.
destruct(YMQ _ _ _ _ _ E)as[E1|(m&E1&E2)].
- apply YcIB in E1.
destruct(YMQ _ _ _ _ _ E1)as[Es|(m1&Es&E1')]; [destruct(Yg6b 144 _ _ _ _ _ a Es Ev(Ydgd _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yg6b 144 _ _ _ _ _ a Es Ev(Ydgd _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_&M1&_&G1&_).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(YMQ _ _ _ _ _ E1')as[Es2|(m2&Es2&E2')]; [destruct(Yg6b 152 _ _ _ _ _ a Es2 Ev1(YXw _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yg6b 152 _ _ _ _ _ a Es2 Ev1(YXw _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_&M2&_&G2&_).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(YMQ _ _ _ _ _ E2')as[Es3|(m3&Es3&E3')]; [destruct(Yg6b 216 _ _ _ _ _ a Es3 Ev2(YXw _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(Yg6b 216 _ _ _ _ _ a Es3 Ev2(YXw _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_&M3&_&_&_).
destruct(Ydgb _ _ _ _ E3')as(Mt&_);rewrite Mt,M3,M2,M1;reflexivity.
- exfalso;destruct(YdNd _ _ _ _ E1)as(g1&G1& [(_&Ex)|(Z&_)]).
+destruct(seq_none _ _ _ _ Ex)as(x1&_&Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2&_&Ex2);destruct(seq_none _ _ _ _ Ex2)as(x3&_&Ex3);destruct(Ydgb _ _ _ _ Ex3)as(_&N);exact(N eq_refl).
+cbn[eval]in G1;rewrite Ln in G1;vm_compute in G1;injection G1 as<-;vm_compute in Z;discriminate Z.
Qed.
  Lemma Yg6t {F}(fin x z:state 64 F)body ls rt r cur child parent prev:mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord cur) ->(cur=child \/cur=parent) ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->YM0 fin x parent prev ->QJ.entry_call x(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YM0 fin z parent prev.
Proof.
intros M Ev Which FrC FrP Gc Gp(W& (ew&Emp))Enter Run Flow.
pose proof Enter as(vs&_&Lk&_);rewrite(proj1 M)in Lk.
pose proof(YbL(strlit "evm_empty")12(strlit "set_retdata")retdata_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
destruct(YfUg x _ body ls rt(proj1 M)Enter)as(p&nv&Am& -> &Ln).
assert(Nv:nv=n2w 0).
{ cbn in Am;destruct(FLOOKUP(locals x)(strlit "empty"))as[h|];cbn in Am;[injection Am as _ Nv;exact(eq_sym Nv)|discriminate Am]. }
subst nv;set(en:=set_locals ls(dec_clock x))in*.
assert(Ez:empty_word z)by(exists ew;rewrite Ge;exact Emp).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- split;[|exact Ez];intros a A;rewrite<-(W a A).
assert(Off:Yg6a cur a).
{ destruct Which as[-> | ->].
- pose proof(Yg6X child prev parent a FrP Gc Gp A)as Hi.
pose proof FrC as(Lc&Hc&_);change(w2n child+280<=2965299200)in Hc.
intros k K1 K2 E;apply(f_equal(@w2n 64))in E;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(proj2(Yg6f parent prev a FrP Gp A)). }
assert(Frc:YH cur)by(destruct Which as[-> | ->];assumption).
exact(Yg6s en z cur ew rv(proj1 M)Ev Ln Emp Frc Run a Off).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yk2 _(YkB 4)(Yh guestFn_set_retdata)ltac:(vm_compute;reflexivity)en z _(proj1 M)Run).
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
Import QPR SiteTracker QE7 QeN QEQ Qex Qr6 Qjk Qzs QZ Qao Qaq QN QT QJ QrP QU.
Import QTG QiV Qab.
Import QSg Quz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yg6u {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "rollback_child_access")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yef ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/exists ds,lreach(Yh guestFn_finish_child)e Yef ds/\memory ds=memory e/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\ u=ds/\q=Yir.
Proof.
intros R Here.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Rl2|(w3z&Arm&P3&R3)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(Y1k _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y1k _ _ _ _ SetEv)as(Mev&Lev).
pose proof(Ymr(strlit "kind")YcA eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>pose proof(YfrT sn mid gwz Test Message Create)as Same end.
destruct(YfrZ _ _ _ _ SetRec)as(_&Krec).
destruct(YfrZ _ _ _ _ SetEv)as(_&Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(YfrV _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(YfrU e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
+destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here| |exfalso;pose proof(Yf0 _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->);split;[reflexivity|rewrite Eq;reflexivity].
+destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf0 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(Yf0 _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
Qed.
Lemma Yg6v {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "rollback_child_access")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yef ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->exists sn mid ds v,lreach(Yh guestFn_finish_child)e YcA sn/\Yl sn=Yl e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcA,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e Yef ds/\memory ds=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\ u=set_var(strlit "empty")v ds/\q=Yir.
Proof.
intros R Here(ds0&w0z&D0&T0&C0).
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(Yfrl e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as<-;rewrite C0 in Rb,Pb.
destruct(Y1k _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y1k _ _ _ _ SetEv)as(Mev&Lev).
destruct(YfrZ _ _ _ _ SetRec)as(_&Krec).
destruct(YfrZ _ _ _ _ SetEv)as(_&Kev).
pose proof(Ymr(strlit "parent")YcA eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>lazymatch type of P with lreach _ _ _ ?d=>assert(Front:lreach(Yh guestFn_finish_child)e YcA sn/\Yl sn=Yl e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcA,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e Yef d/\memory d=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k)); [|destruct Front as(F1&F2&F3&F4&F5&F6&F7&F8);adv Pb Rb Here;lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(YfrV _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(YfrU e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here| |exfalso;pose proof(Yf0 _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->);split;[reflexivity|rewrite Eq;reflexivity].
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf0 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(Yf0 _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
Qed.
End QbRQ.
Module QbRR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa2 QaP Qao Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaA Qap.
Import Qa2 RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 QaU Qbw SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN QU Qa2 QaP Qao Qer QaI FrameIterationWork QJ Qab.
Import Qo0 SiteEm QiY PlacedSites Qro HandlerFam3 Qul QiQ CoreSites2 Qn5 CoreSites3 Qbb QaU.
Import asm.
Import Qj6 Qke.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qa2 QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qap QaA QaU.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb Qbw SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg Qa2.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QvH QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import Qau QEc.
Import Qiq QSz QaT QjZ QCy QRp.
Import Qbw Qj6 Qdu QpX.
Import QRT ProtectedGlobal Qat.
Import Qb5f Q9O QaP Q9u Qb5g Qb5h QCh QaN.
Import SiteTracker Qr6 QCz.
Import QG QT QN QQ Qfx QaI QJ Qa5 Qap QaA QaR Qab QU.
Import Qao FrameIterationWork.
Import Qer Qcw QaU Qkc QcF Qbs Q2i QQ3 QcK.
Import QtQ.
Import QQ3 Qbb QuP.
Import QPR SiteTracker QE7 QeN Qr6 Qzs.
Import QTG QG Qau Qa7 Qab QdP QaR Qap QaA QfC Qqm QJ.
Import QbY Qa2 QT QN QU QjF QbJ QrT QlW Qao Qa6.
Import MessageFields.
Import QGW QQ.
Import QbRG QvR QiV Q7o Qaz3 QCh Qbw QqN QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Example rollback_empty_checked:preserves_key(strlit "evm_empty")12(strlit "rollback_child_access")=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma Yg6w {F}(fin x z:state 64 F)args body ls rt r child parent prev:mapped x ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->extra.OPT_MMAP(eval x)args=Some[ValWord child] ->YqJ x child ->YM0 fin x parent prev ->QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YM0 fin z parent prev.
Proof.
intros M FrC FrP Gc Gp Args Ready(W& (ew&Emp))Enter Run Flow.
pose proof Enter as(vs&A0&Lk&_);rewrite(proj1 M)in Lk.
pose proof(YbL(strlit "evm_empty")12(strlit "rollback_child_access")rollback_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
assert(Fn:FLOOKUP Yi(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm& ->).
rewrite A0 in Args;injection Args as Hm;subst m.
set(en:=set_locals ls(dec_clock x))in*.
assert(Ch:Ya en(strlit "child")child)by exact Lm.
pose proof(Yfrr x en child eq_refl eq_refl eq_refl Ready)as Ready'.
pose proof(proj1(proj2 FrC))as HiC;change(w2n child+280<=2965299200)in HiC.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- split;[|exists ew;rewrite Ge;exact Emp].
intros a A;rewrite<-(W a A).
pose proof(Yg6X child prev parent a FrP Gc Gp A)as Hi.
destruct Ready' as[(A1&A2)|(hp&ac&st& (Ac&St&A20&S52&AR&SR&Away&_) &Floor)].
+destruct(YeWG en z child rv M Ch A1 A2 Run)as(_&Mem);exact(Mem a).
+destruct(YaD YF(Yh guestFn_rollback_child_access)en)as(k&Wk).
destruct(YeW7 en z child hp ac st rv k M Ch Floor ltac:(change(dimword 64)with 18446744073709551616;lia)Ac St A20 S52 AR SR Away Run Wk)as(_&_&_&Wr).
apply Wr;intros[I|I].
*pose proof(YeWK en hp ac AR a I);lia.
*pose proof(YeWK en hp st SR a I);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yk2 _(YkB 4)(Yh guestFn_rollback_child_access)ltac:(vm_compute;reflexivity)en z _(proj1 M)Run).
Qed.
End QbRR.
Module QbRS.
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
Import QPR SiteTracker QE7 QeN QEQ Qex Qr6 Qjk Qzs QZ Qao Qaq QN QT QJ QrP QU.
Import QTG QiV Qab.
Import Ql8 QSg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yg6x {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "incorporate_child_on_success")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yef ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/exists ds,lreach(Yh guestFn_finish_child)e Yef ds/\memory ds=memory e/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\ u=ds/\q=Ydl.
Proof.
intros R Here.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Rl2|(w3z&Arm&P3&R3)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(Y1k _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y1k _ _ _ _ SetEv)as(Mev&Lev).
pose proof(Ymr(strlit "kind")YcA eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>pose proof(YfrT sn mid gwz Test Message Create)as Same end.
destruct(YfrZ _ _ _ _ SetRec)as(_&Krec).
destruct(YfrZ _ _ _ _ SetEv)as(_&Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(YfrV _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(YfrU e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
+destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf0 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(Yf0 _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
+destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here| |exfalso;pose proof(Yf0 _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->);split;[reflexivity|rewrite Eq;reflexivity].
Qed.
Lemma Yg6y {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "incorporate_child_on_success")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yef ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->exists sn mid ds v,lreach(Yh guestFn_finish_child)e YcA sn/\Yl sn=Yl e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcA,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e Yef ds/\memory ds=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\ u=set_var(strlit "empty")v ds/\q=Ydl.
Proof.
intros R Here(ds0&w0z&D0&T0&C0).
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(Yfrl e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as<-;rewrite C0 in Rb,Pb.
destruct(Y1k _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y1k _ _ _ _ SetEv)as(Mev&Lev).
destruct(YfrZ _ _ _ _ SetRec)as(_&Krec).
destruct(YfrZ _ _ _ _ SetEv)as(_&Kev).
pose proof(Ymr(strlit "parent")YcA eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>lazymatch type of P with lreach _ _ _ ?d=>assert(Front:lreach(Yh guestFn_finish_child)e YcA sn/\Yl sn=Yl e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcA,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e Yef d/\memory d=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k)); [|destruct Front as(F1&F2&F3&F4&F5&F6&F7&F8);adv Pb Rb Here;lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(YfrV _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(YfrU e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf0 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(Yf0 _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here| |exfalso;pose proof(Yf0 _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->);split;[reflexivity|rewrite Eq;reflexivity].
Qed.
End QbRS.
Module QbRT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qad Qab QU Qaa QZ Qh8 Qhl.
Import lemmas.
Import QaD.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX Qaf Qac QbJ Qbb Qha Qau Qa7 Qbs QaG QaP QaA Qao QiN QPw QaMf Ql8 Qad.
Import QBW QmX QdM Qag Qcl ProtectedGlobal QY.
Import Qam Qap Q85 QsH QaMe Q4d Q9e QaD Qaz Qlg QbAM QD2.
Import SourceSemantics Parameters.
Import QT QN QU QQ QdP.
Import asm.
Import Qp5 Qap QaA Qam Qa6 QlW QsH.
Import QiN QZ Qa3 QJ QY Qao Qaa QaP QPw.
Import Qlg Qac Qbn QaMf ProtectedGlobal Qag Qcl QaG Ql8.
Import Qae Qad Q85 QBW.
Import QRs QbAX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition union_site:=match Yvg with panLang.Seq _(panLang.Seq p _)=>p|_=>panLang.Skip end.
Local Lemma discard_clock_live {F}(b z:state 64 F)f args:evaluate(panLang.Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.
  Theorem Yg6z {F}(start s t:state 64 F)parent hp rv(P:footprint):mapped start ->YH parent ->YE start parent ->Yn start hp ->w2n hp<=w2n Yy -> (forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->P(parent+n2w 88)%w -> (forall a,P a ->a<>(parent+n2w 96)%w) ->Yvy start P ->reached Ydl start YWi s ->Yje s parent P ->evaluate(YWi,s)=(Some(panSem.Return rv),t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Hi Band Pub Away Union At Own Run.
destruct(YbNY _ _ _ _ _ _ _ _ _ At Run)as(v1&u1&_&A1&B1&Mt).
destruct(YbNY _ _ _ _ _ _ _ _ _ A1 B1)as(v2&u2&_&A2&B2&M1).
destruct(YbNY _ _ _ _ _ _ _ _ _ A2 B2)as(v3&u3&_&A3&B3&M2).
destruct(YbNY _ _ _ _ _ _ _ _ _ A3 B3)as(v4&u4&_&A4&B4&M3).
lazymatch type of B4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq Yo0 Yvg,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached Ydl start(Seq Yo0 Yvg)entry)in A4.
destruct(YdE Yo0 Yvg _ _ _ ltac:(intros a b v E;exact(YfQ Yo0 eq_refl a b _ E))B4)as(mid&Loop&Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.
destruct(Yf7f start entry mid parent hp P M Fr Ev Hp Hi Band Pub ALoop Own Loop)as(_&Keep).
pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(YcY _ _ _ _ _ _ Tail)as(b&Store&Next).
assert(Check:keeps_key(strlit "ev")Ynd Ydl=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check ATail))Ev)as Emid.
pose proof(YaL7 _ _ _ _ _ _(YdJ mid _ parent 96 Emid)Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(YaE union_site(panLang.Return(panLang.Const(n2w 0)))_ _ _ eq_refl Next)as(z&Call&End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply YpX in End;subst u4.
destruct(YaD YF union_site b)as(j&W).
destruct(YCQ _ _ _ _ _ Call W)as(vs&fn&ls&sh&val&fin&k&Args&Look&Body&_& -> &_).
assert(Enter:QJ.entry_call b(strlit "htab_union_into") (match union_site with panLang.Call _ _ es=>es|_=>[]end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yh guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b(strlit "htab_union_into")(strlit "dst")(strlit "src")_ _ _ _ _ ltac:(discriminate)Fn(YJ _ _(proj1 M)_ _ AU)Enter)as(-> &dst&src&D&S).
set(en:=set_locals ls(dec_clock b))in*.
assert(AUbody:reached Ydl start(Yh guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).
assert(Words:forall a,P a ->memory fin a=memory en a).
{ destruct(Union en dst src AUbody D S)as[Empty|[Sets|[(ceiling&Record&Small&Region)|(okeys&onodes&oord&ocap&size&stride&Ready&Inside)]]].
- rewrite(YcMX en fin src val S Empty Body);auto.
- exact(YcMp en fin dst val P(path_mapped _ _ _ _ M AUbody)D Sets Body).
- exact(Yf6Z en fin src dst ceiling val P(path_mapped _ _ _ _ M AUbody)Record Small S D Region Body).
- intros a Pa;destruct(Inside a Pa)as(High&Ap).
destruct(Yf5V en fin dst okeys onodes oord ocap size stride val(path_mapped _ _ _ _ M AUbody)D Ready Body)as(_&_&Keep').
exact(Keep' a High Ap). }
intros a Read;rewrite Mt,M1,M2,M3;change(memory fin a=memory s a);rewrite(Words a Read);change(memory b a=memory s a);rewrite Cell by exact(Away a Read);exact(Keep a Read).
Qed.
Theorem Yg70 {F}(s en z:state 64 F)parent child hp rv(P:footprint):mapped s ->reached Ydl s(Yh guestFn_incorporate_child_on_success)en ->YH parent ->w2n child+280<=w2n parent ->YE s parent ->YE en parent ->Ya en(strlit "child")child ->Yn s hp ->w2n hp<=w2n Yy ->(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->P(parent+n2w 88)%w ->(forall a,P a ->YBX parent a/\a<>(parent+n2w 96)%w) ->Yje en parent P ->Yvy s P ->evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->forall a,P a ->memory z a=memory en a.
Proof.
intros M Visit Fr Gap Ev Evc Ch Hp Hi Band Pub Away Own Union Call.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:YaLH parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YbNU en z parent child rv(proj1 Me)Evc Ch Sep)as(u&last&Cut&Back&Cu&Credit&At&Prefix).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(Ycm en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(Yf6H en u parent P Fr Prefix Own)as Owned.
pose proof(Yg6z s u last parent hp rv P M Fr Ev Hp Hi Band Pub(fun a I=>proj2(Away a I))Union(reached_trans _ _ _ _ _ _ Visit At)Owned Cut)as Keep.
intros a A;rewrite Back,(Keep a A),(Prefix a(proj1(Away a A)));reflexivity.
Qed.
End QbRT.
Module QbRU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qad Qab QU Qaa Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QbJ Qbb Qha Qau Qa7 Qbs QaG QaP Qao QPw Ql8 Qad.
Import QBW QaU ProtectedGlobal.
Import QD2.
Import SourceSemantics Parameters.
Import QT QN QU QQ QaZ QdP.
Import asm.
Import Qp5 QlW.
Import Qa3 QPw Ql8 QBW QRs.
Import QT QN QU Qao QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import Qaa.
Import Qa2 RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 QaU Qad Qbw SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import list.
Import alist.
Import QT QN QU Qa2 QaP Qao Qaa QaG Qer QaI FrameIterationWork QJ Qab.
Import Qo0 SiteEm QiY PlacedSites Qro HandlerFam3 Qul QiQ CoreSites2 Qn5 CoreSites3 Qbb QaU.
Import Qj6 Qke.
Import panSem.
Import SourceSemantics.
Import Base.
Import QT QN QU Qa2 QaP Qao.
Import Qaa QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import QaU.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb Qbw SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg Qa2.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QvH QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import Qau QEc.
Import Qiq QSz QaT QjZ QCy QRp.
Import Qbw Qj6 Qdu QpX.
Import QRT ProtectedGlobal Qat.
Import Qb5f Q9O QaP Q9u Qb5g Qb5h QaN.
Import SiteTracker Qr6 QCz.
Import QG QT QN QQ Qfx QaG QaI QJ Qa5 QaR Qab QU.
Import Qao Qaa FrameIterationWork.
Import QaZ Qer Qcw QaU Qkc QcF Qbs Qae Qad Q2i QQ3 QcK.
Import QtQ.
Import QQ3 Qbb QuP.
Import QPR SiteTracker QE7 QeN Qzs.
Import QTG QG Qae QaZ Qau Qa7 Qab QdP QaR Qqm QJ.
Import QbY Qa2 QaG QT QN QU QbJ QrT QlW Qa6.
Import MessageFields.
Import QGW QQ Qad QiV QaP Qaa QjF QfC Qao Qr6.
Import QbRT QwH QvR QPw Ql8 QBW QRs Qbw QqN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yz3(parent prev a:word 64):=parent_watch parent prev a \/a=(parent+n2w 88)%w.
Lemma Yg71(parent prev a:word 64):YH parent ->w2n prev+104<=w2n parent ->Yz3 parent prev a ->YBX parent a/\a<>(parent+n2w 96)%w.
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
  Lemma Yg72 {F}(fin x z:state 64 F)args body ls rt r child parent prev hp:mapped x ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->YE x parent ->Yn x hp ->w2n hp<=w2n Yy ->extra.OPT_MMAP(eval x)args=Some[ValWord child] ->reached Ydl x(Yh guestFn_incorporate_child_on_success)(set_locals ls(dec_clock x)) ->Yje(set_locals ls(dec_clock x))parent(Yz3 parent prev) ->Yvy x(Yz3 parent prev) ->YM0 fin x parent prev ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YM0 fin z parent prev.
Proof.
intros M FrC FrP Gc Gp Low Act Hp Hl Args Reach Own Union(W& (ew&Emp))Enter Run Flow.
pose proof Enter as(vs&A0&Lk&_);rewrite(proj1 M)in Lk.
pose proof(YbL(strlit "evm_empty")12(strlit "incorporate_child_on_success")incorp_empty_checked vs body ls rt Lk(set_locals ls(dec_clock x))z r(proj1 M)Run)as Ge.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm& ->).
rewrite A0 in Args;injection Args as Hm;subst m.
set(en:=set_locals ls(dec_clock x))in*.
assert(Ch:Ya en(strlit "child")child)by exact Lm.
pose proof FrP as(Lp&_&_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- split;[|exists ew;rewrite Ge;exact Emp].
intros a A;rewrite<-(W a A).
refine(Yg70 x en z parent child hp rv(Yz3 parent prev)M Reach FrP ltac:(lia)Act Act Ch Hp Hl _(or_intror eq_refl) (fun b B=>Yg71 parent prev b FrP Gp B)Own Union Run a(or_introl A)).
intros b[B| ->];right;[pose proof(proj1(Yg6f parent prev b FrP Gp B));lia|].
rewrite Yo by(pose proof(proj1(proj2 FrP));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yk2 _(YkB 8)(Yh guestFn_incorporate_child_on_success)ltac:(vm_compute;reflexivity)en z _(proj1 M)Run).
Qed.
End QbRU.
Module QbRV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaq QN QT QfK Qdu Qbf Qaj Qab QG QQ QJ QpX Qac.
Import Qw8 Q9g QOW QiV QCy QfU SiteTracker.
Open Scope N_scope.
  Definition Yg73 f:=finish_allow f&&negb(bool_decide(f=strlit "state_restore")) &&negb(bool_decide(f=strlit "create_finish")).
Definition Yg74 p:=YebA YebC p&&negb(YZB(strlit "create_finish")p).
Example suffix_checked:Ye9 Yg74(YFM Yg73)YNh=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Section SuffixEffects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,Yl y=Yl x ->P x ->P y.
Local Lemma lexical_handled_call f args tag key h:tag=strlit "EvmErr" ->YhQ root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args)f args ->ProofBatch0063.QfU.Yxm root start P h ->ProofBatch0063.QfU.Yxm root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args).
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
Hypothesis global:forall k e,k=strlit "ev" \/k=strlit "cur_cont" ->ProofBatch0063.QfU.Yxm root start P(Assign Global k e).
Hypothesis store:forall de dv,YebB(panLang.Store de dv)=true ->ProofBatch0063.QfU.Yxm root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,Yg73 f=true ->YN site f args ->YhQ root start P site f args.
Local Lemma checked_finish_phrase leaf q: (forall p,leaf p=true ->ProofBatch0063.QfU.Yxm root start P p) ->Ye9 leaf(YFM Yg73)q=true ->ProofBatch0063.QfU.Yxm root start P q.
Proof.
intros Leaves Check s r z Route Live E Flow.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Route))as Ms.
refine(YET q s P leaf(YFM Yg73)Ms(fun x y _=>transfer x y)_ _ Check r z Live E Flow).
- intros p H x o t At;apply(Leaves p H x o t(Yqu _ _ _ _ _ _ Route At)).
- intros site f args Ok Here x body ls rt o t At Own En R Fin.
pose proof(Yqu _ _ _ _ _ _ Route At)as Path.
apply orb_true_iff in Ok as[Read|Write];[|exact(calls site f args Write Here x body ls rt o t Path Own En R Fin)].
pose proof(proj1(path_mapped _ _ _ _ M(Yaa _ _ _ _ Path)))as C.
destruct En as(vs&_&Lookup&_);rewrite C in Lookup.
destruct(evaluate_invariants _ _ _ _ R)as(D&_&B&_).
exact(transfer x t(Yb2 5 f Read vs body ls rt Lookup(set_locals ls(dec_clock x))t o C R)D B Own).
Qed.
Local Lemma lexical_read p:base_leaf p=true ->ProofBatch0063.QfU.Yxm root start P p.
Proof.
intros Read x r z At L E _;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
apply(transfer x z);[|exact D|exact B|exact L].
exact(YdA _(Yb2 5)p Read x z r(proj1(path_mapped _ _ _ _ M(Yaa _ _ _ _ At)))E).
Qed.
Theorem Yg75:ProofBatch0063.QfU.Yxm root start P YNh.
Proof.
refine(checked_finish_phrase Yg74 _ _ suffix_checked).
intros p Pass;unfold Yg74 in Pass;apply andb_true_iff in Pass as(Test&NC).
destruct(YebD YebC p Test)as[B|[(k&e& -> &K)|[(e& ->)|(tag&key&h&f&args& -> &Tg& -> &H)]]].
- exact(lexical_read p B).
- exact(global k e K).
- intros x r z At L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;match goal with|-P ?z=>exact(framed x z eq_refl L)end.
- exfalso;cbn[YZB]in NC;rewrite bd_true in NC by reflexivity;discriminate NC.
Qed.
End SuffixEffects.
End QbRV.
Module Q73.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao Qfx QaI QJ Qa5 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbr QaX Qcw Qeg.
Import ProtectedGlobal.
Section Deposit.
Context {F:Type}(start:state 64 F)(child:word 64)(out:result 64).
Let root:=Yh guestFn_create_finish.
Hypothesis M:mapped start.
Hypothesis Fr:YH child.
End Deposit.
End Q73.
Module QbRW.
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
Import Qiq Qa7 QJ Qab QbLn Qaxd.
Local Abbreviation direct_set off key value:=(panLang.Call(Some(None,None))(strlit "jset")[YeJQ off;key;value]).
End QbRW.
Module QnN.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import Qez QaC Qbk Qat QZ QT QU Qqa Qaa QaK QQ Qha QgS Qab QaL Qar Qau QaT Qae Qa0 QcI.
Import QXd Q68.
Open Scope N_scope.
Definition Yfr {F}(s:state 64 F)base off bytes key:=exists hp row,Yn s hp/\Yao s base off(Yq row) /\ YaR s hp row/\Yav row=bytes/\YJ2 hp row key.
Lemma YoG {F}(s t:state 64 F)base off bytes key:Yl t=Yl s ->Yfr s base off bytes key ->Yfr t base off bytes key.
Proof.
intros Frame(hp&row&Ptr& (Domain&Slot) &Ready&Size&Query).
exists hp,row;split.
- change(Yn(Yl t)hp);rewrite Frame;exact Ptr.
- split.
+split.
*change(memaddrs(Yl t)(base+n2w off)%w);rewrite Frame;exact Domain.
*change(Yj(Yl t)base off=Word(Yq row));rewrite Frame;exact Slot.
+exact(conj(YiF s t hp row Frame Ready) (conj Size Query)).
Qed.
Section RuntimeMark.
Context {F}(s t en fin:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region) (msg fence first:word 64)(owner:message_table_owner)(spec:record_table) (record_bytes bytes:N)(key:word 64)(ret:panSem.v 64).
Local Abbreviation R:=(fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation base:=(owner_record owner bs tx msg).
Local Abbreviation Query:=(fun st=>Yfr st base(record_offset spec)bytes key).
Lemma Yg76:List.In spec(owner_rows owner) ->YS bs pl rows n bo arr tx log builder fence first base record_bytes ->record_offset spec+8<=record_bytes ->mapped s ->R s ->Query s ->Yl en=Yl s ->Yl t=Yl fin -> (forall tab,Yao s base(record_offset spec)tab ->Ya en(strlit "t")tab) ->Ya en(strlit "key")key ->Ya en(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->R t/\Query t.
Proof.
intros Member Own FieldFit Map Tables Key Entry Exit T K V Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
assert(EnMap:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
destruct(YoG s en base(record_offset spec)bytes key Entry Key)as(h&item&Heap&Slot&Ready&Width&Pos).
assert(PtrE:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
unfold Yn in PtrE,Heap;rewrite PtrE in Heap;injection Heap as<-.
assert(Tab:Ya en(strlit "t")(Yq item)).
{ apply T;change(Yao(Yl s)base(record_offset spec)(Yq item)).
rewrite<-Entry;exact Slot. }
destruct(Yf0R en fin bs pl rows n bo arr tx log builder msg fence first owner spec item hp key(n2w 1)ret(Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member(proj2 Slot)Ready PtrE Al Limit Pos EnMap Tab K V Run)as(stop&target&Next&Span&Repeat&Address&Size&Done&TablesF&Keep).
split;[exact(Ycr fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit TablesF)|].
apply(YoG fin t base(record_offset spec)bytes key Exit).
exists stop,target;split;[exact Next|split;[split|exact(conj Done(conj(eq_trans Size Width)Repeat))]].
- rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot).
- rewrite Address;unfold Yj;rewrite(Keep base record_bytes _ Own);[exact(proj2 Slot)|].
unfold YA.
destruct(Bounds base record_bytes Own)as(_&_&End).
rewrite Yo by(pose proof(w2n_lt hp);lia).
lia.
Qed.
End RuntimeMark.
Theorem Yg77 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec name bytes key:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in List.In spec tx_rows ->record_offset spec+8<=72 ->mapped s ->R s ->Yfr s tx(record_offset spec)bytes key ->Ya s(strlit name)key ->evaluate(Yd5(record_offset spec)name,s)=(None,t) ->R t/\Yfr t tx(record_offset spec)bytes key.
Proof.
intros R Member FieldFit Map Tables Key Addr Run.
destruct(Key)as(hp&row&Ptr&Slot&Ready&Size&Query).
pose proof Tables as(h&old&fresh&warm&H&Al&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&Rest).
destruct(YlX s t(record_offset spec)name tx(Yq row)key(proj1 Map)Ts Slot Addr Run)as(en&fin&ret&T&K&V&Entry&Body&Exit).
refine(Yg76 s t en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields spec 72 bytes key ret Member _ FieldFit Map Tables _ Entry Exit _ K V Body).
- left;right;split;reflexivity.
- exists hp,row;exact(conj Ptr(conj Slot(conj Ready(conj Size Query)))).
- intros tab Other;change(Yao s tx(record_offset spec)tab)in Other.
pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-;exact T.
Qed.
Theorem Yg78 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t/\Yfr t bs 72 20 key.
Proof.
intros R Map Tables Query Addr Run.
destruct(Query)as(hp&row&Ptr&Slot&Ready&Size&Key).
pose proof Tables as(h&old&fresh&warm&H&Al&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Rest).
destruct(YpK s t bs(Yq row)ret(proj1 Map)Bs Slot Run)as(en&fin&value&target&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
refine(Yg76 s t en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaJ 80 20 key value Member _ ltac:(vm_compute;discriminate)Map Tables _ Entry Exit _ K V Body).
- left;left;left;split;reflexivity.
- exists hp,row;exact(conj Ptr(conj Slot(conj Ready(conj Size Key)))).
- intros tab Other;change(Yao s bs 72 tab)in Other.
pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-;exact T.
Qed.
Lemma Yg79 {F}(s:state 64 F)base off bytes key hp item:Yn s hp ->Yao s base off(Yq item) ->YaR s hp item ->Yav item=bytes ->alignment.aligned 3 key ->bytes<=24 ->w2n key+24<=w2n hp ->Yau(fun b len=>b=key/\len=24)item ->Yfr s base off bytes key.
Proof.
intros Ptr Slot Row Size Align Width Room Apart.
exists hp,item;refine(conj Ptr(conj Slot(conj Row(conj Size _)))).
exact(Yebs hp item key 3 Align ltac:(rewrite Size;exact Width)Room Apart).
Qed.
End QnN.
Module QbRX.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qat Qez QaD QcQ QT QU QQ Qod QQb QgS QJ Qab QaL QN QaT QaC QnN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_tail:=(YnA(Yh guestFn_get_account_optional)).
Import Q7Z Qkd Qb1 Qajg QzY QgS Qao.
Section OptionalRows.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:builder_region.
Variables msg fence first child:word 64.
Local Abbreviation RT:=(fun s:state 64 F=>Yam s bs pl rows n bo arr tx log builder msg fence first).
Definition Yg7A(s:state 64 F):=RT s/\Ybi s child msg/\YDY s child.
Lemma Yg7B(s t:state 64 F):Yl t=Yl s ->Yg7A s ->Yg7A t.
Proof.
intros Frame(R&Links&Rows);split;[exact(Ycr s t _ _ _ _ _ _ _ _ _ _ _ _ Frame R)|split].
- exact(Yoq s t _ _(f_equal(@memory _ _)Frame)Links).
- exact(YVv s t child(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)Rows).
Qed.
Lemma Yg7C(s:state 64 F):Yg7A s ->Yf1D s child/\YDY s child.
Proof.
intros(R&Links&Warm);split;[|exact Warm]. unfold Yf1D;exists bs,tx,msg,fence,first,(YS bs pl rows n bo arr tx log builder fence first).
exact(conj R Links).
Qed.
Definition Yg7D(s:state 64 F)key:=account_key_phase true s tx key \/Yfr s tx 8 20 key.
Lemma Yg7E phase(s t:state 64 F)key:YH child ->mapped s ->Yg7A s ->(account_key_phase phase s tx key \/Yfr s tx 8 20 key) ->Ya s(strlit "addr")key ->evaluate(Yd5 8 "addr",s)=(None,t) ->Yg7A t/\(phase=true ->account_key_phase false t tx key \/Yfr t tx 8 20 key).
Proof.
intros Fr M(R&Links&floor&a&b&Room&Warm)Phase Key Mark.
assert(Step:RT t/\(phase=true ->account_key_phase false t tx key \/Yfr t tx 8 20 key)).
{ destruct Phase as[Old|Resident].
- destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key R Old M Key Mark)as(Rt&Next);split;[exact Rt|intro E;left;exact(Next E)].
- destruct(Yg77 s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" 20 key(or_introl eq_refl)ltac:(vm_compute;discriminate)M R Resident Key Mark)as(Rt&Post).
split;[exact Rt|intro;right;exact Post]. }
destruct Step as(Rt&Next).
destruct(YFu s bs pl rows n bo arr tx log builder msg fence first child floor a b R Warm(proj1 Links)(proj2 Links))as(h&H&Al&Fit&At).
set(row:=Build_record_table 8 20 24 32).
pose proof(YdB7 s t bs pl rows n bo arr tx log builder msg fence first h child a b row key "addr" M R H Fr At(proj1 Links)(proj2 Links)(or_introl eq_refl)Key Mark)as W.
pose proof(Ydbz s t bs pl rows n bo arr tx log builder msg fence first row "addr" key child R(or_introl eq_refl)M Key Mark Fr Links)as L.
split;[split;[exact Rt|split;[exact L|exists h,a,b;auto]]|exact Next].
Qed.
Theorem Yg7F(Q:state 64 F->Prop)(s t:state 64 F)key rv: (forall u v,Yl v=Yl u ->Q u ->Q v) -> (forall u v,mapped u ->Yg7A u ->Ya u(strlit "addr")key ->evaluate(Yd5 8 "addr",u)=(None,v) ->Q u ->Q v) ->Q s ->YH child ->mapped s ->Yg7A s ->Yg7D s key ->Ya s(strlit "addr")key -> (forall en last v,reached(Yh guestFn_get_account_optional)s block_lookup_tail en ->Q en ->Ya en(strlit "addr")key ->Yg7A en ->evaluate(block_lookup_tail,en)=(Some(panSem.Return v),last) ->Yg7A last) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->Yg7A t.
Proof.
intros FrameQ MarkQ Qs Fr M Tables Phase Key Block Run.
pose proof(reached_root(Yh guestFn_get_account_optional)s)as At.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaE(Yd5 8 "addr")optional_tail s t rv eq_refl Run)as(u&Mark&Tail).
destruct(Yg7E true s u key Fr M Tables Phase Key Mark)as(Ru&Next).
pose proof(YED s u key Key Mark)as Ku.
assert(Visit:reached(Yh guestFn_get_account_optional)s optional_tail u).
{ eapply reached_child;[exact At|apply(seq_right_run(Yd5 8 "addr")optional_tail s u Mark)]. }
destruct(YyX _ _ u t key rv Visit(proj1(YI _ _ _ _ Mark M))Ku Tail)as[Same|(m&z&last&v&Km&Frame&Again&Site&Ev&End)].
- exact(Yg7B u t Same Ru).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact(YI _ _ _ _ Mark M)).
assert(Pm:account_key_phase false m tx key \/Yfr m tx 8 20 key).
{ destruct(Next eq_refl)as[Old|Resident];[left;exact(account_key_phase_frame false u m tx key Frame Old)|right;exact(YoG u m tx 8 20 key Frame Resident)]. }
destruct(Yg7E false m z key Fr Mm(Yg7B u m Frame Ru)Pm Km Again)as(Rz&_).
pose proof(MarkQ m z Mm(Yg7B u m Frame Ru)Km Again(FrameQ u m Frame(MarkQ s u M Tables Key Mark Qs)))as Qz.
exact(Yg7B last t End(Block z last v Site Qz(YED m z key Km Again)Rz Ev)).
Qed.
End OptionalRows.
End QbRX.
Module QbRY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QQb QcQ QjH Qez QJ Qab QaT QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition optional_tail:=YnA(Yh guestFn_get_account_optional).
Import Qod QbRX.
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
Import Qbw QaG QJ QN QT Qao Qcd QQ ProtectedGlobal QcK Qj6 SiteTracker Qaq QZ.
Import panSem.
Import Qj6 Qdu QG QfU QpX Qbj.
Import QRT QOW QQ3 QaG QN QT Qac QQ QZ ProtectedGlobal Qaq Qat Qcd Qae Qad Qab Qao.
Import Qb5f Q9O QaP Qbv Q9u Qb5g Qb5h QaN QcK Q2i QJ.
Import SiteTracker Qr6 Qjk QCz.
Import lemmas.
Import QT QN Qao QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import QZ Qaq Qbj Qac Qef.
Import Qcd RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 Qad Qbw SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import alignment.
Import alist.
Import QG QT QN QQ QZ Qfx QaG QaI QJ Qa5 QaR Qab.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Qae Qad Q2i QQ3 Qcd QcK QOW Qac Qaq Qbj.
Import extra.
Import QOW QfU QtQ.
Import QbRG QR0 QvR QQ3 QAJ.
Import QPR QTG SiteTracker QE7 QeN Qr6 Qjk Quz Qzs Ql8 QC0 QZ QsH Qao QaG Qaq Qef QQ Qae QN QT QJ Qac Qbv Qab.
Import Q4i Qto Qj6 Qke.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN Qcd QaP Qao.
Import QZ QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qaq Qbj Qac.
Import Qef Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb Qbw SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qbv QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT QyL Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QbJ Qkz Qom.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau QEc.
Import Qiq QSz QaT QjZ QCy QRp QRT QcK Qdu Qbs Qae.
Import Qcd Qer QaI FrameIterationWork Qab.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 Qad QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg.
Import QPR Qr6 Qye QsH QaG Qao QZ SiteTracker QbR1 QJ QQ QT QN Qaq Qac Qbv Qzs ProtectedGlobal.
Import QaP QJ7 QbI QbRK QbRL QbRM QbRN QbR4 QbRO QbRP QAJ Qto Q4i QbRQ QbRR QHU Quz Qbw QbRS QbRU Ql8 QBW QRs.
Import QbRV QvR QbRH QiV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition Yg7G f:=Yg73 f=true/\Ydx Yesr f<>true/\Yesu f<>true/\f<>strlit "frame_exception".
Theorem Yg7H {F}(fin:state 64 F)child rec parent prev:mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent -> (forall site f args,Yg73 f=true ->YN site f args ->YhQ(Yh guestFn_finish_child)fin(fun z=>YM0 fin z parent prev)site f args) ->ProofBatch0063.QfU.Yxm(Yh guestFn_finish_child)fin(fun z=>YM0 fin z parent prev)YNh.
Proof.
intros M Ev Cur Mp FrC FrP Gc Gp Calls.
apply(Yg75(Yh guestFn_finish_child)fin(fun z=>YM0 fin z parent prev)M).
- intros x y E _ _(W&Em);split.
+intros a A;rewrite(f_equal fst E:memory y=memory x);exact(W a A).
+destruct Em as(w&Ew);exists w;rewrite(f_equal snd E:globals y=globals x);exact Ew.
- intros x y E(W&Em);split.
+intros a A;change(memory(Yl y)a=memory fin a);rewrite E;exact(W a A).
+destruct Em as(w&Ew);exists w;change(FLOOKUP(globals(Yl y))(strlit "evm_empty")=Some(ValWord w));rewrite E;exact Ew.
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
Theorem Yg7I {F}(fin:state 64 F)child rec parent prev:mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent -> (forall site f args,Yg7G f ->YN site f args ->YhQ(Yh guestFn_finish_child)fin(fun z=>YM0 fin z parent prev)site f args) ->ProofBatch0063.QfU.Yxm(Yh guestFn_finish_child)fin(fun z=>YM0 fin z parent prev)YNh.
Proof.
intros M Ev Cur Mp FrC FrP Gc Gp Rest.
apply(Yg7H fin child rec parent prev M Ev Cur Mp FrC FrP Gc Gp).
intros site f args Pick Here x body ls rt r z At Px Enter Run Flow.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct(classic(Ydx Yesr f=true))as[H|NH].
{ destruct(YfPw fin x _ child rec parent(proj1 M)Ev Cur Mp At)as[Ex|Ex].
- exact(Yg6Y fin x z f args body ls rt r child child parent prev H Mx Ex(or_introl eq_refl)FrC FrP Gc Gp Px Enter Run Flow).
- exact(Yg6Y fin x z f args body ls rt r parent child parent prev H Mx Ex(or_intror eq_refl)FrC FrP Gc Gp Px Enter Run Flow). }
destruct(classic(Yesu f=true))as[Rl|NR].
{ exact(Yg6Z fin x z f args body ls rt r parent prev Rl Mx Px Enter Run Flow). }
destruct(classic(f=strlit "frame_exception"))as[->|NE].
{ exfalso;exact(Yfri fin x site args At Here). }
exact(Rest site f args(conj Pick(conj NH(conj NR NE)))Here x body ls rt r z At Px Enter Run Flow).
Qed.
Theorem Yg7J {F}(fin:state 64 F)child rec parent prev rd cp hp ew base sp cap fp:mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->Yj fin rec 0=panSem.Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->Yg1 fin parent ->Yj fin parent 144=panSem.Word rd ->Yj fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->Yj fin parent 8=panSem.Word base ->Yj fin parent 16=panSem.Word sp ->Yj fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) -> (0<w2n(Y8(memory fin)rec 80) ->scratchStart<=w2n(Y8(memory fin)parent 24) /\ w2n(Y8(memory fin)parent 24)+w2n(Y8(memory fin)rec 72)<dimword 64) ->holds(suspended_output parent rec)(memory fin) ->Yad fin parent ->FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev -> (forall ds arm s len,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->YE ds parent -> (arm=Yke \/arm=YlQ) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin Ys8 s ->eval s(YlK 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Y8(memory fin)rec 80) ->Yj s parent 24=Yj ds parent 24) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->evaluate(Yir,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->evaluate(Ydl,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcA sn ->Yl sn=Yl fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yg1 mid parent/\YrO mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yef ds ->evaluate(Yir,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yef ds ->evaluate(Ydl,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall site f args,Yg7G f ->f<>strlit "stack_push" ->f<>strlit "memcpy" ->YN site f args ->YhQ(Yh guestFn_finish_child)fin(fun z=>YM0 fin z parent prev)site f args) ->ProofBatch0063.QfU.Yxm(Yh guestFn_finish_child)fin(fun z=>YM0 fin z parent prev)YNh.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge Rest.
apply(Yg7I fin child rec parent prev M Ev Cur Mp FrC FrP Gc Gp).
intros site f args(Allow&NH&NR&NE)Here x body ls rt r z At Px Enter Run Flow.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct(classic(f=strlit "stack_push"))as[->|NP].
{ destruct(Yg6l fin x site args rec parent prev rd cp hp ew M Cur Word FrP Placed R144 R216 Old Low Gp Hp Hpl Emp Roll Merge Creation CRoll CMerge At Here)as(Act&H16).
exact(Yg6m fin x z args body ls rt r parent prev base sp cap Mx FrP Gp B0 S0 C0 Room Lim Below Side Act H16 Px Enter Run Flow). }
destruct(classic(f=strlit "memcpy"))as[->|NM].
{ exact(Yg6o fin x z args body ls rt r parent prev Mx FrP Gp(Yg6p fin x site args rec parent prev fp M Cur Mp FrP Fits Sus Buf Fpe FpP Gp Keep At Here)Px Enter Run Flow). }
exact(Rest site f args(conj Allow(conj NH(conj NR NE)))NP NM Here x body ls rt r z At Px Enter Run Flow).
Qed.
Theorem Yg7K {F}(fin:state 64 F)child rec parent prev rd cp hp ew base sp cap fp:mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->Yj fin rec 0=panSem.Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->Yg1 fin parent ->Yj fin parent 144=panSem.Word rd ->Yj fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->Yj fin parent 8=panSem.Word base ->Yj fin parent 16=panSem.Word sp ->Yj fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) -> (0<w2n(Y8(memory fin)rec 80) ->scratchStart<=w2n(Y8(memory fin)parent 24) /\ w2n(Y8(memory fin)parent 24)+w2n(Y8(memory fin)rec 72)<dimword 64) ->holds(suspended_output parent rec)(memory fin) ->Yad fin parent ->FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev -> (forall ds arm s len,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->YE ds parent -> (arm=Yke \/arm=YlQ) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin Ys8 s ->eval s(YlK 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Y8(memory fin)rec 80) ->Yj s parent 24=Yj ds parent 24) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->evaluate(Yir,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->evaluate(Ydl,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcA sn ->Yl sn=Yl fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yg1 mid parent/\YrO mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yef ds ->evaluate(Yir,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yef ds ->evaluate(Ydl,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall site f args,Yg7G f ->f<>strlit "stack_push" ->f<>strlit "memcpy" ->f<>strlit "set_retdata" ->YN site f args ->YhQ(Yh guestFn_finish_child)fin(fun z=>YM0 fin z parent prev)site f args) ->ProofBatch0063.QfU.Yxm(Yh guestFn_finish_child)fin(fun z=>YM0 fin z parent prev)YNh.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge Rest.
assert(Rf:YrO fin parent prev)by(destruct Old as[->|L];[left;exact R216|right;exists rd,cp;auto]).
apply(Yg7J fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge).
intros site f args Fr0 NP NM Here x body ls rt r z At Px Enter Run Flow.
destruct(classic(f=strlit "set_retdata"))as[->|NR];[|exact(Rest site f args Fr0 NP NM NR Here x body ls rt r z At Px Enter Run Flow)].
destruct(Yg5p fin x site args At Here)as[Kind|(ds&Pds&Mem&EvF&Keys&Pre)].
- destruct(Yg5r fin x site args At Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8&Pre).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid&Roommid& (hpm&Hpm&Hplm) &_).
set(xs:=set_var(strlit "empty")v ds)in*.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ F5))as Ms.
assert(Mxs:mapped xs)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YE xs parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals xs)k=FLOOKUP(globals mid)k)by exact F8.
assert(Roomx:YrO xs parent prev)by exact(YfRk mid xs parent prev F6 Roommid).
assert(Csn:code sn=Yi)by(change(code(Yl sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals xs)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Yg5l sn mid None Csn F4);change(FLOOKUP(globals(Yl sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yn xs hpm)by(unfold Yn;rewrite Kx;[exact Hpm| |];intro X;vm_compute in X;discriminate X).
destruct Pre as[(a&b&c&Ea&Eb&Ec& -> &Hq)|(a&Ea& -> &Hq)].
+assert(Acc:evaluate(YoL,a)=(None,c)).
{ unfold YoL;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(Yg6q xs a c parent prev hpm ew Mxs Evx FrP Roomx Hpx Empx Ea(CRoll ds v a F5 Ea)Acc)as(Mc&Evc&Rc&Hc&_).
exact(Yg6r fin c z args body ls rt r parent prev hpm Mc FrP Gp Low Evc Rc Hc Hplm Px Enter Run Flow).
+rewrite Hq,creation_set_retdata_shape in Here;destruct Here as(_& <-).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Ma.
destruct(YfPw fin a site child rec parent(proj1 M)Ev Cur Mp At)as[Ea'|Ea'].
*exact(Yg6t fin a z body ls rt r child child parent prev Ma Ea'(or_introl eq_refl)FrC FrP Gc Gp Px Enter Run Flow).
*exact(Yg6t fin a z body ls rt r parent child parent prev Ma Ea'(or_intror eq_refl)FrC FrP Gc Gp Px Enter Run Flow).
- pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Pds))as Mds.
assert(Evds:YE ds parent)by exact(EvF rec parent Cur Word).
assert(Rds:YrO ds parent prev)by exact(YfRk fin ds parent prev Mem Rf).
assert(Hds:Yn ds hp)by(unfold Yn;rewrite Keys;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Eds:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Keys;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Pre as[(a&b&c&Ea&Eb&Ec& -> &Hq)|(a&Ea&Pa& -> &Hq)].
+assert(Acc:evaluate(YoL,a)=(None,c)).
{ unfold YoL;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(Yg6q ds a c parent prev hp ew Mds Evds FrP Rds Hds Eds Ea(Roll ds a Pds Mem Ea)Acc)as(Mc&Evc&Rc&Hc&_).
exact(Yg6r fin c z args body ls rt r parent prev hp Mc FrP Gp Low Evc Rc Hc Hpl Px Enter Run Flow).
+destruct(Merge ds a Pds Mem Ea)as(Pa' &hp' &Hp' &Hpl').
pose proof(pre_keys Ydl _ _ _(proj1 Mds)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YI _ _ _ _ Ea Mds)as Ma.
exact(Yg6r fin a z args body ls rt r parent prev hp' Ma FrP Gp Low(YJc _ _ _ Ka Evds)(YfRP _ _ _ _ Pa' Rds)Hp' Hpl' Px Enter Run Flow).
Qed.
Theorem Yg7L {F}(fin:state 64 F)child rec parent prev rd cp hp ew base sp cap fp:mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->Yj fin rec 0=panSem.Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->Yg1 fin parent ->Yj fin parent 144=panSem.Word rd ->Yj fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->Yj fin parent 8=panSem.Word base ->Yj fin parent 16=panSem.Word sp ->Yj fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) -> (0<w2n(Y8(memory fin)rec 80) ->scratchStart<=w2n(Y8(memory fin)parent 24) /\ w2n(Y8(memory fin)parent 24)+w2n(Y8(memory fin)rec 72)<dimword 64) ->holds(suspended_output parent rec)(memory fin) ->Yad fin parent ->FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev -> (forall ds arm s len,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->YE ds parent -> (arm=Yke \/arm=YlQ) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin Ys8 s ->eval s(YlK 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Y8(memory fin)rec 80) ->Yj s parent 24=Yj ds parent 24) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->evaluate(Yir,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->evaluate(Ydl,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcA sn ->Yl sn=Yl fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yg1 mid parent/\YrO mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yef ds ->evaluate(Yir,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yef ds ->evaluate(Ydl,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->YqJ fin child -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcA sn ->Yl sn=Yl fin ->evaluate(YcA,sn)=(None,mid) ->YqJ mid child) -> (forall site f args,Yg7G f ->f<>strlit "stack_push" ->f<>strlit "memcpy" ->f<>strlit "set_retdata" ->f<>strlit "rollback_child_access" ->YN site f args ->YhQ(Yh guestFn_finish_child)fin(fun z=>YM0 fin z parent prev)site f args) ->ProofBatch0063.QfU.Yxm(Yh guestFn_finish_child)fin(fun z=>YM0 fin z parent prev)YNh.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC Rest.
apply(Yg7K fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge).
intros site f args Fr0 NP NM NRd Here x body ls rt r z At Px Enter Run Flow.
destruct(classic(f=strlit "rollback_child_access"))as[->|NRb];[|exact(Rest site f args Fr0 NP NM NRd NRb Here x body ls rt r z At Px Enter Run Flow)].
destruct(Yg6u fin x site args At Here)as[Kind|(ds&Pds&Mem&EvF&Keys& -> &Hq)].
- destruct(Yg6v fin x site args At Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8& -> &Hq).
rewrite Hq in Here;unfold Yir,Y6B in Here;destruct Here as(_& <-).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ F5))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:FLOOKUP(locals(set_var(strlit "empty")v ds))(strlit "child")=Some(ValWord child)).
{ cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YU5 fin ds F5);exact Ev. }
assert(Args:extra.OPT_MMAP(eval(set_var(strlit "empty")v ds))[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite Chx;reflexivity).
assert(Csn:code sn=Yi)by(change(code(Yl sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Rx:YqJ(set_var(strlit "empty")v ds)child).
{ apply(Yfrr mid _ child).
- exact F6.
- assert(Msn:mapped sn)by(split;[exact Csn|change(memaddrs(Yl sn)=ordinaryDomain);rewrite F2;exact(proj2 M)]).
change(memaddrs ds=memaddrs mid);rewrite(proj2 Md),(proj2(YI _ _ _ _ F4 Msn));reflexivity.
- change(be ds=be mid);rewrite(reached_byte_order _ _ _ _(Yaa _ _ _ _ F5)),(evaluated_byte_order _ _ _ _ F4).
change(be fin=be(Yl sn));rewrite F2;reflexivity.
- exact(ReadyC sn mid F1 F2 F4). }
exact(Yg6w fin _ z _ body ls rt r child parent prev Mx FrC FrP Gc Gp Args Rx Px Enter Run Flow).
- rewrite Hq in Here;unfold Yir,Y6B in Here;destruct Here as(_& <-).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Pds))as Md.
assert(Args:extra.OPT_MMAP(eval ds)[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite(YU5 fin ds Pds),Ev;reflexivity).
assert(Rd:YqJ ds child)by(apply(Yfrr fin ds child Mem);[exact(eq_trans(proj2 Md)(eq_sym(proj2 M)))|exact(reached_byte_order _ _ _ _(Yaa _ _ _ _ Pds))|exact ReadyFin]).
exact(Yg6w fin ds z _ body ls rt r child parent prev Md FrC FrP Gc Gp Args Rd Px Enter Run Flow).
Qed.
Theorem Yg7M {F}(fin:state 64 F)child rec parent prev rd cp hp ew base sp cap fp:mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->Yj fin rec 0=panSem.Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->Yg1 fin parent ->Yj fin parent 144=panSem.Word rd ->Yj fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->Yj fin parent 8=panSem.Word base ->Yj fin parent 16=panSem.Word sp ->Yj fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) -> (0<w2n(Y8(memory fin)rec 80) ->scratchStart<=w2n(Y8(memory fin)parent 24) /\ w2n(Y8(memory fin)parent 24)+w2n(Y8(memory fin)rec 72)<dimword 64) ->holds(suspended_output parent rec)(memory fin) ->Yad fin parent ->FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev -> (forall ds arm s len,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->YE ds parent -> (arm=Yke \/arm=YlQ) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin Ys8 s ->eval s(YlK 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Y8(memory fin)rec 80) ->Yj s parent 24=Yj ds parent 24) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->evaluate(Yir,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->evaluate(Ydl,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcA sn ->Yl sn=Yl fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yg1 mid parent/\YrO mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yef ds ->evaluate(Yir,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yef ds ->evaluate(Ydl,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->YqJ fin child -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcA sn ->Yl sn=Yl fin ->evaluate(YcA,sn)=(None,mid) ->YqJ mid child) -> (forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Ydl x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->Yje(set_locals ls(dec_clock x))parent(Yz3 parent prev) /\Yvy x(Yz3 parent prev)) -> (forall site f args,Yg7G f ->f<>strlit "stack_push" ->f<>strlit "memcpy" ->f<>strlit "set_retdata" ->f<>strlit "rollback_child_access" ->f<>strlit "incorporate_child_on_success" ->YN site f args ->YhQ(Yh guestFn_finish_child)fin(fun z=>YM0 fin z parent prev)site f args) ->ProofBatch0063.QfU.Yxm(Yh guestFn_finish_child)fin(fun z=>YM0 fin z parent prev)YNh.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB Rest.
apply(Yg7L fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC).
intros site f args Fr0 NP NM NRd NRb Here x body ls rt r z At Px Enter Run Flow.
destruct(classic(f=strlit "incorporate_child_on_success"))as[->|NI];[|exact(Rest site f args Fr0 NP NM NRd NRb NI Here x body ls rt r z At Px Enter Run Flow)].
assert(HlL:w2n Yy=scratchStart)by reflexivity.
destruct(Yg6x fin x site args At Here)as[Kind|(ds&Pds&Mem&EvF&Keys& -> &Hq)].
- destruct(Yg6y fin x site args At Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8& -> &Hq).
destruct(Creation sn mid F1 F2 F3 F4)as(_&_& (hpm&Hpm&Hplm) &_).
rewrite Hq in At,Here;unfold Ydl in Here;destruct Here as(_& <-).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ F5))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:FLOOKUP(locals(set_var(strlit "empty")v ds))(strlit "child")=Some(ValWord child)).
{ cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YU5 fin ds F5);exact Ev. }
assert(Args:extra.OPT_MMAP(eval(set_var(strlit "empty")v ds))[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite Chx;reflexivity).
assert(Hpx:Yn(set_var(strlit "empty")v ds)hpm)by(unfold Yn;rewrite F8;[exact Hpm| |];intro X;vm_compute in X;discriminate X).
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs0&_&Lk0&_);rewrite(proj1 Mx)in Lk0;destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lk0)as(m0&_&_&Hb);subst body.
destruct(IncCB _ _ _ ls rt At Enter)as(Own&Union).
exact(Yg72 fin _ z _ _ ls rt r child parent prev hpm Mx FrC FrP Gc Gp Low(F7 rec parent Cur Word)Hpx ltac:(rewrite HlL;exact Hplm)Args(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ Enter))Own Union Px Enter Run Flow).
- rewrite Hq in At,Here;unfold Ydl in Here;destruct Here as(_& <-).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Pds))as Md.
assert(Args:extra.OPT_MMAP(eval ds)[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite(YU5 fin ds Pds),Ev;reflexivity).
assert(Hds:Yn ds hp)by(unfold Yn;rewrite Keys;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs0&_&Lk0&_);rewrite(proj1 Md)in Lk0;destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lk0)as(m0&_&_&Hb);subst body.
destruct(IncCB _ _ _ ls rt At Enter)as(Own&Union).
exact(Yg72 fin ds z _ _ ls rt r child parent prev hp Md FrC FrP Gc Gp Low(EvF rec parent Cur Word)Hds ltac:(rewrite HlL;exact Hpl)Args(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ Enter))Own Union Px Enter Run Flow).
Qed.
  Theorem Yg7N {F}(fin:state 64 F)child rec parent prev rd cp hp ew base sp cap fp:mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->Yj fin rec 0=panSem.Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->Yg1 fin parent ->Yj fin parent 144=panSem.Word rd ->Yj fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->Yj fin parent 8=panSem.Word base ->Yj fin parent 16=panSem.Word sp ->Yj fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) -> (0<w2n(Y8(memory fin)rec 80) ->scratchStart<=w2n(Y8(memory fin)parent 24) /\ w2n(Y8(memory fin)parent 24)+w2n(Y8(memory fin)rec 72)<dimword 64) ->holds(suspended_output parent rec)(memory fin) ->Yad fin parent ->FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev -> (forall ds arm s len,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->YE ds parent -> (arm=Yke \/arm=YlQ) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin Ys8 s ->eval s(YlK 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Y8(memory fin)rec 80) ->Yj s parent 24=Yj ds parent 24) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->evaluate(Yir,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->evaluate(Ydl,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcA sn ->Yl sn=Yl fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yg1 mid parent/\YrO mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yef ds ->evaluate(Yir,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yef ds ->evaluate(Ydl,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->YqJ fin child -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcA sn ->Yl sn=Yl fin ->evaluate(YcA,sn)=(None,mid) ->YqJ mid child) -> (forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Ydl x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->Yje(set_locals ls(dec_clock x))parent(Yz3 parent prev) /\Yvy x(Yz3 parent prev)) ->ProofBatch0063.QfU.Yxm(Yh guestFn_finish_child)fin(fun z=>YM0 fin z parent prev)YNh.
Proof.
intros M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB.
apply(Yg7M fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB).
intros site f args(Allow&NH&NR&NE)NP NM NRd NRb NI Here.
exfalso;unfold Yg73,finish_allow in Allow.
apply andb_true_iff in Allow as(Allow&Nc);apply andb_true_iff in Allow as(Allow&Ns).
apply existsb_exists in Allow as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn in In;repeat destruct In as[<-|In];try contradiction;first[apply NH;vm_compute;reflexivity|apply NR;vm_compute;reflexivity|vm_compute in Ns;discriminate Ns|vm_compute in Nc;discriminate Nc].
Qed.
End QbRZ.
Module QbRa.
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
Import QT QN QU QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qa1 Qa6 QlW.
Local Opaque evaluate.
Import QZ QjF QfC.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qc1 Qr6 QEN Qjk QrP Qsu QJ Qaz Qcw Q9e Qaj.
Lemma Yg7O {F} root(start:state 64 F)key sh e q(s t:state 64 F)ret:reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return ret),t) ->exists x u,eval s e=Some x/\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return ret),u) /\Yx t=Yx u.
Proof.
intros At Run;destruct(YbNY _ _ _ _ _ _ _ _ _ At Run)as(x&u&X&Visit&B&M).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(y&v&Y&Body& ->);rewrite X in Y;injection Y as<-;rewrite B in Body;injection Body as<-;exists x,u;auto.
Qed.
Theorem Yg7P {F} (s t:state 64 F)child rec parent previous msg ret:code s=Yi ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->Yjd s rec parent previous(n2w 2)msg -> (forall en mid,reached finish_body s YcA en ->memory en=memory s ->globals en=globals s ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->evaluate(YcA,en)=(None,mid) ->Yj mid rec 8=panSem.Word previous) ->evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->exists en mid u last,reached finish_body s YcA en/\ memory en=memory s/\globals en=globals s/\ Ya en(strlit "kind")(n2w 2) /\Ya en(strlit "child")child/\ evaluate(YcA,en)=(None,mid) /\reached finish_body s Yef u/\ FLOOKUP(globals u) (strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord previous) /\ Ya u(strlit "child")child/\ Ya u(strlit "kind")(n2w 2) /\memory u=memory mid/\ evaluate(Yef,u)=(Some(panSem.Return ret),last) /\ Yx last=Yx t/\code u=code s/\memaddrs u=memaddrs s/\ FLOOKUP(globals u)(strlit "evm_empty")=FLOOKUP(globals mid)(strlit "evm_empty").
Proof.
intros Code Rec Child(Parent&Prev&Kind&Msg)Space E.
pose proof(reached_root finish_body s)as Path.
destruct(Yg7O _ _ _ _ _ _ _ _ _ Path E)as(r&z&R&Step&Body&M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(Yg7O _ _ _ _ _ _ _ _ _ Path Body)as(c&z' &C&Step&Body' &M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(Yg7O _ _ _ _ _ _ _ _ _ site E)as(val&z&V&Step&T&Mem);clear site;rename Step into site;lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YFv st rec i _ val H cell V)as Eq;subst val;clear H V end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path. restore_binding rec Body' 16 Kind Path. restore_binding rec Body' 40 Msg Path.
destruct(Yg7O _ _ _ _ _ _ _ _ _ Path Body')as(refund&rz&ReadRefund&Step&RefundBody&RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YFv st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(Yg7O _ _ _ _ _ _ _ _ _ Path Body')as(val&z&_&Step&T&Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\ Ya entry(strlit "kind") (n2w 2) /\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) =_=>change q with YcA in Body';destruct(YdE YcA rest entry _ _(YbM9 _ creation_prefix_returns)Body')as(mid&Pre&After);pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run _ _ _ _ Pre))as Visit end.
assert(Site:reached finish_body s YcA entry)by(exact(reached_child _ _ _ _ _ _ Path(seq_left_run _ _ _))).
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Ymr(strlit "rec")YcA eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ymr(strlit "parent")YcA eq_refl _ _ _ Pre I);exact P).
assert(Cm:Ya mid(strlit "child")child)by(unfold Ya;rewrite(Ymr(strlit "child")YcA eq_refl _ _ _ Pre I);exact Ch).
assert(Km:Ya mid(strlit "kind")(n2w 2))by(unfold Ya;rewrite(Ymr(strlit "kind")YcA eq_refl _ _ _ Pre I);exact K).
assert(Mid:Yj mid rec 8=panSem.Word previous).
{ exact(Space entry mid Site eq_refl eq_refl K Ch Pre). }
pose proof(evaluate_code_invariant _ _ _ _ Pre)as Cod;change(code mid=code s)in Cod.
pose proof(proj1(evaluate_invariants _ _ _ _ Pre))as Dom;change(memaddrs mid=memaddrs s)in Dom.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(YdE q rest mid _ _(YbM9 q eq_refl)After)as(u&SetEv&Next);pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ SetEv))as V1 end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite Pm in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as<-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(YdE q rest ps _ _(YbM9 q eq_refl)Next)as(d&SetRec&Dispatch);pose proof(reached_child _ _ _ _ _ _ V1(seq_right_run _ _ _ _ SetRec))as V2 end.
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e)as[v|]eqn:Read in SetRec end;[|discriminate SetRec].
pose proof(YFv _ rec 8 previous v Rm Mid Read)as ->.
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as<-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists entry,mid,ds,z end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
Qed.
End QbRa.
Module QbRb.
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
Import QJ QN QT Qao ProtectedGlobal QcK Qj6 SiteTracker.
Import panSem.
Import Qj6 Qdu QpX.
Import QRT QQ3 QyY QN QT ProtectedGlobal Qat Qab Qao.
Import Qb5f Q9O QaP Q9u Qb5g Qb5h QaN QcK Q2i QJ.
Import SiteTracker Qr6 Qjk QCz.
Import lemmas.
Import QT QN Qao Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import alignment.
Import alist.
Import QT QN Qfx QaI QJ Qa5 QaR Qab Qaz.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import extra.
Import QtQ.
Import QQ3.
Import QPR QTG SiteTracker QE7 QeN Qr6 Qjk Qzs Qao QN QT QJ Qab Qaz.
Import Qj6 Qke.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG Qaz QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel QGO LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import Qkz Qom.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau QEc.
Import Qiq QSz QaT QjZ QCy QRp QRT QcK Qdu Qbs.
Import Qer QaI FrameIterationWork Qab.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qj6.
Import QIe LinDom LinRel QGO.
Import QEg QPR QbR1 Qzs QaP QRs QrT QDB.
Import QwG Qn5 Qro QDv QGM ProtectedGlobal.
Import QO2 QPC Qof QbJ QBm.
Import QT QN QdP Qp5 Qa6 QlW.
Import QjF QfC Qao Qr6 QEN Qsu QJ Qaz Qcw.
Import QCH Qjk QbRa QiV SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yg7Q {F} name sh e p(s t last:state 64 F)value:evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->memory last=memory t/\clock last=clock t/\globals last=globals t ->exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\ (memory last=memory u/\clock last=clock u/\globals last=globals u).
Proof.
intros E H;destruct(YdFr _ _ _ _ _ _ _ E)as(v&u&Ev&Sh&Run& ->).
exists v,u;exact(conj Ev(conj Sh(conj Run H))).
Qed.
Ltac peel_decl P E Out:=let v:=fresh "v" in let u:=fresh "u" in let Ev:=fresh "Ev" in let Sh:=fresh "Sh" in let E2:=fresh "E" in let Out2:=fresh "Out" in destruct(Yg7Q _ _ _ _ _ _ _ _ E Out)as(v&u&Ev&Sh&E2&Out2);clear Out;rename Out2 into Out;let P2:=fresh "P" in pose proof(lrs _ _ _ _ _ _ P(l_dec _ _ _ _ _ _ Ev Sh))as P2;clear P E;rename P2 into P;rename E2 into E.
  Lemma Yg7R {F}(fin t:state 64 F)rv:evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->exists sn mid u,lreach(Yh guestFn_finish_child)fin YcA sn/\memory sn=memory fin/\globals sn=globals fin/\ Yl sn=Yl fin/\FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") /\ evaluate(YcA,sn)=(None,mid) /\lreach(Yh guestFn_finish_child)fin YNh mid/\ evaluate(YNh,mid)=(Some(panSem.Return rv),u) /\memory t=memory u/\clock t=clock u/\globals t=globals u.
Proof.
intros E.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)fin)as P.
unfold Yh in E;cbn[guestFn_finish_child body]in E.
match type of E with evaluate(?bd,_)=_=>change(lreach(Yh guestFn_finish_child)fin bd fin)in P end.
assert(Exit:memory t=memory t/\clock t=clock t/\globals t=globals t)by exact(conj eq_refl(conj eq_refl eq_refl)).
do 11 peel_decl P E Exit.
destruct Exit as(MExit&CExit&GExit).
lazymatch type of E with evaluate(Seq ?q ?r,?st)=_=>change q with YcA in E,P;change r with YNh in E,P end.
destruct(YdE YcA YNh _ _ _(YbM9 _ creation_prefix_returns)E)as(mid&Pre&After).
lazymatch type of Pre with evaluate(_,?st)=_=>exists st,mid end.
eexists;split;[exact(lrs _ _ _ _ _ _ P(l_seql _ _ _))|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|split;[exact Pre|split;[exact(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Pre))|split;[exact After|split;[exact MExit|split;[exact CExit|exact GExit]]]]]]]]]].
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals fin)(strlit "ev"));change(FLOOKUP(globals fin)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
Qed.
End QbRb.
Module QbRc.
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
Import QT QN QJ Qom.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qus QzU Qaf QaMh Qzs.
Definition Yg7S {F} root(start:state 64 F)(p:prog 64):=forall s,reached root start p s ->forall t exn,evaluate(p,s)<>(Some(Exception(strlit "EvmErr")exn),t).
Lemma Yg7T {F} root(start:state 64 F)p:code start=Yi ->@YEe F p ->Yg7S root start p.
Proof. intros Code Safe s At t x;exact(Safe s t x(YJ _ _ Code _ _ At)). Qed.
Lemma Yg7U {F} root(start:state 64 F)p q:Yg7S root start p ->Yg7S root start q ->Yg7S root start(Seq p q).
Proof.
intros A B s At t x E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]u]eqn:Run.
- injection E as -> ->;exact(A s(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))_ _ Run).
- exact(B u(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Run))_ _ E).
Qed.
Lemma Yg7V {F} root(start:state 64 F)g p q:Yg7S root start p ->Yg7S root start q ->Yg7S root start(If g p q).
Proof.
intros A B s At t x E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Site.
destruct(negb _)eqn:T in E;rewrite T in Site;[exact(A _ Site _ _ E)|exact(B _ Site _ _ E)].
Qed.
Lemma Yg7W {F} root(start:state 64 F)key sh exp p:Yg7S root start p ->Yg7S root start(Dec key sh exp p).
Proof. intros H s At t x E;destruct(YcMy _ _ _ _ _ _ _ _ _ At E)as(v&u&_&Site&B);exact(H _ Site _ _ B). Qed.
Lemma Yg7X {F} root(start:state 64 F)name key sh args q:code start=Yi ->@YbNh F name ->Yg7S root start q ->Yg7S root start(DecCall key sh name args q).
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
End QbRc.
Module QAm.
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
Import QT QN QJ Qom.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QlN Qaf QaMh Qzs QbRc QPZ QWP Qcw QQ Qao QzO Qba QaY Qa3.
Definition Yg7Y:list(exp 64):=[YZL 0;YZL 1;Var Local(strlit "av")].
Definition Yg7Z {F}(s:state 64 F):=forall arg u,List.In arg Yg7Y ->reached finish_body s(discard "stack_push"[arg])u ->exists ev,FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\YH ev/\YcML u ev/\Ybk u ev 16<1024.
Theorem Yg7a {F}(s t:state 64 F)exn:mapped s ->Yg7Z s ->evaluate(finish_body,s)<>(Some(Exception(strlit "EvmErr")exn),t).
Proof.
intros M Room;assert(C:code s=Yi)by exact(proj1 M).
assert(Push:forall arg,List.In arg Yg7Y ->Yg7S finish_body s(discard "stack_push"[arg])).
{ intros arg I u At last err E;destruct(Room arg u I At)as(ev&Ev&Geo&Bound&Free).
assert(Mu:mapped u)by(split;[exact(YJ _ _ C _ _ At)|rewrite(YbJ _ _ _ _ At);exact(proj2 M)]).
destruct(YcMM u last _ ev err Mu Geo Ev Bound E)as(Full&_);lia. }
enough(All:Yg7S finish_body s finish_body)by exact(All s(reached_root _ _)t exn).
unfold finish_body at 2;cbn[Yh guestFn_finish_child body].
Ltac finish_safe F C Push:=first[solve[apply Yg7T;[exact C|apply Yf1C]] |solve[apply Push;cbv[Yg7Y List.In YZL];tauto] |apply Yg7W;finish_safe F C Push|apply Yg7U;[finish_safe F C Push|finish_safe F C Push] |apply Yg7V;[finish_safe F C Push|finish_safe F C Push] |apply Yg7X;[exact C|apply(@YnQ F 16);vm_compute;reflexivity|finish_safe F C Push] |apply Yg7T;[exact C|apply(YA0 _(@YnQ F 16));vm_compute;reflexivity]].
finish_safe F C Push.
Qed.
End QAm.
Module QhA.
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
Import QO2 QG QPC Qof Qsu QbJ QaB Qao Qak QBm.
Import list.
Import Qr6 Qj5 QUU QEN Qada.
Import FrameIterationWork Qa5 QcX Qab Qcw QaB QdQ Qcn Qh7 Qer QJ QN QG QbU Qap QaA QT.
Import QqU QNM QaZ QaX Qgc QQ2 Ql3 Qge QgB QJ3.
  Lemma Yg7b {F}(s mid ep last:state 64 F):evaluate(Ye2,YaX s)=(None,mid) ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybq,mid)=(None,last) ->~Ya last(strlit "go")(n2w 0) ->evaluate(QdQ.epilogue_call,mid)=(None,ep) ->follows_route YwW YR s YmS(set_var(strlit "err2")(ValWord(n2w 0))ep).
Proof.
intros Sel Dn E Again Epi.
assert(On:eval mid YzZ=Some(ValWord(n2w 1)))by(cbn[YzZ Ybq YR Yh guestFn_run_frames body eval];rewrite Dn;reflexivity).
pose proof(branch_run YzZ YHO panLang.Skip mid _ On)as Arm1.
change(evaluate(If YzZ YHO panLang.Skip,mid)=(None,last))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite On in E;change(evaluate(YHO,mid)=(None,last))in E.
rewrite choose_child_shape in E;destruct(Ya1 _ _ _ _ E)as(z&Sk&Work);pose proof Sk as S0;rewrite evaluate_eqn in S0;injection S0 as<-.
destruct(Ya1 _ _ _ _ Work)as(ep' &Epi' &Do).
assert(Eq:ep'=ep)by(change(evaluate(QdQ.epilogue_call,mid)=(None,ep'))in Epi';congruence);subst ep'.
assert(K:exists w,eval ep YlE=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=false).
{ change(evaluate(If YlE YoN Yf8,ep)=(None,last))in Do.
rewrite evaluate_eqn in Do;cbn[evaluate_body]in Do.
destruct(eval ep YlE)as[[[w]| | ]|]eqn:G;try discriminate Do.
exists w;split;[reflexivity|].
destruct(negb(bool_decide(w=n2w 0)))eqn:B;[exfalso;apply Again;exact(YbMN _ _ Do)|reflexivity]. }
destruct K as(w&G&B).
pose proof(branch_run YlE YoN Yf8 ep w G)as Arm;rewrite B in Arm.
cbn[follows_route YwW].
exists(Seq Ye2 Ybq),(YaX s);split;[reflexivity|split;[apply dec_run with(val:=ValWord(n2w 0));reflexivity|]].
exists Ybq,mid;split;[reflexivity|split;[apply seq_right_run;exact Sel|]].
exists YHO,mid;split;[reflexivity|split;[exact Arm1|]].
exists(Seq QdQ.epilogue_call YWy),mid;split;[reflexivity|split;[apply seq_right_run;rewrite evaluate_eqn;reflexivity|]].
exists YWy,ep;split;[reflexivity|split;[apply seq_right_run;exact Epi|]].
exists Yf8,ep;split;[reflexivity|split;[exact Arm|]].
exists YHJ,(set_var(strlit "err2")(ValWord(n2w 0))ep);split;[reflexivity|split;[apply dec_run;reflexivity|]].
split;reflexivity.
Qed.
  Lemma Yg7c {F} root(start s t:state 64 F):code s=Yi ->reached root start YHJ s ->evaluate(YHJ,s)=(None,t) ->exists en,reached root start finish_body en/\child_run YHJ s finish_body en/\Yl en=Yl s/\ ((exists rv z,evaluate(finish_body,en)=(Some(panSem.Return rv),z) /\Yl t=Yl z/\clock t=clock z) \/ (exists exn z,evaluate(finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\YdC7 root start z t exn/\clock t<=clock z)).
Proof.
intros C At E;rewrite evaluate_eqn in E;cbn[YHJ evaluate_body extra.OPT_MMAP]in E.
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
Theorem Yg7d {F}(s t:state 64 F)k:code s=Yi ->evaluate(YR,s)=(None,t) ->Ymw t ->YbE s t k ->exists mid ep en,reached YR s Ybq mid/\Yl mid=Yl s/\evaluate(Ye2,YaX s)=(None,mid) /\ evaluate(QdQ.epilogue_call,mid)=(None,ep) /\ follows_route YwW YR s YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) /\ child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en/\ reached YR s finish_body en/\Yl en=Yl ep/\ ((exists rv z,evaluate(finish_body,en)=(Some(panSem.Return rv),z) /\Yl t=Yl z/\clock t=clock z) \/ (exists exn z,evaluate(finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\YdC7 YR s z t exn/\clock t<=clock z)).
Proof.
intros C Run On(mid&fin&j&Sel&Done&Frame&Finish&_&_).
destruct(YaD YF YR s)as(w&W).
destruct(YahQ _ _ _ _ _ _ _ Run W)as(v&last&b& [= <-] &Body&BW&End&_).
destruct(YQv _ _ _ _ _ Body BW)as(actual&jj&hh&Select&J&Fin&_).
change(evaluate(Ye2,YaX s)=(None,actual))in Select;rewrite Sel in Select;injection Select as<-.
change(evaluate(Ybq,mid)=(None,last))in Fin;rewrite Finish in Fin;injection Fin as<-.
assert(At:reached YR s Ybq mid)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run with(val:=ValWord(n2w 0));reflexivity]|apply seq_right_run;exact Sel]).
assert(Again:~Ya fin(strlit "go")(n2w 0)).
{ intro G;destruct On as(a&Test&Nonzero);rewrite End in Test;pose proof(Ycw s fin(strlit "done") (strlit "go")_ ltac:(discriminate)G)as Bad;cbn[Yaq eval]in Test;rewrite Bad in Test;injection Test as<-;contradiction. }
destruct(YbMU _ _ _ _ At Done Finish Again)as(ep&u&Epi&Hit&Call&Z).
assert(Cm:code mid=Yi)by(change(code(Yl mid)=Yi);rewrite Frame;exact C).
assert(Ce:code ep=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Epi)Cm)).
destruct(Yg7c _ _(set_var(strlit "err2")(ValWord(n2w 0))ep)u Ce Hit Call)as(en&Visit&Edge&Before&Result).
exists mid,ep,en;split;[exact At|split;[exact Frame|split;[exact Sel|split;[exact Epi|split;[exact(Yg7b s mid ep fin Sel Done Finish Again Epi)|split;[exact Edge|split;[exact Visit|split;[exact Before|]]]]]]]].
destruct Result as[(rv&z&Eval&Eq&Ck)|(exn&z&Raised& (h&last&CatchSite&He&Hlocal&Catch&Et) &Ck)].
- left;exists rv,z;split;[exact Eval|split;[rewrite End,Z;exact Eq|rewrite End,Z;exact Ck]].
- right;exists exn,z;split;[exact Raised|split;[exists h,last;split;[exact CatchSite|split;[exact He|split;[exact Hlocal|split;[exact Catch|rewrite End,Z;exact Et]]]]|rewrite End,Z;exact Ck]].
Qed.
End QhA.
Module QZl.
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
Import QaG QJ QN QT Qao QQ ProtectedGlobal QcK Qj6 QdX SiteTracker Qaq QZ.
Import panSem.
Import Qj6 Qdu QpX.
Import QRT QQ3 QaG QN QT QQ QZ ProtectedGlobal Qaq Qat Qab Qao.
Import Qb5f Q9O QaP Q9u Qb5g Qb5h QaN QdX Qch QcK Q2i QJ.
Import SiteTracker Qr6 QCz.
Import lemmas.
Import QT QN Qao QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QZ Qaq.
Import RunInvCont.
Import SiteEm QiY QdX PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaY QaP QoA Qbb Qo0 CoreSites3.
Import alignment.
Import alist.
Import QT QN QQ QZ Qfx QaG QaI QJ Qa5 QaR Qab.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK Qaq.
Import extra.
Import QtQ.
Import QQ3.
Import QPR QTG SiteTracker QE7 QeN Qr6 Qzs QZ Qao QaG Qaq QQ QN QT QJ Qab QdX.
Import Qj6 Qke.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import QZ QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qaq.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY QdX.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QaY QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qch Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf Qw8 QCz QHq.
Import Qj6 SiteTracker Qkq.
Import QZ Qeg QdX.
Import Classical.
Import QbJ Qkz Qom.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qch Qnr Qat Qha.
Import Qau.
Import Qiq QSz QaT QjZ QCy QRp QRT QcK Qdu Qw8 Qbs.
Import Qer QaI FrameIterationWork Qab.
Import QbY QuP QE7.
Import SiteEm QiY QdX PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaY QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR Qr6 QaG Qao QZ SiteTracker QbR1 QJ QQ QT QN Qzs ProtectedGlobal.
Import QaP QRs QiV Qbr Qaq QaX Qeg.
Import Q73 QbRb Qcw.
Import ffi.
Import QT QN QJ Qom QaMh Qzs QQ Qao Qa3 QZ.
Import Qch QCy Qcw QAm QzO Qw8 QaY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Fixpoint close(n:nat)(acc:list funname):list funname:=match n with O=>acc|S m=>close m(fold_left(fun a g=>fold_left(fun b f=>if existsb(fun h=>bool_decide(h=f))b then b else f::b)(callees(bodyof g))a)acc acc)end.
Definition finC:=close 12(callees finish_body).
Example finC_root_check:forallb(fun f=>existsb(fun h=>bool_decide(h=f))finC)(callees finish_body)=true.
Proof. vm_compute;reflexivity. Qed.
Example finC_closed_check:forallb(fun g=>forallb(fun f=>existsb(fun h=>bool_decide(h=f))finC)(callees(bodyof g)))finC=true.
Proof. vm_compute;reflexivity. Qed.
Example finC_nopush_check:forallb(fun g=>forallb(fun q=>negb(YZB(strlit "stack_push")q))(subs(bodyof g)))finC=true.
Proof. vm_compute;reflexivity. Qed.
Lemma in_finC f:existsb(fun h=>bool_decide(h=f))finC=true ->In f finC.
Proof. intros E;apply existsb_exists in E as(h&I&B);apply bool_decide_spec in B;subst h;exact I. Qed.
Lemma finC_root f:In f(callees finish_body) ->In f finC.
Proof. intros I;apply in_finC;exact(proj1(forallb_forall _ _)finC_root_check f I). Qed.
Lemma finC_closed g f:In g finC ->In f(callees(bodyof g)) ->In f finC.
Proof. intros Ig If;apply in_finC;exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)finC_closed_check g Ig)f If). Qed.
Lemma Yg7e(q:prog 64)f args:YN q f args ->YZB f q=true.
Proof. destruct q;cbn[YN YZB];try contradiction;intros[->_];apply bd_true;reflexivity. Qed.
  Lemma Yg7f {F}(s u:state 64 F)q args:code s=Yi ->reached finish_body s q u ->YN q(strlit "stack_push")args ->lreach finish_body s q u.
Proof.
intros Cs R Here;destruct(Ydhm finish_body s finC Cs finC_root finC_closed q u R)as[L|(g&Ig&Iq)];[exact L|exfalso].
pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)finC_nopush_check g Ig)q Iq)as N.
cbv beta in N;rewrite(Yg7e q _ _ Here)in N;discriminate N.
Qed.
Theorem Yg7g {F}(fin:state 64 F)parent sp cap:mapped fin ->YH parent ->Yj fin parent 16=panSem.Word sp ->Yj fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 -> (forall q u args,lreach finish_body fin q u ->YN q(strlit "stack_push")args ->YE u parent/\Yj u parent 16=Yj fin parent 16/\Yj u parent 232=Yj fin parent 232) ->Yg7Z fin.
Proof.
intros M Fr S0 C0 Room Lim Sites arg u I R.
assert(Here:YN(discard "stack_push"[arg])(strlit "stack_push")[arg])by(split;reflexivity).
destruct(Sites _ u[arg](Yg7f fin u _[arg](proj1 M)R Here)Here)as(Act&H16&H232).
exists parent;split;[exact Act|split;[exact Fr|split]].
- unfold YcML,Ybk;rewrite H16,H232,S0,C0;lia.
- unfold Ybk;rewrite H16,S0;lia.
Qed.
End QZl.
Module QBA.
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
Import QJ QN QT Qao ProtectedGlobal QcK Qj6 Qcl SiteTracker QZ.
Import panSem.
Import Qj6 Qdu QpX.
Import QRT QQ3 QyY QU QN QT QZ ProtectedGlobal Qat Qab Qao.
Import Qb5f Q9O QaP Q9u Qb5g Qb5h QaN QcK Q2i QJ.
Import SiteTracker Qr6 Qjk QCz.
Import lemmas.
Import QT QN QU Qao Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import QZ.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import alignment.
Import alist.
Import QT QN QZ Qfx QaI QJ Qa5 QaR Qab Qaz QU.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import extra.
Import QtQ.
Import QQ3.
Import QPR QTG SiteTracker QE7 QeN Qr6 Qjk Qzs QZ Qao QN QT QJ QU Qab Qaz.
Import Qj6 Qke.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG Qaz QKo QbJ QrT Qc1 Qcl QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel QGO LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import QZ Qeg.
Import Classical.
Import Qkz Qom.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau QEc.
Import Qiq QSz QaT QjZ QCy QRp QRT QcK Qdu Qbs.
Import Qer QaI FrameIterationWork Qab.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qj6.
Import QIe LinDom LinRel QGO.
Import QEg QPR QbR1 Qzs QaP QRs QrT QDB.
Import QwG Qn5 Qro QDv QGM ProtectedGlobal.
Import QO2 QPC Qof QbJ QBm.
Import QT QN QU QdP Qp5 Qa6 QlW.
Import QZ QjF QfC Qao Qc1.
Import QEN Qsu QJ Qaz.
Import QCH QbRa QiV SiteTracker.
Import Qbr QaX Qcw Qeg Qcl Qjk.
Import Q73 QbRb QUU Qr6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yg7h {F}(fin t:state 64 F)rv rec parent:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->Yj fin rec 0=panSem.Word parent ->evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->exists sn mid u,lreach(Yh guestFn_finish_child)fin YcA sn/\memory sn=memory fin/\globals sn=globals fin/\ Yl sn=Yl fin/\FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") /\ evaluate(YcA,sn)=(None,mid) /\lreach(Yh guestFn_finish_child)fin YNh mid/\ evaluate(YNh,mid)=(Some(panSem.Return rv),u) /\memory t=memory u/\clock t=clock u/\globals t=globals u/\ Ya sn(strlit "rec")rec/\Ya sn(strlit "parent")parent.
Proof.
intros Cur P0 E.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)fin)as P.
unfold Yh in E;cbn[guestFn_finish_child body]in E.
match type of E with evaluate(?bd,_)=_=>change(lreach(Yh guestFn_finish_child)fin bd fin)in P end.
assert(Exit:memory t=memory t/\clock t=clock t/\globals t=globals t)by exact(conj eq_refl(conj eq_refl eq_refl)).
do 11 peel_decl P E Exit.
destruct Exit as(MExit&CExit&GExit).
lazymatch type of E with evaluate(Seq ?q ?r,?st)=_=>change q with YcA in E,P;change r with YNh in E,P end.
destruct(YdE YcA YNh _ _ _(YbM9 _ creation_prefix_returns)E)as(mid&Pre&After).
cbn[eval]in Ev;change(FLOOKUP(globals fin)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
lazymatch type of Ev1 with eval ?st _=Some _=>assert(Hst:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YFv st rec 0 parent v1 Hst P0 Ev1)as ->;clear Hst end.
lazymatch type of Pre with evaluate(_,?st)=_=>exists st,mid end.
eexists;split;[exact(lrs _ _ _ _ _ _ P(l_seql _ _ _))|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|split;[exact Pre|split;[exact(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Pre))|split;[exact After|split;[exact MExit|split;[exact CExit|split;[exact GExit|split]]]]]]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals fin)(strlit "ev"));change(FLOOKUP(globals fin)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
  Theorem Yg7i {F}(mid u:state 64 F)rec parent previous ret:code mid=Yi ->Ya mid(strlit "rec")rec ->Ya mid(strlit "parent")parent ->Yj mid rec 8=panSem.Word previous ->evaluate(YNh,mid)=(Some(panSem.Return ret),u) ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Cm Rm Pm Mid Body'.
apply(YaXY _ _ _ mid _ _ _ Pm)in Body'.
set(pstate:=set_global(strlit "ev")(ValWord parent)mid)in*.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body';cbn[evaluate_body]in Body'.
lazymatch type of Body' with context[eval ?a ?e]=>destruct(eval a e)as[v|]eqn:Read in Body' end;[|discriminate Body'].
pose proof(YFv pstate rec 8 previous v Rm Mid Read)as ->.
destruct(is_valid_value _ _ _ _)in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>destruct(Yb6B st last _ Cm Body')as(Gev&Gcur);rewrite Gev,Gcur end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
  End QBA.
Module QBv.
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
Import QT QN QU QjF QbJ QrT QJ QDB QB4.
Import Qao QwG Qn5 Qro QDv QGM Qcq QdA QcT ProtectedGlobal Qaz.
Import Parameters.
Import alignment.
Import QCH Qcq Qbv.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque YuA YxD YIl YdFw strip_decs ld Y5f YX8.
  Local Lemma direct_decl_frame {F} name sh e p(s t:state 64 F)value:evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\ memory t=memory u/\ globals t=globals u.
Proof.
intros E;destruct(YdFr _ _ _ _ _ _ _ E)as(v&u&V&S&Run& ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.
Theorem Yg7j {F}(s t:state 64 F)rec ret:code s=Yi ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory s)rec 56)) /\ FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord(Y8(memory s)rec 48)).
Proof.
intros C Cc E.
destruct finish_fragments as(Fp&Dp&Xp&Np&Kr&Kp&Km&Kmm&Fq&Dq&Xq&Nq&Km' &Kmm' &Ft&Dt&Xt&Tail).
pose proof(Ybs s rec 48)as M48;pose proof(Ybs s rec 56)as M56.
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
lazymatch type of V7 with eval ?st _=_=>pose proof(YdFx st rec 48 v7 m48 ltac:(hw)V7 M48)as Eq7 end;subst v7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as Hd9;destruct Hd9 as(v8&u8&V8&S8&E8&Dm8&Dg8);clear E7.
lazymatch type of V8 with eval ?st _=_=>pose proof(YdFx st rec 56 v8 m56 ltac:(hw)V8 M56)as Eq8 end;subst v8.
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
assert(NRpre:forall(a b:state 64 F)x,evaluate(YuA,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(YuA,a)Np _ _ Bad x eq_refl)).
assert(NRev:forall(a b:state 64 F)x,evaluate(Y5f,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(Y5f,a)eq_refl _ _ Bad x eq_refl)).
assert(NRcont:forall(a b:state 64 F)x,evaluate(YX8,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(YX8,a)eq_refl _ _ Bad x eq_refl)).
assert(NRpost:forall(a b:state 64 F)x,evaluate(YxD,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(YxD,a)Nq _ _ Bad x eq_refl)).
pose proof(YdE YuA _ w _ _ NRpre E11)as Hd13;destruct Hd13 as(y1&A1&E12).
assert(Lk:forall key,keeps_local key YuA=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)by(intros key K;exact(YeJ key(YuA,w)K None y1 A1(or_introl eq_refl))).
assert(Hcm:Ya y1(strlit "child_mark")m48)by(unfold Ya;rewrite(Lk _ Km);exact Wcm).
assert(Hcmm:Ya y1(strlit "child_mem_mark")m56)by(unfold Ya;rewrite(Lk _ Kmm);exact Wcmm).
pose proof(YdE Y5f _ y1 _ _ NRev E12)as Hd15;destruct Hd15 as(y2&A2&E13).
pose proof(YdE YX8 _ y2 _ _ NRcont E13)as Hd16;destruct Hd16 as(y3&A3&E14).
pose proof(YcLd _ _ _ _ A2)as Hd17;destruct Hd17 as(e2&_&Y2);pose proof(YcLd _ _ _ _ A3)as Hd18;destruct Hd18 as(e3&_&Y3).
assert(Ly3:locals y3=locals y1)by(rewrite Y3,Y2;reflexivity).
pose proof(YdE YxD _ y3 _ _ NRpost E14)as Hd19;destruct Hd19 as(y4&A4&E15).
assert(Hcm4:Ya y4(strlit "child_mark")m48).
{ unfold Ya;rewrite(YeJ _(YxD,y3)Km' None y4 A4(or_introl eq_refl));cbn[snd];rewrite Ly3;exact Hcm. }
assert(Hcmm4:Ya y4(strlit "child_mem_mark")m56).
{ unfold Ya;rewrite(YeJ _(YxD,y3)Kmm' None y4 A4(or_introl eq_refl));cbn[snd];rewrite Ly3;exact Hcmm. }
assert(Cy4:code y4=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ A4)(eq_trans(evaluate_code_invariant _ _ _ _ A3)(eq_trans(evaluate_code_invariant _ _ _ _ A2)(eq_trans(evaluate_code_invariant _ _ _ _ A1)Cw)))).
pose proof E15 as E15'.
pose proof(Yre _ _ _ _ _ _ E15)as Hd21;destruct Hd21 as(vs1&pc1&ls1&sh1&val1&z1&Ar1&Lr1&Cr1&E16).
pose proof(Yd8p _ _ _ _ _ _ _ _ _ _ _ _ E15' Ar1 Lr1 Cr1)as N1.
cbn[extra.OPT_MMAP eval]in Ar1;unfold Ya in Hcm4;rewrite Hcm4 in Ar1;injection Ar1 as<-.
rewrite Cy4 in Lr1;pose proof(YaCu pc1 ls1 sh1 y4 z1 m48 val1 Lr1 Cr1)as Hd22;destruct Hd22 as(Gz1&Mz1).
remember(set_locals(locals y4)z1)as y5 eqn:Y5.
assert(Cy5:code y5=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ N1)Cy4).
pose proof E16 as E16'.
pose proof(Yre _ _ _ _ _ _ E16)as Hd23;destruct Hd23 as(vs2&pc2&ls2&sh2&val2&z2&Ar2&Lr2&Cr2&E17).
pose proof(Yd8p _ _ _ _ _ _ _ _ _ _ _ _ E16' Ar2 Lr2 Cr2)as N2.
cbn[extra.OPT_MMAP eval]in Ar2;rewrite Y5 in Ar2;cbn[set_locals locals]in Ar2;unfold Ya in Hcmm4;rewrite Hcmm4 in Ar2;injection Ar2 as<-.
rewrite Cy5 in Lr2;pose proof(YdFv pc2 ls2 sh2 y5 z2 m56 val2 Lr2 Cr2)as Hd24;destruct Hd24 as(Gz2&Mz2).
remember(set_locals(locals y5)z2)as y6 eqn:Y6.
assert(Cy6:code y6=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ N2)Cy5).
rewrite Tail in E17.
pose proof(Yre _ _ _ _ _ _ E17)as Hd26;destruct Hd26 as(vs3&pc3&ls3&sh3&val3&z3&Ar3&Lr3&Cr3&E18).
rewrite Cy6 in Lr3;cbn[extra.OPT_MMAP eval]in Ar3;injection Ar3 as<-.
assert(Keeps:forall key,key=strlit "scratch_ptr" \/key=strlit "frame_mem_ptr" ->FLOOKUP(globals z3)key=FLOOKUP(globals y6)key).
{ intros key[->| ->];refine(YvL _ 6 _ _ _ _ ls3 sh3 Lr3(set_locals ls3(dec_clock y6))z3 _ Cy6 Cr3);vm_compute;reflexivity. }
rewrite evaluate_eqn in E18;cbn[evaluate_body eval]in E18;destruct(_<=?_)in E18;[injection E18 as _<-|discriminate E18].
cbn[globals set_locals empty_locals];split.
- rewrite(Keeps(strlit "frame_mem_ptr"))by auto;rewrite Y6;cbn[set_locals globals dec_clock set_clock];rewrite Gz2;rewrite FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[reflexivity|contradiction D;reflexivity].
- rewrite(Keeps(strlit "scratch_ptr"))by auto;rewrite Y6;cbn[set_locals globals dec_clock set_clock];rewrite Gz2;rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Y5;cbn[set_locals globals];rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[reflexivity|contradiction D;reflexivity].
Qed.
End QBv.
Module Qs2.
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
Import QaG QJ QT Qao QQ ProtectedGlobal QcK Qj6 SiteTracker QZ.
Import panSem.
Import Qj6 Qdu QG QpX.
Import QRT QQ3 QaG QT QQ QZ ProtectedGlobal Qat Qae Qab Qao.
Import Qb5f Q9O QaP Qbv Q9u Qb5g Qb5h QaN QcK Q2i QJ.
Import SiteTracker Qr6 Qjk QCz.
Import lemmas.
Import QT Qao QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import QZ Qef.
Import QcP RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import alignment.
Import alist.
Import QG QT QQ QZ Qfx QaG QaI QJ Qa5 QaR Qab.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Qae Q2i QQ3 QcK.
Import extra.
Import QtQ.
Import QvR QQ3.
Import QPR QTG SiteTracker QE7 QeN Qr6 Qjk Quz Qzs Ql8 QZ QsH Qao QaG Qef QQ Qae QT QJ Qbv Qab.
Import Qto Qj6 Qke.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QaP Qao.
Import QZ QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import Qef Qul PlacedSites.
Import QcP Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qbv QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import Qkz Qom.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau QEc.
Import Qiq QSz QaT QjZ QCy QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg.
Import QPR Qye QsH SiteTracker QbR1 Qbv Qzs ProtectedGlobal.
Import QaP QJ7 QbI Qto Quz QbRU Ql8 QBW QRs QvR QiV.
Import Qeg.
Import Q73 Qae QcP QbRb Qbr QaR QaI QbF Qa3 QaG QO2 QPC Qof Qsu QbJ Qao QBm QQ.
Import Qr6 Qj5 QUU Qjk QEN Qada.
Import FrameIterationWork Qa5 QZ Qab Qcw Qer QJ QG QT.
Import QaX.
Import ffi.
Import QT QJ Qom QaMh Qzs QQ Qao Qa3 QZ Qjk QCy Qcw QAm QcP Qbv.
Open Scope N_scope.
Local Opaque evaluate.
Definition YFf(fin:state 64 HostMemory.HostMemory)child rec parent prev:=exists(rd cp hp:word 64)(ew:word 64)(base sp cap fp:word 64), ((forall a,parent_watch parent prev a ->Yek(w2n a)(globals fin))) /\ (mapped fin) /\ (FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child)) /\ (FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec)) /\ (memory fin rec=Word parent) /\ (Yj fin rec 0=panSem.Word parent) /\ (YH child) /\ (YH parent) /\ (w2n child+280<=w2n prev) /\ (w2n prev+104<=w2n parent) /\ (scratchStart<=w2n prev) /\ (Yg1 fin parent) /\ (Yj fin parent 144=panSem.Word rd) /\ (Yj fin parent 216=panSem.Word cp) /\ ((cp=n2w 0 \/w2n rd+w2n cp<=w2n prev)) /\ (Yn fin hp) /\ (w2n hp<=scratchStart) /\ (FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew)) /\ (Yj fin parent 8=panSem.Word base) /\ (Yj fin parent 16=panSem.Word sp) /\ (Yj fin parent 232=panSem.Word cap) /\ (w2n sp<w2n cap) /\ (w2n cap<=1024) /\ (w2n base+32*w2n cap<=w2n parent) /\ ((w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base)) /\ ((0<w2n(Y8(memory fin)rec 80) ->scratchStart<=w2n(Y8(memory fin)parent 24) /\ w2n(Y8(memory fin)parent 24)+w2n(Y8(memory fin)rec 72)<dimword 64)) /\ (holds(suspended_output parent rec)(memory fin)) /\ (Yad fin parent) /\ (FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp)) /\ (w2n fp<=w2n prev) /\ ((forall ds arm s len,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->YE ds parent -> (arm=Yke \/arm=YlQ) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin Ys8 s ->eval s(YlK 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Y8(memory fin)rec 80) ->Yj s parent 24=Yj ds parent 24)) /\ ((forall ds a,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->evaluate(Yir,ds)=(None,a) ->parent_fields ds a parent)) /\ ((forall ds a,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->evaluate(Ydl,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart)) /\ ((forall sn mid,lreach(Yh guestFn_finish_child)fin YcA sn ->Yl sn=Yl fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yg1 mid parent/\YrO mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16)) /\ ((forall ds v a,lreach(Yh guestFn_finish_child)fin Yef ds ->evaluate(Yir,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent)) /\ ((forall ds v a,lreach(Yh guestFn_finish_child)fin Yef ds ->evaluate(Ydl,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent)) /\ (YqJ fin child) /\ ((forall sn mid,lreach(Yh guestFn_finish_child)fin YcA sn ->Yl sn=Yl fin ->evaluate(YcA,sn)=(None,mid) ->YqJ mid child)) /\ ((forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Ydl x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->Yje(set_locals ls(dec_clock x))parent(Yz3 parent prev) /\Yvy x(Yz3 parent prev))).
  End Qs2.
Module Qxy.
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
Import QJ QT Qao Qaa ProtectedGlobal QcK Qj6 SiteTracker QZ.
Import panSem.
Import Qj6 Qdu QpX.
Import QRT QQ3 QT QZ ProtectedGlobal Qat Qad Qab Qao.
Import Qb5f Q9O QaP Qbv Q9u Qb5g Qb5h QaN QcK Q2i QJ.
Import SiteTracker Qr6 QCz.
Import lemmas.
Import QT Qao Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import QZ Qaa Qef.
Import QcP RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 Qad SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import alignment.
Import alist.
Import QT QZ Qfx QaI QJ Qa5 QaR Qab.
Import Qao Qaa FrameIterationWork.
Import QaZ Qer Qcw Qkc QcF Qbs Qad Q2i QQ3 QcK.
Import extra.
Import QtQ.
Import QQ3.
Import QPR QTG SiteTracker QE7 QeN Qr6 Qzs QZ Qao Qef QT QJ Qbv Qab.
Import Qj6 Qke.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qad.
Import Qef Qul PlacedSites.
Import QcP Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qbv QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import QZ Qeg.
Import Classical.
Import Qkz Qom.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau.
Import Qiq QSz QaT QjZ QCy QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 Qbv Qzs ProtectedGlobal.
Import QaP QJ7 QbI QRs QiV.
Import Qeg.
Import Q73 QcP QbRb Qad Qaa Qbr QaR QaI QbF Qa3 QO2 QPC Qof Qsu QbJ Qao QBm.
Import Qr6 Qj5 QUU QEN Qada.
Import FrameIterationWork Qa5 QZ Qab Qcw Qer QJ QT.
Import QaZ QaX.
Import ffi.
Import Qom QaMh Qzs QCy QAm Qgq Qdu QcK.
Import Qaqp QwG Qcw FrameIterationWork.
Import QaX Qr6 Qer Qa5.
Import QT QZ Qao Qa3 QnV Qa6 QaZ Qbv QJ.
Import ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs QCE.
Import Qaa QJ7 QbI Qef QcP QaP.
Open Scope N_scope.
Section Cells.
Context {F:Type}(s t:state 64 F)(parent rec:word 64).
Hypothesis Hi:forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Hypothesis Keys:forall key,List.In key[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Hypothesis Fp:YH parent.
Hypothesis Rlo:scratchStart<=w2n rec.
Hypothesis Rhi:w2n rec+104<=scratchEnd.
Lemma Yg7k off:off<280 ->memory t(parent+n2w off)%w=memory s(parent+n2w off)%w.
Proof.
intros O;apply Hi;destruct Fp as(L&H&_).
assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;change(w2n Yy)with scratchStart;lia.
Qed.
Lemma Yg7l off:off<=104 ->memory t(rec+n2w off)%w=memory s(rec+n2w off)%w.
Proof.
intros O;apply Hi.
assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;change(w2n Yy)with scratchStart;lia.
Qed.
Lemma Yg7m:Yg1 s parent ->Yg1 t parent.
Proof.
intros(base&sp&cap&fp&top&R);exists base,sp,cap,fp,top;unfold Yj in*.
rewrite(Yg7k 8),(Yg7k 16),(Yg7k 232)by lia.
rewrite(Keys(strlit "scratch_ptr"))by(cbn;tauto);rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact R.
Qed.
Lemma Yg7n:Yad s parent ->Yad t parent.
Proof.
unfold Yad,Y8;intros R.
rewrite(Yg7k 24),(Yg7k 32),(Yg7k 40)by lia.
rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact R.
Qed.
Lemma Yg7o:holds(suspended_output parent rec)(memory s) ->holds(suspended_output parent rec)(memory t).
Proof.
apply holds_local;intros a C;destruct C as[(i&I& ->)|(i&I& ->)].
- apply Yg7k;destruct I as[<-|[<-|[]]];lia.
- apply Yg7l;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma Yg7p c:Yek c(globals s) ->Yek c(globals t).
Proof.
unfold Yek;rewrite(Keys(strlit "scratch_ptr"))by(cbn;tauto);rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact(fun R=>R).
Qed.
End Cells.
End Qxy.
Module QbRd.
Import QbQz QbR0 QbQy Qy9 Qnn Qb99 QaQ Qae Qb4m Qb8i QlS QgR Q3U.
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
Import QN Qao QaP Qb1 Qn2 QbI QzM Qat Q95 Qc1 QK4 QeK QfI QXV Qcp.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qt4 Qab Qam Qge QaG QZ QJN Qjy Q07 QcM Qxy Qad QbR Qaa Qbv QbQw QaL Qno.
Lemma Yg7q {F}(x s:state 64 F)child msg:YH child ->YkO x s -> (forall i,i=152 \/i=160 ->Yj s msg i=Yj x msg i) ->Ybi x child msg ->Ybi s child msg.
Proof.
intros Fr(Hi&_)Cells.
assert(E:forall i,i<=176 ->Yj s child i=Yj x child i).
{ intros i L;unfold Yj;apply Hi;change(w2n Yy)with scratchStart.
destruct Fr as(Lo&Top&_);assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia. }
unfold Ybi,Y8;unfold Yj in E,Cells;rewrite !E by lia;rewrite !Cells by auto;exact(fun H=>H).
Qed.
Import Qb3 Qwk.
Lemma Yg7r {F}(x s:state 64 F)bs tx msg fence first p r:YkO x s ->Ycc x s bs tx msg fence first ->Ycx x bs tx msg fence first[(p,r)] ->YcC x p r ->Ykp x bs tx msg fence first p -> (forall a,Yep x p a ->w2n a<scratchStart ->memory s a=memory x a) ->Ycx s bs tx msg fence first[(p,r)] /\YcC s p r/\Ykp s bs tx msg fence first p.
Proof.
intros(High&_&D&Mono)Pres(owns&R&Seg)Full Log Low.
assert(K:forall a,Yep x p a ->memory s a=memory x a).
{ intros a A;destruct(N.lt_ge_cases(w2n a)scratchStart)as[L|H];[exact(Low a A L)|exact(High a H)]. }
split.
- exists owns;split;[exact(Pres owns R)|].
intros q u[Eq|[]]b len T;injection Eq as<- <-.
exact(Seg p r(or_introl eq_refl)b len(YfGQ x s p r b len Full K T)).
- split;[exact(Yoi x s p r Full D Mono K)|].
intros l data cap Slot Data Cap Small Heap.
destruct Full as(tab&keys&nodes&ord&max&size&stride&Tab&_).
assert(P:Yj x p 88=panSem.Word l).
{ rewrite<-Slot;unfold Yj;symmetry;apply K;left;exists tab;split;[exact Tab|now left]. }
assert(Hd:forall i,List.In i[0;8;16] ->Yj s l i=Yj x l i).
{ intros i I;unfold Yj;apply K;right;exists l;split;[exact P|exists i;auto]. }
rewrite Hd in Data,Cap by(cbn;auto).
destruct(Log l data cap P Data Cap Small Heap)as(B&X&T&O).
split;[exact B|exists X;exact(conj(Pres X T)O)].
Qed.
Section Parked.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let builder:=BuilderKeyBuffer buf.
Definition Yg7s(s:state 64 F):Prop:=Yfh bs pl rows n bo arr tx log builder msg fence first s/\ exists child rec parent previous kind message,Ya6 s child rec/\Yjd s rec parent previous kind message/\kind<>n2w 2/\ w2n child+280<=w2n parent/\YV5 s parent/\YH parent/\ scratchStart<=w2n previous/\w2n previous+104<=w2n parent/\ Ybi s parent msg/\Yad s parent/\holds(suspended_output parent rec)(memory s) /\ Ycx s bs tx msg fence first[(parent,previous)] /\YcC s parent previous/\ YJV s parent bs pl rows n bo arr tx log builder msg fence first/\Yvf s parent fence/\ Ykp s bs tx msg fence first parent.
  Definition Yg7t(x:state 64 F):=forall owns,YZ x bs tx msg fence first owns ->forall b len,owns b len ->YGt x tx log b len ->YerC x log b len.
Definition Yg7u(x:state 64 F):=Yfh bs pl rows n bo arr tx log builder msg fence first x/\ forall child rec parent previous kind message rest,YaI x child rec((parent,previous)::rest) ->Yjd x rec parent previous kind message ->kind<>n2w 2 ->Ybi x parent msg/\holds(suspended_output parent rec)(memory x) /\ Ykp x bs tx msg fence first parent/\ (forall b len,YeP x parent b len ->YGt x tx log b len \/Yf0J x tx log b len).
Definition Yg7v(x:state 64 F)address lo:=Yfh bs pl rows n bo arr tx log builder msg fence first x/\ forall child rec parent previous kind message rest,YaI x child rec((parent,previous)::rest) ->Yjd x rec parent previous kind message ->kind<>n2w 2 ->Ybi x parent msg/\holds(suspended_output parent rec)(memory x) /\ Ykp x bs tx msg fence first parent/\ (~packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->Yg5P x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->forall b len,YeP x parent b len ->YGt x tx log b len \/Yf0J x tx log b len).
Lemma Yg7w x address lo:Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->Yg7v x address lo ->Yg7u x.
Proof.
intros Live(J&Fields);split;[exact J|].
intros child rec parent prev kind message rest Chain Link Kind.
destruct(Fields child rec parent prev kind message rest Chain Link Kind)as(L&O&R&Keep).
refine(conj L(conj O(conj R _))).
destruct(classic(packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo))as[Clear|Bad].
- intros b len Seg;left;exact(packet_journal x parent bs pl rows n bo arr tx log address builder msg fence first lo b len Clear(or_introl Seg)).
- apply(Keep Bad);destruct(Yg5Q x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Live);tauto.
Qed.
Lemma Yg7x(start x s:state 64 F)child rec parent previous rest:Yv6 start x bs tx msg fence first ->Yf0K x s bs tx msg fence first log ->YJK x s log ->Yg7t x ->YaI x child rec((parent,previous)::rest) ->YH parent ->scratchStart<=w2n previous -> (forall b len,YeP x parent b len ->YGt x tx log b len \/Yf0J x tx log b len) ->Ycx x bs tx msg fence first[(parent,previous)] /\YcC x parent previous/\ (forall a,Yep x parent a ->w2n a<scratchStart ->memory s a=memory x a).
Proof.
intros((_&X) &CR)Words Pass Seed Ch Fr Low Keep.
destruct(X child rec _ Ch)as((l&_& (_&Tl&_) &_) &_).
pose proof(Tl parent previous(or_introl eq_refl))as P.
pose proof(CR child rec _ Ch)as C.
split.
- apply(YfGX x bs tx msg fence first _ _ C).
intros q[Eq|[]];right;now left.
- split;[exact P|intros a A Small].
destruct C as(owns&Rt&Res).
pose proof Rt as(hp&os&fs&ws&H&_).
pose proof(Yfg x parent previous P)as Pair.
destruct(Yf7s x parent previous hp Pair H Fr a A)as[Bound|Bad];[|lia].
destruct(YKS x parent previous hp a Pair Fr H A Bound)as(b&len&R&Cont).
destruct(Res parent previous(or_intror(or_introl eq_refl))b len R)as(Own&_).
destruct(Keep b len R)as[Sep|Clear];[|exact(Words owns Rt b len Own Clear a Cont)].
pose proof(Seed owns Rt b len Own Sep)as Gr.
destruct Rt as(h&old&fresh&warm&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds b len Own)as(Lo&Size&Fit).
refine(proj2(Pass b len(fun _=>False)Lo Size _ Gr)a Cont).
intros u Hu;unfold Yn in Ph,Hu;rewrite Ph in Hu;injection Hu as<-;exact Fit.
Qed.
Lemma Yg7y(start x ep s:state 64 F):YbX start x ->Yv6 start x bs tx msg fence first ->eval ep YlE=Some(ValWord(n2w 0)) ->Yl s=Yl ep ->YkO x s ->Ycc x s bs tx msg fence first ->YrN x s bs tx msg ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YbD s msg ->Yf0K x s bs tx msg fence first log ->YJK x s log ->Yg7t x ->Yg7u x -> (Yg7s s/\ forall rc p,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rc) ->memory s rc=panSem.Word p -> (exists child prev rest,YaI x child rc((p,prev)::rest)) /\ forall b len,YcK s p b len ->YcK x p b len/\ exists owns,YZ x bs tx msg fence first owns/\owns b len) \/exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Yj s rec 16=panSem.Word(n2w 2).
Proof.
intros(child&rec&tail&root&stack&Ex&N&Ch&Launch&Pk&ActiveBuf&fp&Fm&Buf)Head Test Same Protection Pres Replay Tables Order Words Pass Seed(Jx&Fields).
pose proof Protection as(Hi&Keys&_).
pose proof Ex as((Act&Cur& (ew&Empty) &Pl) &_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi&_)).
unfold YE in Act,Act1;rewrite Act in Act1;injection Act1 as<-;rewrite Cur in Cur1;injection Cur1 as<-.
assert(Keys4:forall k,List.In k[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->FLOOKUP(globals s)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
assert(Cs:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(cbn;tauto);exact Cur).
assert(Ce:FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec))by(change(FLOOKUP(globals(Yl ep))(strlit "cur_cont")=Some(ValWord rec));rewrite<-Same;exact Cs).
assert(Top:w2n rec+104<=scratchEnd)by(destruct Fr1 as(_&End&_);lia).
assert(R:forall i,i<=104 ->Yj s rec i=Yj x rec i).
{ intros i L;unfold Yj;apply Hi;change(w2n Yy)with scratchStart.
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite Yo by lia;lia. }
assert(Nz:Yj x rec 16<>panSem.Word(n2w 0)).
{ unfold YlE in Test;cbn[eval]in Test.
destruct(eval ep(Ybb(strlit "cur_cont")16))as[[[tag]| | ]|]eqn:L;try discriminate Test.
pose proof(Ym0 _ _ _ _(YdJ ep _ rec 16 Ce)L)as E.
change(Yj(Yl ep)rec 16=panSem.Word tag)in E;rewrite<-Same in E.
change(Yj s rec 16=panSem.Word tag)in E;rewrite R in E by lia.
intro Z;rewrite Z in E;injection E as<-;discriminate Test. }
destruct(Yg6h x root stack child rec tail N Ch Pk Nz)as(parent&prev&kind&message&rest& -> &Link&Nk&Fc&Ord&Gap&Fp&Gp&Bank).
destruct(classic(kind=n2w 2))as[Eq|Kind].
{ right;exists rec;split;[exact Cs|rewrite R by lia;rewrite<-Eq;exact(proj1(proj2(proj2 Link)))]. }
left.
destruct(Fields child rec parent prev kind message rest(conj Act(conj Cur Ch))Link Kind)as(ParentLinks&Out&Logx&Keep).
assert(Low:scratchStart<=w2n prev)by(destruct Fc as(L&_);lia).
destruct(Yg7x start x s child rec parent prev rest Head Words Pass Seed(conj Act(conj Cur Ch))Fp Low Keep)as(Cx&Fullx&LowKeep).
destruct(Yg7r x s bs tx msg fence first parent prev Protection Pres Cx Fullx Logx LowKeep)as(C&Full&Logs).
pose proof C as(owns& (hp&os&fs&ws&_&_&Limit&_&_&FM&MF&FH&_) &_).
assert(FS:w2n fence<=scratchStart)by(change(w2n hp<=scratchStart)in Limit;lia).
destruct(YfyX s bs pl rows n bo arr tx log builder msg fence first parent prev Fp Full FM FS Logs)as(Own&Floor).
pose proof(proj1(YfRp x x child parent prev rest Pl ltac:(lia)Bank(fun _ _=>eq_refl)(fun _ _=>eq_refl)))as PlP.
pose proof(Yfyj x fp child rec parent prev rest Fm Buf)as PB.
assert(St:Ya6 s child rec).
{ split;[unfold YE;rewrite Keys by(cbn;tauto);exact Act|split;[exact Cs|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Yg7m x s child rec Hi Keys4 Fc Rlo Top Pl). }
assert(Lk:Yjd s rec parent prev kind message).
{ unfold Yjd;rewrite !R by lia;rewrite Hi by exact Rlo;exact Link. }
destruct(Replay(YRv x bs pl rows n bo arr tx log builder msg fence first Jx))as(Reads&Cells).
pose proof(Yg7q x s parent msg Fp Protection Cells ParentLinks)as Links.
assert(Active:Ybi x child msg).
{ destruct Jx as(_& (ev0&r0&a&b&_&_&_& (Ev&_) &_&_&ChildLinks) &_).
unfold YE in Ev;rewrite Act in Ev;now injection Ev as<-. }
pose proof(Yg5L s child rec bs pl rows n bo arr tx log builder msg fence first Tables Order Reads Fc Rlo Ord St(Yg7n x s child rec Hi Keys4 Fc Rlo Top ActiveBuf) (Yg7q x s child msg Fc Protection Cells Active))as Joint.
split.
2:{ intros rc p C0 P0;rewrite Cs in C0;injection C0 as<-.
rewrite(proj1 Lk)in P0;injection P0 as<-.
split;[exists child,prev,rest;exact(conj Act(conj Cur Ch))|intros b len Alloc].
assert(K:forall a,Yep x parent a ->memory s a=memory x a).
{ intros a A;destruct(N.lt_ge_cases(w2n a)scratchStart)as[L|H];[exact(LowKeep a A L)|exact(Hi a H)]. }
destruct Alloc as[T|(l&cap&Slot&Data&Cap&Small&Heap& ->)].
- pose proof(YfGQ x s parent prev b len Fullx K T)as Old.
destruct Cx as(O&Rt&Seg);split;[now left|exists O;exact(conj Rt(proj1(Seg parent prev(or_introl eq_refl)b len Old)))].
- destruct Fullx as(tab&keys&nodes&ord&max&size&stride&Tab&_).
assert(P:Yj x parent 88=panSem.Word l).
{ rewrite<-Slot;unfold Yj;symmetry;apply K;left;exists tab;split;[exact Tab|now left]. }
assert(Hd:forall i,List.In i[0;8;16] ->Yj s l i=Yj x l i).
{ intros i I;unfold Yj;apply K;right;exists l;split;[exact P|exists i;auto]. }
rewrite Hd in Data,Cap by(cbn;auto).
split;[right;exists l,cap;auto 8|exact(proj2(Logx l b cap P Data Cap Small Heap))]. }
split;[exact Joint|exists child,rec,parent,prev,kind,message].
assert(Above:w2n child+280<=w2n parent)by lia.
refine(conj St(conj Lk(conj Kind(conj Above(conj _(conj Fp(conj Low(conj Gp(conj Links(conj _(conj _(conj C(conj Full(conj Own(conj Floor Logs))))))))))))))).
- apply YdeV;exact(Yg7m x s parent rec Hi Keys4 Fp Rlo Top PlP).
- exact(Yg7n x s parent rec Hi Keys4 Fp Rlo Top PB).
- exact(Yg7o x s parent rec Hi Fp Rlo Top Out).
Qed.
End Parked.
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
Import SourceSemantics Parameters.
Import QT QN QU QQ QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qa6 QlW.
Local Opaque evaluate.
Import QZ QjF QfC.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qr6 QEN Qsu QJ Qcw Qab QP5.
Import FrameIterationWork.
Import Qye Qql QA9 Qzs Quz Qac Ql8 QZ QbA6 QR9 QbA4 QVa QC0 QTA QbA5 QCh.
Theorem Yg7z {F} root(start s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first: (p=Yke \/p=YlQ) ->mapped s ->YH ev ->reached root start p s -> (forall f u,(f=Yir \/f=Ydl) ->reached root start f s ->evaluate(f,s)=(None,u) ->(Yer u ev rec bs pl rows n bo arr tx log builder msg fence first/\ Yy8 u ev bs pl rows n bo arr tx log builder msg fence first)) ->evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->exists q u,(q=YA1 \/q=YuQ) /\reached root start q u/\ (Yer u ev rec bs pl rows n bo arr tx log builder msg fence first/\ Yy8 u ev bs pl rows n bo arr tx log builder msg fence first) /\evaluate(q,u)=(r,t).
Proof.
intros Which M Fr Site Keep Run Flow;destruct Which as[->| ->].
- rewrite failed_message_code in Run,Site.
destruct(Yqs Yir _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as AtRoll.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Roll))as AfterRoll.
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqs YWw _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
pose proof(reached_child _ _ _ _ _ _ AfterRoll(seq_right_run _ _ _ _ Merge))as AfterMerge.
destruct(Yqs Yqy _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YoL,a)=(None,c)).
{ unfold YoL;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
exists YA1,c;split;[now left|split;[eapply reached_child;[exact AfterMerge|exact(seq_right_run _ _ _ _ Refund)]|split;[|exact End]]].
destruct(Keep _ a(or_introl eq_refl)AtRoll Roll)as(Ia&Va);split.
+exact(Ydec a c ev rec None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account).
+exact(Yf5e a c None ev _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account).
- destruct(Yqs Ydl _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Merge&End).
exists YuQ,a;split;[now right|split;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Merge)]|split;[|exact End]]].
apply(Keep Ydl a(or_intror eq_refl));[eapply reached_child;[exact Site|apply seq_left_run]|exact Merge].
Qed.
Theorem Yg80 {F} root(start s t:state 64 F)p child ev rec r bs pl rows n bo arr tx log builder msg fence first: (p=Yke \/p=YlQ) ->mapped start ->mapped s ->YH ev ->Ya s(strlit "child")child ->reached root start p s ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yy8 s ev bs pl rows n bo arr tx log builder msg fence first -> (forall f u,((f=Yir/\ ~Yf5g s child) \/ (f=Ydl/\ ~Yf5h s child ev)) ->reached root start f s ->evaluate(f,s)=(None,u) ->Yer u ev rec bs pl rows n bo arr tx log builder msg fence first/\ Yy8 u ev bs pl rows n bo arr tx log builder msg fence first) ->evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first/\ Yy8 t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Which M0 M Fr Ch At I V Changed Run Flow.
destruct(Yg7z root start s t p ev rec r bs pl rows n bo arr tx log builder msg fence first Which M Fr At)as(q&u&Q&Visit& [Iu Vu] &Result);try assumption.
{ intros f u[->| ->]Site E.
- destruct(classic(Yf5g s child))as[[A B]|No].
+split;[exact(YeWI s u child ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Ch A B I E)|exact(Yf5i s u ev child _ _ _ _ _ _ _ _ _ _ _ _ M Ch(conj A B)V E)].
+apply(Changed Yir u);auto.
- destruct(classic(Yf5h s child ev))as[Empty|No].
+split;[destruct Empty as(Gap&logs&tab&L&T&LC&TC);exact(Yf5f s u child ev rec logs tab _ _ _ _ _ _ _ _ _ _ _ _ M Ch Fr Gap L T LC TC I E)|exact(Yf5j s u ev child _ _ _ _ _ _ _ _ _ _ _ _ M Fr(proj1(proj1 I))Ch Empty V E)].
+apply(Changed Ydl u);auto. }
exact(Yf5b u t q ev rec r _ _ _ _ _ _ _ _ _ _ _ _ Q(path_mapped _ _ _ _ M0 Visit)Fr Iu Vu Result Flow).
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
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import QU QQ Qc2 Qao Qa3 QnV Qa6 QaZ QJ QaN Qbn.
Import alignment.
Import Qbv Qcq Qaa QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs QCE.
Import QaG QsH Qaa QU QbI QSd Qcq Qef Qbn Qc2.
Lemma Yg81 {F}(s:state 64 F)parent size:mapped s ->YH parent ->YE s parent ->Yg1 s parent ->Ya s(strlit "out_size")size -> (size=n2w 0 \/eval s(YlK 128)=Some(ValWord(n2w 0)) \/ (Yad s parent/\exists off,Ya s(strlit "out_start")off/\ w2n off+w2n size<=w2n(Y8(memory s)parent 32))) ->YxJ s scratchStart(w2n parent).
Proof.
intros M Fr Active Stack Size Cases;exists size;split;[exact Size|intros len Len].
destruct Cases as[->|[Zero|((fp&Fp&Low&Length&Capacity) &off&Off&Fit)]].
- left;apply N.min_0_l.
- rewrite Zero in Len;injection Len as<-;left;apply N.min_0_r.
- destruct Stack as(b&sp&cap&saved&top&_&_&_&_&_&_&_&_&Saved&_&Order&Roof).
rewrite Fp in Saved;injection Saved as<-.
set(base:=Y8(memory s)parent 24)in*.
right;exists base,off;split.
+exact(Ye1 s parent 24 base Active(Ycm s parent 24 M Fr ltac:(lia)eq_refl)(Ybs s parent 24)).
+split;[exact Off|].
assert(Add:w2n(base+off)%w=w2n base+w2n off).
{ rewrite<-(n2w_w2n off)at 1;apply Yo;pose proof(w2n_lt parent);lia. }
rewrite Add;lia.
Qed.
End QbRf.
Module QbRg.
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
Import QN QU Qao QQ QJ Qaa QaG QaP Quz Qb1 Qn2 Qql QbI QSd Qzw QzM Qat.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbOW QbRe QbAB QbRf Qto QdY QR9 Qzs Qbv QrP QZ QUV Qap QaA QUA QBW QRs Ql8 Q84.
Theorem Yg82 {F}(head s u v:state 64 F)child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in Yfh bs pl rows n bo arr tx log builder msg fence first s ->YE s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->holds(suspended_output parent rec)(memory s) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G u ->w2n child+280<=w2n parent -> (forall hp old fresh warm,YYf u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=YfyT bs tx msg((old++fresh)++warm)parent fence in Yje u parent P/\Yvy u P) ->Ya u(strlit "out_start")(Y8(memory s)rec 72) ->Ya u(strlit "out_size")(Y8(memory s)rec 80) -> (p=Yke \/p=YlQ) ->evaluate(p,u)=(None,v) ->YxJ v scratchStart(w2n parent).
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf SO View Pl Bo Gu Above Sites Hoff Hsize Which Arm.
pose proof View as View';injection View' as Mem Dom Be.
destruct SO as(Zero&_&Win).
assert(Valid:Yy8 u parent bs pl rows n bo arr tx log builder msg fence first)by(left;unfold Yj;rewrite Mem;exact Zero).
assert(Prefix:forall f z,(f=Yir \/f=Ydl) ->evaluate(f,u)=(None,z) ->Yer z parent previous bs pl rows n bo arr tx log builder msg fence first/\ Yy8 z parent bs pl rows n bo arr tx log builder msg fence first/\Yf5x u z parent).
{ intros f z Case Run.
assert(Post:Yer z parent previous bs pl rows n bo arr tx log builder msg fence first/\ Yy8 z parent bs pl rows n bo arr tx log builder msg fence first/\ (forall i,Ynv i ->Yj z parent i=Yj u parent i)).
{ destruct Case as[->| ->].
- destruct(YaD YF Yir u)as(k&W).
destruct(Yf5w s u z child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Run W)as(_&_&Iz&Vz&High&_).
split;[exact Iz|split;[exact Vz|]].
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
intros i Off;unfold Yj;rewrite Mem;apply High;destruct Off as[->|[->| ->]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YfyU head u z child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Fr Above Name Active Pl Bo Gu Sites Run)as(_&Iz&Fields).
split;[exact Iz|split].
+left;rewrite Fields by(unfold YBe;cbn;tauto);unfold Yj;rewrite Mem;exact Zero.
+intros i Off;apply Fields;destruct Off as[->|[->| ->]];unfold YBe;cbn;tauto. }
destruct Post as(Iz&Vz&B);split;[exact Iz|split;[exact Vz|split;[exact B|]]].
apply(Yjm u z parent);[|exact B].
exact(pre_keys f u z None(proj1 M)ltac:(destruct Case as[->| ->];cbn;tauto)Run _(or_introl eq_refl)). }
destruct(Yf60 u v p parent previous None bs pl rows n bo arr tx log builder msg fence first Which M Fr Prefix Arm(or_introl eq_refl))as(Fields&Transfer).
assert(Pair:Yer v parent previous bs pl rows n bo arr tx log builder msg fence first/\Yy8 v parent bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yg80 p u u v p child parent previous None bs pl rows n bo arr tx log builder msg fence first Which M M Fr Name(reached_root _ _)Active Valid _ Arm(or_introl eq_refl)).
intros f z Case _ Run;destruct(Prefix f z ltac:(tauto)Run)as(A&B&_);auto. }
destruct Pair as(((Ev&Cur&Emp&StackP) &Handles) &Vw).
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals u)key).
{ intros key Keys;refine(Ymr key p _ u v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
apply(Yg81 v parent(Y8(memory s)rec 80) (YI _ _ _ _ Arm M)Fr Ev StackP).
- unfold Ya;rewrite Words by auto;exact Hsize.
- destruct Win as[Z|Fit];[now left|right;right;split;[exact(Transfer Buf)|]].
exists(Y8(memory s)rec 72);split;[unfold Ya;rewrite Words by auto;exact Hoff|].
unfold Y8;unfold Yj in Fields;rewrite Fields by(unfold Ynv;auto);rewrite Mem;exact Fit.
Qed.
End QbRg.
Module QbRh.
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
Import QT QN QU QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qa6 QlW.
Local Opaque evaluate.
Import QZ QjF QfC.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qc1 Qr6 QEN Qjk Qsu QJ Qcw Qab QP5 Qcq Qbv.
Theorem Yg83 {F} (s t:state 64 F)child rec parent previous kind msg result:result<>Error ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->Yjd s rec parent previous kind msg ->kind<>n2w 2 ->evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->exists(u last:state 64 F),reached finish_body s Yef u/\FLOOKUP(globals u) (strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord previous) /\ Ya u(strlit "child")child/\ Ya u(strlit "kind")kind/\ Ya u(strlit "msg")msg/\ Yl u=Yl(YfL s parent previous) /\ evaluate(Yef,u)=(Some result,last) /\ Yl last=Yl t/\ code u=code s/\ memaddrs u=memaddrs s/\ Ya u(strlit "child_mark")(Y8(memory s)rec 48) /\ Ya u(strlit "child_mem_mark")(Y8(memory s)rec 56) /\ Ya u(strlit "out_start")(Y8(memory s)rec 72) /\ Ya u(strlit "out_size")(Y8(memory s)rec 80) /\ (forall flag,Yj s rec 64=panSem.Word flag ->Ya u(strlit "new_account_charged")flag).
Proof.
intros OK Rec Child(Parent&Prev&Kind&Msg)NotCreate E.
pose proof(reached_root finish_body s)as Path.
destruct(YbNV _ _ _ _ _ _ _ _ _ OK Path E)as(r&z&R&Step&Body&M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YbNV _ _ _ _ _ _ _ _ _ OK Path Body)as(c&z' &C&Step&Body' &M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac read_saved_binding rec E i cell site ok:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YbNV _ _ _ _ _ _ _ _ _ ok site E)as(val&z&V&Step&T&Mem);clear site;rename Step into site;lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YFv st rec i _ val H cell V)as Eq;subst val;clear H V end;clear E;rename T into E.
read_saved_binding rec Body' 0 P0 Path OK. read_saved_binding rec Body' 16 Kind Path OK. read_saved_binding rec Body' 40 Msg Path OK.
destruct(YbNV _ _ _ _ _ _ _ _ _ OK Path Body')as(refund&rz&ReadRefund&Step&RefundBody&RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YFv st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
read_saved_binding rec Body' 48(Ybs s rec 48)Path OK.
read_saved_binding rec Body' 56(Ybs s rec 56)Path OK.
read_saved_binding rec Body' 72(Ybs s rec 72)Path OK.
read_saved_binding rec Body' 80(Ybs s rec 80)Path OK.
do 1(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YbNV _ _ _ _ _ _ _ _ _ OK Path Body')as(val&z&_&Step&T&Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\ Ya entry(strlit "kind")kind/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
assert(Skip:eval entry(Cmp Equal(Var Local(strlit "kind")) (Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
assert(Pre:evaluate(YcA,entry)=(None,entry)).
{ unfold YcA;cbn[drop_declarations Yh guestFn_finish_child body];rewrite evaluate_eqn;cbn[evaluate_body];rewrite Skip;change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity. }
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) =_=>change q with YcA in Body';pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run YcA rest entry entry Pre))as Visit end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,Pre in Body';rename Body' into After.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(YbNW _ _ _ rest entry _ _ OK After)as(u&SetEv&Next);pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ SetEv))as V1 end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite P in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as<-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(YbNW _ _ _ rest ps _ _ OK Next)as(d&SetRec&Dispatch);pose proof(reached_child _ _ _ _ _ _ V1(seq_right_run _ _ _ _ SetRec))as V2 end.
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e)as[v|]eqn:Read in SetRec end;[|discriminate SetRec].
pose proof(YFv _ rec 8 previous v Re Prev Read)as ->.
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as<-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
all:try solve[unfold Ya;cbn[set_kvar set_global set_globals locals];unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
intros flag W;unfold Ya;cbn[set_kvar set_global set_globals locals];unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite(Refund flag W);reflexivity.
Qed.
End QbRh.
Module QbRi.
Import Qb8Y Qb8X.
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
Import QN Qao QQ QaP Qb1 Qn2 Qql QbI Qzw QzM Qat QbOW QdY QZ QT QbRg Q95 QbRh QP5 Qc1 QK4 Qcw QeK QfI QXV Qcp Qb8R Q2M QrL Qds QbW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Yg84 {F}(head s t:state 64 F)child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Ya6 s child rec ->Yjd s rec parent previous kind message ->kind<>n2w 2 ->w2n child+280<=w2n parent ->YV5 s parent ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->Yad s parent ->holds(suspended_output parent rec)(memory s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ycx s bs tx msg fence first[(parent,previous)] ->YcC s parent previous ->YJV s parent bs pl rows n bo arr tx log builder msg fence first ->Yvf s parent fence -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->G t.
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Run.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg83 s t child rec parent previous kind message result OK(proj1(proj2 Stack))(proj1 Stack)Link Kind Run)as(u&last&At&Ev&Cur&Ch&Ki&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yaf true::Yi7) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfL s parent previous)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yi7,YmO in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YvS;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yer u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YRH s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(Yjm s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfL s parent previous));unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGM;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcC u parent previous).
{ apply(Yoi s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvf u parent fence)by(unfold Yvf,Yj;rewrite Mem;exact Floor).
pose proof(Y9e u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YVC s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Gl:G last).
{ refine(YfyV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop finish_body s s u last kind child parent previous rec result(w2n parent)Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Ev Iu Bu SO View Pl Bo Gu Ki Kind At ltac:(change(dimword 64)with 18446744073709551616;lia)_ Above Sites Flow Dispatch).
intros p v Which _ Arm.
exact(Yg82 head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm). }
split.
- eapply YezQ;[exact(eq_sym End)|exact(proj1 Gl)].
- exact(Yezr bs pl bo msg tx head last t(f_equal(@memory _ _) (eq_sym End))(proj2 Gl)).
Qed.
End QbRi.
Module QbRj.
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
Import QQ Qae Qau Qar QZ.
Import alignment.
Import Qoq Qb8d QbA Qde Qla Qey Qau Qar Qbh QaC Qbk Qa0 QZ QaT Qao.
Import Parameters.
Import Qvk Qy9 Qb8e QPQ.
Theorem Yg85 {F}(s t:state 64 F)child ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:mapped s ->Ya s(strlit "child")child ->YH child ->w2n log+YP<=w2n tx ->Yj7 s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->Ykv s msg 152 ->Ykv s msg 160 ->Yj s child 168=Yj s msg 152 ->Yj s child 176=Yj s msg 160 ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->Yj7 t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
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
assert(Layout:YgV s bs pl rows n bo arr tx log builder msg fence first hp old fresh[wA;wK]).
{ refine(conj Hp(conj Al(conj Lim(conj BsTx(conj TxF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bo(conj Bf(conj Bw(conj(Yf06 s hp _ _ _ Cover G)(conj U(fun b len X=>OB b len(Cover b len X))))))))))))))))). }
assert(IA:List.In wA members)by(apply in_or_app;right;left;reflexivity).
assert(IK:List.In wK members)by(apply in_or_app;right;right;left;reflexivity).
assert(Ne:Yq wA<>Yq wK)by exact(Yf09 _ _ _ U).
pose proof RepA as((_&SA0) &_&_);pose proof RepK as((_&SK0) &_&_);cbn[record_offset]in SA0,SK0.
destruct(L152 hp Hp)as(r1&S1&T1).
assert(E1:r1=wA).
{ apply(Yf08 members);[exact U| |exact IA|].
- exact(YebS s bs pl rows n bo arr tx log _ msg fence first hp old fresh[wA;wK]msg 152 176 r1 Layout ltac:(cbn;tauto)S1(proj1 T1)).
- rewrite S1 in SA0;injection SA0 as E;exact E. }
subst r1.
destruct(L160 hp Hp)as(r2&S2&T2).
assert(E2:r2=wK).
{ apply(Yf08 members);[exact U| |exact IK|].
- exact(YebS s bs pl rows n bo arr tx log _ msg fence first hp old fresh[wA;wK]msg 160 176 r2 Layout ltac:(cbn;tauto)S2(proj1 T2)).
- rewrite S2 in SK0;injection SK0 as E;exact E. }
subst r2.
assert(SA:Yj s child 168=Word(Yq wA))by(rewrite C168;exact S1).
assert(SK:Yj s child 176=Word(Yq wK))by(rewrite C176;exact S2).
pose proof(Yf0B s hp wA child Fr(proj1 T1)Lim)as K176.
destruct(Yf02 s t child ret hp owns members wA wK M Ch G U IA IK Ne T1 T2 SA SK K176 Run)as(Gt&TAt&TKt&Dt&Bt&Keep&Keys).
pose proof(Yf03 s t child ret hp owns members wA wK M Ch G IA IK Ne T1 T2 SA SK K176 Run)as W.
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
assert(Fbs:YoE s t bs 80)by(split;[exact Dt|intros a C;exact(Keep bs 80 a OwnBs C)]).
assert(Ftx:YoE s t tx 72)by(split;[exact Dt|intros a C;exact(Keep tx 72 a OwnTx C)]).
assert(Fmsg:YoE s t msg 176).
{ split;[exact Dt|intros a C;apply(Keep fence(w2n first-w2n fence)a OwnMsg);unfold YA in*;lia]. }
assert(Bot:List.Forall2(YaU t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 Fit80);[|exact Fbs|exact Bo].
intros row Irow;apply in_app_or in Irow as[Old|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ Old)|reflexivity]. }
assert(Bft:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 Fit72);[|exact Ftx|exact Bf].
intros row Irow;unfold tx_rows in Irow;cbn[List.In]in Irow;repeat destruct Irow as[<-|Irow];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Bwt:List.Forall2(YaU t msg)message_access_rows[wA;wK]).
{ apply(transfer_table_bindings s t msg _ _ 176 Fit176);[|exact Fmsg|exact Bw].
intros row Irow;cbn[message_access_rows List.In]in Irow;destruct Irow as[<-|[<-|[]]];cbn;lia. }
assert(New:YgV t bs pl rows n bo arr tx log builder msg fence first hp old fresh[wA;wK]).
{ exact(conj Hpt(conj Al(conj Lim(conj BsTx(conj TxF(conj FM(conj MF(conj FH(conj Bst(conj Tst(conj Bot(conj Bft(conj Bwt(conj Gt(conj U OB))))))))))))))). }
destruct Live as(prior& (rn&L&Live) &Floor).
refine(Yf1z s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh[wA;wK]L(ex_intro _ prior(conj(ex_intro _ rn Live)Floor))Layout New(N.le_refl _)After Dt Bt(fun k I=>Keys k ltac:(cbn in I|-*;tauto)) (fun a=>Keep tx 72 a OwnTx) (fun a=>Keep log YP a ltac:(apply Cover;left;left;right;right;right;left;right;split;reflexivity))_).
intro Ext.
destruct(Ext hp old fresh[wA;wK]Layout)as(Gr&Sep).
assert(Cold:forall q,List.In q(L++fresh) ->forall b len cell,YV q b len ->YA b len cell ->memory t cell=memory s cell).
{ intros q I.
assert(Q:List.In q(L++members)).
{ apply in_or_app;apply in_app_or in I as[I|I];[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Diff:forall z,List.In z[wA;wK] ->Yq q<>Yq z).
{ intros z Z;apply in_app_or in I as[I|I].
- apply(Sep q z I);apply in_or_app;now right.
- apply(Yf0A(old++fresh)[wA;wK]q z U);[apply in_or_app;now right|exact Z]. }
exact(Yf07 _ _ wA wK q W(proj2 Gr q wA Q(in_or_app _ _ _(or_intror IA))(Diff wA ltac:(now left))) (proj2 Gr q wK Q(in_or_app _ _ _(or_intror IK))(Diff wK ltac:(right;now left)))). }
split;[|exact Cold].
intros h o f w Lay.
pose proof Lay as(H&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&G2&_).
rewrite(Ht0 h H)in*.
assert(O:o=old).
{ apply(Yy3 t bs _ hp hp o old Bl Bot);intros q I; [refine(proj1(proj1 G2 q _))|refine(proj1(proj1 Gt q _))];apply in_or_app;left;apply in_or_app;now left. }
assert(Ff:f=fresh).
{ apply(Yy3 t tx _ hp hp f fresh Tr Bft);intros q I; [refine(proj1(proj1 G2 q _))|refine(proj1(proj1 Gt q _))];apply in_or_app;left;apply in_or_app;now right. }
assert(Ww:w=[wA;wK]).
{ apply(Yy3 t msg _ hp hp w[wA;wK]Wa Bwt);intros q I; [refine(proj1(proj1 G2 q _))|refine(proj1(proj1 Gt q _))];apply in_or_app;now right. }
subst o f w;split;[split;[|exact(proj2 Gr)]|exact Sep].
intros q I;apply in_app_or in I as[I|I];[|exact(proj1 Gt q I)].
destruct(proj1 Gr q(in_or_app _ _ _(or_introl I)))as((Base&Width&Wide&Rep) &Apart).
split;[|exact Apart];split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yl6 s t hp hp _ _ _(table_lanes q)_ Rep(N.le_refl _)Width eq_refl Dt Bt).
exact(Cold q(in_or_app _ _ _(or_introl I))).
Qed.
End QbRj.
Module QbRk.
Import Qco.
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
Import QSU QIo QOW Q2i QbD QaU QaG QbL QN QT QJ Qac QQ QaE Qm4 ProtectedGlobal QcK Qaq QaC Qat Qi0 Qpx Qnw QbK Qae Qad Qao.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qy9 Qb4i QjZ QfH QUM Qaj Qw8 Q9u.
Theorem Yg86 {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:Yj7 x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->memory y=memory x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj7 y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Live Mem Dom Byt Keys Before After.
pose proof Live as(pr0& (rn0&L0&N0&C0&D0&T0&R&O0) &_).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
apply(Yer2 x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live);[|apply Keys;cbn;tauto..|exact Before|exact After].
constructor;try assumption.
- unfold Yn in*;rewrite Keys by(cbn;tauto);exact H.
- split;[lia|exact Lim].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _;rewrite Mem;reflexivity.
Qed.
Lemma Yg87 {F} root(start:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo de dv:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall x dst v,reached root start(panLang.Store de dv)x ->Yj7 x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->eval x de=Some(ValWord dst) ->eval x dv=Some v ->forall y,w2n y+8<=w2n Yy ->misses_words y dst(flatten v)) ->Yea root start(fun x=>Yj7 x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo)(panLang.Store de dv).
Proof.
intros Before After Placed x r z At L E Flow.
destruct r as[res|];[destruct res;cbn in Flow;try contradiction;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;discriminate E|].
destruct(YeSp x z de dv E)as(Lc&G&C&Keep).
pose proof L as(pr0& (rn0&L0&N0&C0&D0&T0&R&O0) &_).
pose proof R as(hp&old&fresh&warm&Hp&Al&Lim&_).
apply(Yer2 x z hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L);[|rewrite G;reflexivity..|exact Before|exact After].
constructor;try assumption.
- unfold Yn;rewrite G;exact Hp.
- split;[lia|exact Lim].
- rewrite G;reflexivity.
- rewrite G;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ E)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))).
- intros a Ba;apply Keep;intros dst v De Dv;exact(Placed x dst v At L De Dv a ltac:(change(w2n hp<=w2n Yy)in Lim;lia)).
Qed.
Theorem Yg88 {F} root(start:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo site args:mapped start ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YcQ root start(fun x=>Yj7 x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo)site(strlit "state_restore")args.
Proof.
intros Ms Tx Ord Low Regs Before After s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof(Yeb7 s args p ls rt(proj1 M)En)as ->.
destruct r as[[| | | |v|tag exn|evt]|];cbn in Fin;try contradiction.
- destruct(Y4j _ _ _ Run)as(w&W&_& ->).
apply(YWL w(empty_locals w)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _);[reflexivity|].
match type of W with witer _ _ ?st _=>set(e:=st)in W end.
destruct(YWL s e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)as(prior& (rn&L&N&Cap&D&T&R&O&E&Cv) &Floor).
exists prior;split;[|exact Floor].
assert(Me:mapped e)by exact M.
exact(Yer5 e w tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
- subst tag;exfalso.
refine(YjZ(Yh guestFn_state_restore,set_locals ls(dec_clock s))(proj1 M)_ _ _ Run exn eq_refl).
exact(Ysq s _ args _ ls rt(proj1 M)En restore_quiet).
Qed.
Import Q9g QfU SiteTracker Qbo.
Local Definition binding_check f:=forallb(fun k=>globals_check k(routine_keeps_global k 6)(Yoy f))Yet7.
Local Example nonjournal_finish:forallb(fun f=>match YAY f with|finish_other=>true|_=>binding_check f end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64) (builder:builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>Yj7 x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Lemma Yg89(x y:state 64 F):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Proof.
intros Before After E D B L;apply(Yg86 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(f_equal fst E)D B);[|exact Before|exact After].
intros k _;rewrite(f_equal snd E:globals y=globals x);reflexivity.
Qed.
Definition Yg8A:= (forall site f args x body ls rt r z,finish_allow f=true ->lreach root start site x ->YN site f args ->P x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->match YAY f with|finish_free=>True|finish_other=>f<>strlit "state_restore" ->P z|_=>YQh x f args end) /\ (forall de dv x,YebB(panLang.Store de dv)=true ->lreach root start(panLang.Store de dv)x ->P x ->exists ev,YE x ev/\YH ev).
Theorem Yg8B:mapped start ->empty_word start ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yg8A ->ProofBatch0063.QfU.Yxm root start P(Yh guestFn_finish_child).
Proof.
intros M Empty Tx Ord Low Regs Before After(Calls&Stores).
refine(Yet6 root start P M(fun x y=>Yg89 x y Before After) (fun s t E=>YWL s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E)_ _ _).
- intros k e K x r z Visit L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|contradiction].
apply(Yg86 x(set_global k v x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L eq_refl eq_refl eq_refl);[|exact Before|exact After].
intros key I;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity];destruct K as[->| ->];cbn in I;repeat destruct I as[I|I];try contradiction;injection I as I;discriminate I.
- intros de dv H x r z Visit Live E Flow.
refine(Yg87(panLang.Store de dv)x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo de dv Before After _ x r z(reached_root _ _)Live E Flow).
intros u dst val At L Dst Val a Below.
destruct(Ya4 _ _ _ _ At)as[(_& <-)|(q&m&Edge&_)];[|inversion Edge].
destruct(Stores _ _ _ H Visit L)as(ev&Ev&Fr);destruct(YrK _ _ _ _ _(Yaa _ _ _ _ Visit)Empty)as(empty&Name).
cbn[YebB]in H;destruct(YjY de)as[k|]eqn:Off in H;[|discriminate H].
assert(Word:w2n k<280/\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YXw _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(Ydgd _ _ _ Name _ Val)]. }
destruct Word as(Offset&w& ->);rewrite(Yd8s x de k ev dst Off Ev Dst).
cbn;split;[apply(YqX ev(w2n k)a Fr Offset);change(w2n a+8<=scratchStart)in Below;lia|exact Logic.I].
- intros site f args Pick Here x body ls rt r z At L En Run Flow.
pose proof(Yaa _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Mx.
pose proof(Calls site f args x body ls rt r z Pick At Here L En Run Flow)as Site.
destruct(decide(f=strlit "state_restore"))as[->|Other].
{ exact(Yg88 root start bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo site args M Tx Ord Low Regs Before After x body ls rt r z Path L En Run Flow). }
destruct(classic(YAY f=finish_other))as[Special|Standard].
{ rewrite Special in Site;exact(Site Other). }
assert(Layout:YQh x f args).
{ destruct(YAY f)eqn:Kind;try contradiction;try exact Site.
unfold YQh;rewrite Kind;exact Logic.I. }
pose proof(Yet1 x z f args body ls rt r Mx(YrK _ _ _ _ _ Path Empty)En Layout Run Flow)as S.
destruct S as(Keys&Words);pose proof Pick as Choice;unfold finish_allow,QOW.finish_allow in Choice;apply existsb_exists in Choice as(g&In&Same);apply bool_decide_spec in Same;subst g;pose proof(proj1(forallb_forall _ _)nonjournal_finish f In)as Static;change(match YAY f with finish_other=>true|_=>binding_check f end=true)in Static;assert(Bind:binding_check f=true)by(destruct(YAY f);try exact Static;contradiction);apply(Yer3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After(set_locals ls(dec_clock x))z body r(YWL x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L)Run); [intros key I;apply Keys;cbn in I|-*;tauto|intros key I;pose proof(proj1(forallb_forall _ _)Bind key I)as Checked;rewrite<-(YEJ x f args body ls rt(proj1 Mx)En)in Checked;exact(globals_check_sound key _(YvL key 6)body Checked(set_locals ls(dec_clock x))z r(proj1 Mx)Run)|exact Words].
Qed.
End Finish.
End QbRk.
Module QbRl.
Import QZ QbRj Qla QaU Qaq QJ Qac.
Import QbRk Qb4i Qy9 Qb5i QRD Q2i QOW SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaE Qat Qao QaG QQ Qa2 QCh Q7Y QQp Q9E Qpa QbL Qi0 QT QN QaU QU QbK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import Qam Qaki Qakh QUk Qbs Qae Qad.
Section Footprints.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>Yj7 x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma Yg8C(s t:state 64 F)child rv:mapped s ->Ya s(strlit "child")child ->YJn(memory s)child 168 264 ->YJn(memory s)child 176 272 ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return rv),t) ->P s ->P t.
Proof.
intros M Child A B Run L.
destruct(Yet8 s t child rv M Child A B Run)as(Keys&Words).
apply(Yer3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After s t _ _ L Run).
- intros k In;apply Keys;cbn in In|-*;tauto.
- intros k In;refine(YbP k _(YbL k 12)(Yh guestFn_rollback_child_access)_ s t _(proj1 M)Run).
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- exact Words.
Qed.
Lemma Yg8D(s t:state 64 F)ev rv:mapped s ->YE s ev ->YH ev ->YetH s ev ->evaluate(Yh guestFn_incorporate_child_on_success,s)=(Some(panSem.Return rv),t) ->P s ->P t.
Proof.
intros M Ev Fr Input Run L.
destruct(YetI s t ev rv M Ev Fr Input Run)as((_&Words) &_).
destruct Input as(child&Ch&Gap&logs&tab&LogFit&TabFit&Logs&Table).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YetG s t ev child logs tab rv(proj1 M)Ev Ch ltac:(change(dimword 64)with 18446744073709551616;lia)Gap LogFit TabFit Logs Table Run)as(G&_).
apply(Yer3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After s t _ _ L Run); [intros;now rewrite G|intros;now rewrite G|exact Words].
Qed.
Lemma Yg8E(s t:state 64 F)ev rv:YE s ev ->YH ev ->empty_word s ->Ya s(strlit "n")(n2w 0) ->evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->P s ->P t.
Proof.
intros Ev Fr(empty&Empty)Arg Run L.
destruct(Y9k s t ev empty rv Arg Ev Empty Run)as(G&Words).
apply(Yer3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After s t _ _ L Run); [intros;now rewrite G|intros;now rewrite G|].
intros a Low;apply Words;intros i In;apply(YqX ev i a Fr); [destruct In as[<-|[<-|[<-|[]]]]|];lia.
Qed.
Theorem Yg8F(call z:state 64 F)ev len cap rv:mapped call ->YE call ev ->YH ev ->Ya call(strlit "n")len ->eval call(Ybb(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->evaluate(Yh guestFn_set_retdata,call)=(Some(panSem.Return rv),z) ->P call ->P z.
Proof.
intros M Ev Fr Arg Cap Grow Run L.
pose proof L as(prior& (rn&rows0&_&_&_&_& (hp&old&fresh&warm&Ptr&Al&Max&_) &_) &_).
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(YqX ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
pose proof(Ydef call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct(Yddw call z ev hp len cap rv(proj1 M)Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia)Arg Cap Grow Small Run)as(Keys&Bounds&Destination&Used&Capacity&W).
set(top:=Ydds hp len)in*.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Frame:table_heap_frame call z hp top).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys,FLOOKUP_UPDATE;reflexivity|unfold top,Ydds,Yac;apply aligned_align|lia|now rewrite Keys,FLOOKUP_UPDATE|now rewrite Keys,FLOOKUP_UPDATE|exact Dom|exact Byte|exact Keep]. }
apply(Yer2 call z hp top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Frame); [now rewrite Keys,FLOOKUP_UPDATE|now rewrite Keys,FLOOKUP_UPDATE|now rewrite Keys,FLOOKUP_UPDATE|exact Before|exact After].
Qed.
End Footprints.
Import QbOY Qvk Ql8 Qey QBW QRs QbQy Qnn Qql QeK QfI QJN Qab.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64) (builder:builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>Yj7 x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Definition Yg8G(s:state 64 F)body(result:option(panSem.result 64)):=exists child rv,body=Yh guestFn_rollback_child_access/\result=Some(panSem.Return rv) /\ Ya s(strlit "child")child/\YH child/\Ykv s msg 152/\Ykv s msg 160/\ Yj s child 168=Yj s msg 152/\Yj s child 176=Yj s msg 160.
  Definition Yg8H(x s:state 64 F)body(result:option(panSem.result 64)):=exists child parent rv hp old fresh warm L,body=Yh guestFn_incorporate_child_on_success/\result=Some(panSem.Return rv) /\ reached Ydl x(Yh guestFn_incorporate_child_on_success)s/\ YH parent/\w2n child+280<=w2n parent/\YE s parent/\Ya s(strlit "child")child/\ YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L/\ YgV s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ let R:=merge_protected bs tx msg(L++(old++fresh)++warm)parent fence in Yje s parent R/\Yvy x R.
Definition Yg8I(x s:state 64 F)body(result:option(panSem.result 64)):=exists child parent previous rv,body=Yh guestFn_incorporate_child_on_success/\result=Some(panSem.Return rv) /\ reached Ydl x(Yh guestFn_incorporate_child_on_success)s/\ YH parent/\w2n child+280<=w2n parent/\Ya x(strlit "child")child/\Ya s(strlit "child")child/\ Yer x parent previous bs pl rows n bo arr tx log builder msg fence first/\ Ycx x bs tx msg fence first[(parent,previous)] /\YcC x parent previous/\ Ykp x bs tx msg fence first parent/\ packet_live x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Lemma Yg8J x s body result:mapped x ->Yl s=Yl x ->Yg8I x s body result ->Yg8H x s body result.
Proof.
intros M Same(child&parent&prev&rv& -> & -> &Visit&Fr&Gap&Cx&Cs&Stack&Chain&Full&Logs&Live).
destruct(YMC x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live)as(L&Rows&Apart).
destruct(Yfya x s child parent prev bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L M Same Fr Gap Cx Stack Chain Full Logs Rows Apart)as(hp&old&fresh&warm&Lay&Both).
exists child,parent,rv,hp,old,fresh,warm,L.
assert(Ev:YE s parent)by(unfold YE;rewrite(f_equal(@globals 64 F)Same:globals s=globals x);exact(proj1(proj1 Stack))).
exact(conj eq_refl(conj eq_refl(conj Visit(conj Fr(conj Gap(conj Ev(conj Cs(conj Rows(conj Lay Both))))))))).
Qed.
Definition Yg8K:= (forall site f args x body ls rt r z,finish_allow f=true ->SiteTracker.lreach root start site x ->YN site f args ->P x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->match YAY f with|finish_free=>True|finish_copy=>Yet2 x args|finish_other=>f<>strlit "state_restore" ->~handled_child_return(set_locals ls(dec_clock x))body r ->~Yg8G(set_locals ls(dec_clock x))body r ->~Yg8H x(set_locals ls(dec_clock x))body r ->~Yg8I x(set_locals ls(dec_clock x))body r ->P z|_=>YQh x f args end) /\ (forall de dv x,YebB(panLang.Store de dv)=true ->SiteTracker.lreach root start(panLang.Store de dv)x ->P x ->exists ev,YE x ev/\YH ev).
Theorem Yg8L:mapped start ->empty_word start ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yg8K ->Yg8A root start bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros M Empty Before After(Calls&Stores);split;[|exact Stores].
intros site f args x body ls rt r z Pick Path Here L En Run Flow.
pose proof(Calls site f args x body ls rt r z Pick Path Here L En Run Flow)as H.
apply SiteTracker.Yaa in Path.
destruct(YAY f)eqn:Kind;try exact H.
{ pose proof(Yet4 f Kind)as ->;change(Yesy x args).
exact(Yet3 x z args body ls rt r(path_mapped _ _ _ _ M Path)En Run Flow H). }
intro Other;set(call:=set_locals ls(dec_clock x))in*.
assert(Mc:mapped call)by exact(path_mapped _ _ _ _ M Path).
assert(Ec:empty_word call)by exact(YrK _ _ _ _ _ Path Empty).
assert(Lc:P call)by exact(YWL x call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L).
destruct(classic(Yg8G call body r))as[(child&rv& -> & -> &Ch&Fr&A&B&C&D)|Cold].
{ exact(Yg85 call z child rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Mc Ch Fr After Lc A B C D Run). }
destruct(classic(Yg8H x call body r))as[(ch&p&rv&hp&old&fresh&warm&rows0& -> & -> &Visit&Fr&Gap&Ev&Ch&Live&Lay&Own&Union)|NoMerge].
{ exact(YfyZ x call z ch p rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp old fresh warm rows0 Mc eq_refl Visit Fr Gap Ev Ch After Live Lay Own Union Run). }
destruct(classic(handled_child_return call body r))as[Done|No];[|exact(H Other No Cold NoMerge(fun R=>NoMerge(Yg8J x call body r Mc eq_refl R)))].
destruct Done as[child rv Ch A B|ev rv Ev Fr Input|ev rv Ev Fr Arg|ev len cap rv Ev Fr Arg Cap Grow].
- exact(Yg8C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After call z child rv Mc Ch A B Run Lc).
- exact(Yg8D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After call z ev rv Mc Ev Fr Input Run Lc).
- exact(Yg8E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After call z ev rv Ev Fr Ec Arg Run Lc).
- exact(Yg8F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After call z ev len cap rv Mc Ev Fr Arg Cap Grow Run Lc).
Qed.
End Finish.
End QbRl.
Module QbRm.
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
Import QE7 QeN.
Import SiteTracker QEQ Qex Qr6 QZ Qaq QN QT QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yg8M {F}(e u:state 64 F)q args rec kind:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 16=panSem.Word kind ->kind<>n2w 2 ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "create_finish")args ->False.
Proof.
intros Cur Tag Other R Here.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ pose proof(Yf0 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
lazymatch type of Ev2 with eval ?sn _=Some ?a=>assert(T:a=ValWord kind)by(apply(YFv sn rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
subst v2.
cbn[eval set_var set_locals locals]in Test;rewrite !FLOOKUP_UPDATE in Test.
change(Some(ValWord(if asm.word_cmp asm.Equal kind(n2w 2)then n2w 1 else n2w 0))=Some(ValWord gwz))in Test.
assert(Z:asm.word_cmp asm.Equal kind(n2w 2)=false)by(cbn[asm.word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
rewrite Z in Test;injection Test as<-.
pose proof(Yf0 _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I.
Qed.
End QbRm.
Module QbRn.
Import QHU Q6O.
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
Import SiteTracker Quz QZ Qao QaG Qaq QQ Qae QN QT QJ Qac.
Open Scope N_scope.
Import QcI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QiV QbR3 QbRQ QbRl Qbw Qla Qcq Qb1 QqN QaU.
Import extra.
Lemma Yg8N {F}(e x z:state 64 F)q args rec kind child msg body ls rt r:mapped e ->YE e child ->YH child ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 16=panSem.Word kind ->kind<>n2w 2 ->Ybi e child msg ->Ykv e msg 152 ->Ykv e msg 160 ->lreach(Yh guestFn_finish_child)e q x ->YN q(strlit "rollback_child_access")args ->QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yg8G msg(set_locals ls(dec_clock x))body r.
Proof.
intros M Ev Fr Cur Tag Kind(A&B)AA AK At Here Enter Run Flow.
pose proof(Yaa _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(Yg6u e x q args At Here)as[Bad|(ds&Ds&Mem&_&Keys& -> & ->)].
{ exact(False_rect _(Yg5Z e rec kind Cur Tag Kind Bad)). }
cbn[YN Yir Y6B]in Here;destruct Here as(_& <-).
destruct Enter as(vs&Args&Lk&_);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP Yi(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold YE in Ev;rewrite(YU5 e ds Ds),Ev in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock ds))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yk2 _(YkB 4)(Yh guestFn_rollback_child_access)ltac:(vm_compute;reflexivity)en z _(proj1 Mx)Run). }
assert(Link:forall off,Ykv e msg off ->Ykv en msg off).
{ intros off L hp H.
change(Yn ds hp)in H;unfold Yn in H;rewrite Keys in H by discriminate.
destruct(L hp H)as(row&Slot&R);exists row;split.
- unfold Yj;rewrite(Mem:memory en=memory e);exact Slot.
- exact(Yid e en hp row Mem(eq_trans(proj2 Mx)(eq_sym(proj2 M)))(YHk _ _ _ _ Path)R). }
exists child,rv;refine(conj eq_refl(conj eq_refl(conj Lm(conj Fr(conj(Link 152 AA)(conj(Link 160 AK)_)))))).
split;rewrite !Ybs,(Mem:memory en=memory e);[now rewrite A|now rewrite B].
Qed.
End QbRn.
Module QbRo.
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
Import QN QZ QP5.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbQy Qnn Qy9 QaE Qab Qae Qoq Qau QlS.
Lemma switch_packet_live {F}(e x s:state 64 F)parent prev bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:Yl x=Yl(YfL e parent prev) ->Yl s=Yl x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->packet_live e e parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->packet_live x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Frame Same Before After(prior&R&Fl&Apart).
pose proof R as(rn&L&_&_&_&_& (hp&old&fresh&warm&Ptr&Al&Lim&_) &_).
assert(Mx:memory x=memory e)by exact(f_equal(@memory 64 F)Frame).
assert(M:memory s=memory e)by exact(f_equal(@memory 64 F)(eq_trans Same Frame)).
assert(D:memaddrs s=memaddrs e)by exact(f_equal(@memaddrs 64 F)(eq_trans Same Frame)).
assert(B:be s=be e)by exact(f_equal(@be 64 F)(eq_trans Same Frame)).
assert(Gl:globals s=globals(YfL e parent prev))by exact(f_equal(@globals 64 F)(eq_trans Same Frame)).
assert(H:Yn s hp)by(unfold Yn;rewrite Gl;unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact Ptr).
exists prior;split.
- refine(Yer1 e s hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R _ _ _ _ Before After).
+constructor;try assumption;try solve[split;[lia|exact Lim]|intros;now rewrite M];rewrite Gl;unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
+rewrite Gl;unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
+rewrite Gl;unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
+rewrite Gl;unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
- split;[exact Fl|].
intros h r P(Base&Width&Wide&Content)Reg.
unfold Yn in H,P;rewrite H in P;injection P as<-.
unfold YcK,YeP,Yj;unfold Yau;cbn beta.
unfold YcK,YeP,Yj;rewrite Mx.
specialize(Apart hp r Ptr);unfold Yau,YcK,YeP,Yj in Apart.
apply Apart;[|exact Reg].
refine(conj Base(conj Width(conj Wide _))).
apply(Yl6 s e hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)).
intros;now rewrite M.
Qed.
End QbRo.
Module QbRp.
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
Import QU QN Qao QQ Qn2 Qql QZ QT Qc1 QK4 QeK QfI Qcp QbQy QaE QnA QJN SiteTracker QaG Qaq QJ Qac QiV QbR3 QbRl Qbw QqN QaU QbRo QbR2 QbRS Ql8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yg8O {F}(e x z:state 64 F)q args rec kind child parent prev message body ls rt r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:mapped e ->Ya6 e child rec ->Yjd e rec parent prev kind message ->kind<>n2w 2 ->w2n child+280<=w2n parent ->YH parent ->YV5 e parent ->Yfh bs pl rows n bo arr tx log builder msg fence first e ->Ycx e bs tx msg fence first[(parent,prev)] ->YcC e parent prev ->Ykp e bs tx msg fence first parent ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->packet_live e e parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->lreach(Yh guestFn_finish_child)e q x ->YN q(strlit "incorporate_child_on_success")args ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yg8I bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo x(set_locals ls(dec_clock x))body r.
Proof.
intros M Stack Link Kind Gap Fr Saved Joint C Full Logs Before After Live At Here Enter Run Flow.
pose proof Stack as(Ev&Cur&_).
pose proof Link as(_&_&Tag&_).
pose proof(Yaa _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(Yg6x e x q args At Here)as[Bad|(ds&Ds&Mem&_&Keys& -> & ->)].
{ exact(False_rect _(Yg5Z e rec kind Cur Tag Kind Bad)). }
cbn[YN Ydl]in Here;destruct Here as(_& <-).
pose proof Enter as(vs&Args&Lk&_);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold YE in Ev;rewrite(YU5 e ds Ds),Ev in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock ds))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yk2 _(YkB 8)(Yh guestFn_incorporate_child_on_success)ltac:(vm_compute;reflexivity)en z _(proj1 Mx)Run). }
pose proof(Yg5X e ds rec parent prev kind message Cur Link Kind Ds)as Frame.
assert(Index:Yer ds parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YRH e child rec parent prev bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Dom:memaddrs ds=memaddrs e)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byte:be ds=be e)by exact(f_equal(@be 64 F)Frame).
assert(ChainD:Ycx ds bs tx msg fence first[(parent,prev)]).
{ eapply YfGM;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Full.
- intros k InK;apply Keys;destruct InK as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate. }
assert(Pd:YcC ds parent prev).
{ apply(Yoi e ds parent prev Full Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by discriminate;auto. }
assert(Ld:Ykp ds bs tx msg fence first parent).
{ intros l data cap Slot Data Cap Small Low;unfold Yj in Slot,Data,Cap;rewrite Mem in Slot,Data,Cap.
destruct(Logs l data cap Slot Data Cap Small Low)as(High&owns&Rt&O).
split;[exact High|exists owns;split;[|exact O]].
apply(Yjg e ds bs tx msg fence first owns Rt Dom Byte).
- intros k InK;apply Keys;destruct InK as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros;now rewrite Mem. }
assert(Visit:reached Ydl ds(Yh guestFn_incorporate_child_on_success)en).
{ eapply reached_child;[apply reached_root|eapply called_run;exact Enter]. }
exists child,parent,prev,rv.
refine(conj eq_refl(conj eq_refl(conj Visit(conj Fr(conj Gap(conj _(conj Lm(conj Index(conj ChainD(conj Pd(conj Ld _))))))))))).
- unfold Ya;now rewrite(YU5 e ds Ds).
- exact(switch_packet_live e ds en parent prev bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Frame eq_refl Before After Live).
Qed.
End QbRp.
Module QbRq.
Import QaU Qaq QJ.
Import Qy9 Qb5i QRD Q2i QOW SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qat Qao QaG QQ QT QN QaU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import QbRl QbRm QR0 QAJ Qc1 QbRn Qn2 QbQw QbQz QbRp QbQy QeK QfI QJN QK4 Qcp QaE.
Definition message_writers:=map strlit["incorporate_child_on_success"].
Lemma Yg8P f:finish_allow f=true ->List.In f message_writers \/YAY f=finish_free \/YAY f=finish_local \/f=strlit "create_finish" \/f=strlit "state_restore" \/f=strlit "frame_exception" \/f=strlit "rollback_child_access" \/f=strlit "stack_push" \/f=strlit "set_retdata" \/f=strlit "memcpy".
Proof.
unfold finish_allow;rewrite existsb_exists;intros(g&I&E);apply bool_decide_spec in E;subst f.
unfold finish_names in I;cbn[map List.In]in I.
repeat destruct I as[<-|I];try contradiction;first[solve[right;left;reflexivity]|solve[right;right;left;reflexivity]|solve[left;unfold message_writers;cbn[map List.In];auto 6]|right;right;right;auto 8].
Qed.
Section Message.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64) (builder:builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>Yj7 x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Local Abbreviation root:=(Yh guestFn_finish_child).
Definition Yg8Q:=forall site f args x body ls rt r z,List.In f message_writers ->SiteTracker.lreach root start site x ->YN site f args ->P x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->match YAY f with|finish_free=>True|finish_copy=>Yet2 x args|finish_other=>~handled_child_return(set_locals ls(dec_clock x))body r ->~Yg8G msg(set_locals ls(dec_clock x))body r ->~Yg8H bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo x(set_locals ls(dec_clock x))body r ->~Yg8I bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo x(set_locals ls(dec_clock x))body r -> (f=strlit "incorporate_child_on_success" ->exists rec parent,FLOOKUP(globals start)(strlit "cur_cont")=Some(ValWord rec) /\memory start rec=panSem.Word parent/\ ~packet_live start start parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo/\ Yg5P start parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo) ->P z|_=>YQh x f args end.
Theorem Yg8R child rec parent previous kind message:mapped start ->P start ->Ya6 start child rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n child+280<=w2n parent ->YV5 start parent ->Ycx start bs tx msg fence first[(parent,previous)] ->YcC start parent previous ->Ykp start bs tx msg fence first parent ->Yjd start rec parent previous kind message ->kind<>n2w 2 ->YH child ->YH parent ->Yfh bs pl rows n bo arr tx log builder msg fence first start -> (forall q t args,lreach root start q t ->YN q(strlit "memcpy")args ->Yet2 t args) -> (forall q t args,lreach root start q t ->YN q(strlit "stack_push")args ->YQh t(strlit "stack_push")args) -> (forall q t args body ls rt r z,lreach root start q t ->YN q(strlit "set_retdata")args ->QJ.entry_call t(strlit "set_retdata")args body ls rt ->evaluate(body,set_locals ls(dec_clock t))=(r,z) ->Yah r ->handled_child_return(set_locals ls(dec_clock t))body r) ->Yg8Q ->Yg8K root start bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros M Live Stack Before After Gap Saved Chain Full Logs Link Kind Fc Fp Joint Copy Push Ret Sites.
pose proof Link as(Par&_&Tag&_);pose proof Stack as(A&C&_).
assert(Local:forall q u,SiteTracker.lreach root start q u ->exists ev,YE u ev/\YH ev).
{ intros q u;exact(YfPx start u q child rec parent(proj1 M)A C Par Fc Fp). }
split;[|intros d v x _ R _;exact(Local _ x R)].
intros q f args x body ls rt r z Pick R Here Px En Run Flow.
destruct(Yg8P f Pick)as[I|[Free|[Loc|[->|[->|[->|[->|[->|[->| ->]]]]]]]]].
- pose proof(Sites q f args x body ls rt r z I R Here Px En Run Flow)as H.
destruct(YAY f);try exact H.
intros _ Done Cold Merge Packet;apply(H Done Cold Merge Packet).
intros Eq;subst f;exists rec,parent;split;[exact C|split;[exact Par|]].
assert(No:~packet_live start start parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo).
{ intro Rsv;apply Packet.
exact(Yg8O start x z q args rec kind child parent previous message body ls rt r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo M Stack Link Kind Gap Fp Saved Joint Chain Full Logs Before After Rsv R Here En Run Flow). }
split;[exact No|].
destruct(Yg5Q start parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live);tauto.
- rewrite Free;exact Logic.I.
- rewrite Loc;unfold YQh;rewrite Loc;exact(Local q x R).
- exfalso;exact(Yg8M start x q args rec kind C Tag Kind R Here).
- change(YAY(strlit "state_restore"))with finish_other;intro Ne;contradiction.
- exfalso;exact(Yfri start x q args R Here).
- change(YAY(strlit "rollback_child_access"))with finish_other.
intros _ _ NoWarm;exfalso;apply NoWarm.
pose proof(YRv start bs pl rows n bo arr tx log builder msg fence first Joint)as(_&_&AA&AK).
destruct Joint as(_& (ev&rc&a&b&_&_&_& (Ev&_) &_&_&Links) &_).
unfold YE in Ev,A;rewrite A in Ev;injection Ev as<-.
exact(Yg8N start x z q args rec kind child msg body ls rt r M A Fc C Tag Kind Links AA AK R Here En Run Flow).
- change(YAY(strlit "stack_push"))with finish_stack;exact(Push q x args R Here).
- change(YAY(strlit "set_retdata"))with finish_other.
intros _ Bad;exfalso;exact(Bad(Ret q x args body ls rt r z R Here En Run Flow)).
- change(YAY(strlit "memcpy"))with finish_copy;exact(Copy q x args R Here).
Qed.
End Message.
End QbRq.
Module QbRr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QgB Qaz QfX Qhj QbL Qb9 QN QQ QrL Qag.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qzw QbW QaG Qb4i Qy9 QoD Qat QaE.
  Theorem Yg8S {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=YhG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->G s ->Live s ->Ycp t ->evaluate(YxA,s)=(None,t) ->G t/\Live t.
Proof.
intros G Live Before After Ms Gs Ls Stack Run.
destruct(YbM _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ynl,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayM _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(ev&rec&Fr&Lo&Gap&Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yaf true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Ynl,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YE en ev)by(unfold YE;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(Yup en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split.
{ eapply YvS;[exact Ms|exact D|exact B|exact Keys|exact(K _ ltac:(do 3 right;now left))|intros;apply Words;lia|exact Gs]. }
apply(YWL u(set_locals(locals s)u)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl).
apply(Yer3 bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)Before After en u Ynl _(YWL s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ls)Body).
- intros key I;apply Keys;apply in_or_app;now left.
- intros key I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap key allow _(Ynl,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros a Bound;apply Words;lia.
Qed.
End QbRr.
Module QbRs.
Import QbR QbQz QbR0 QbQy QbR5 Q2i Qb99 Qb4m Qb8i Q3U Qb3.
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
Import QN QQ Qzw Qat QT Qcw QrL Qds.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaQ QbRd QcM QZ Qt4 QoD QaE QbRi Qab QJ QAm QcK QgB FrameIterationWork QdQ Quv Qn6 Qag Qb9 QU Qge Ql3.
Local Example YfB:Yoy(strlit "finish_child")=Yh guestFn_finish_child.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg8T {F}(ep y:state 64 F):mapped ep ->evaluate(Yf8,ep)=(None,y) ->exists en z,Yl en=Yl ep/\reached Yf8 ep Qcw.finish_body en/\ ((exists rv,evaluate(Qcw.finish_body,en)=(Some(panSem.Return rv),z) /\Yl y=Yl z) \/ (exists exn,evaluate(Qcw.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\ exists h u,Yl h=Yl z/\evaluate(YxA,h)=(None,u) /\Yl y=Yl u)).
Proof.
intros M Run.
set(x:=set_var(strlit "err2")(ValWord(n2w 0))ep).
assert(At:reached Yf8 ep YHJ x)by(eapply reached_child;[apply reached_root|apply dec_run;reflexivity]).
unfold Yf8 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
match type of Run with context[if ?c then _ else _]=>destruct c end;[|discriminate Run].
destruct(evaluate(YHJ,_))as[o u]eqn:Ci in Run;injection Run as Eo Ef;subst o y.
change(evaluate(YHJ,x)=(None,u))in Ci.
unfold YHJ in Ci;rewrite evaluate_eqn in Ci;cbn[evaluate_body]in Ci.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Ci;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Ci;[|discriminate].
destruct(clock x=?0)eqn:Tick in Ci;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Ci.
assert(Enter:QJ.entry_call x(strlit "finish_child")[]b ls rt)by(exists vs;auto).
pose proof(YEJ x _[]b ls rt(proj1 M)Enter)as Eb;rewrite YfB in Eb;subst b.
set(en:=set_locals ls(dec_clock x)).
assert(Site:reached Yf8 ep Qcw.finish_body en).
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
Import QbRq QaG QbRr Qcp Qaj.
Import QbRl QbRk Qb4i QbK QbL QaC SiteTracker.
Section Finish.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Local Abbreviation Move:=(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Let Live:=YhG(F:=F)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Local Abbreviation Shift:=(YyH bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Definition Yg8U(en z:state 64 F):=Live z \/Yg8K Qcw.finish_body en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96).
Definition Yg8V(x en z:state 64 F):= ((exists start,YbX start x/\Yv6 start x bs tx msg fence first) /\ Yg7v bs pl rows n bo arr tx log buf msg fence first x address(w2n packet+96) /\ (forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Yj en rec 16=panSem.Word(n2w 2) ->G z/\Yg8U en z) /\ (Yg7s bs pl rows n bo arr tx log buf msg fence first en ->Yg8U en z \/ (forall rec parent,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=panSem.Word parent -> (exists child prev rest,YaI x child rec((parent,prev)::rest)) -> ~packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96) ->Yg5P x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96) ->Yg8Q en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)))) \/G z/\Yg8U en z.
Definition Yg8W(x en z y:state 64 F):=(G y/\Live y) \/Yg8V x en z.
Definition Yg8X(x y:state 64 F):Prop:=forall ep,evaluate(QdQ.epilogue_call,x)=(None,ep) -> (G ep ->Live ep ->YkO x ep ->eval ep YlE=Some(ValWord(n2w 0)) ->reached Ybq x Yf8 ep ->evaluate(Yf8,ep)=(None,y) ->Ycp y/\ forall en,Yl en=Yl ep ->reached Yf8 ep Qcw.finish_body en ->G en ->Live en ->YkO x en -> (forall z rv,evaluate(Qcw.finish_body,en)=(Some(panSem.Return rv),z) ->Yl y=Yl z ->Yg8W x en z y) /\ (forall z exn,evaluate(Qcw.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) ->Yg7Z en \/Yg8W x en z y)).
Theorem Yg8Y(x y:state 64 F):mapped x ->Ycp x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G x ->Ya x(strlit "done")(n2w 1) ->evaluate(Ybq,x)=(None,y) ->Yg8X x y ->(G y/\Yetf bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)y) /\ (Ya y(strlit "go")(n2w 0) \/Ycp y/\Live y).
Proof.
intros M(ev0&r0&Fr0&RecLow&_&Act0&Cur0&Empty&_)Lx Fit Before After LowLog Addr Pl Bo Gx Done Run Sites.
destruct(YetV x y Done Run)as(ep&_&Epi&Branch).
pose proof(Sites ep Epi)as Child.
pose proof(Yf17 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep M Gx Lx Fit Before After LowLog Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(YI _ _ _ _ Epi M)as Me.
assert(Tx:88<=w2n tx)by lia.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Yer6 x ep bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)M Lx Tx Addr LowLog Reg Before After Epi)as Le.
destruct Branch as[(Stop&Root)|(Test&At&Arm)].
- split;[|now left]. split.
2:{ right;exists ep,y;exact(conj Me(conj Le(conj Root eq_refl))). }
destruct(evaluate_invariants _ _ _ _ Root)as(D&_&B&_).
assert(K:forall k,keeps_key k(fun _=>false)YoN=true ->FLOOKUP(globals y)k=FLOOKUP(globals ep)k).
{ intros k Key;refine(Yap k(fun _=>false)_(YoN,ep)(proj1 Me)Key _ _ Root).
apply forallb_forall;intros item _;reflexivity. }
eapply YvS;[exact Me|exact D|exact B| |apply K;reflexivity|intros;now rewrite(YNJ _ _ Root)|exact Ge].
intros k InK;unfold Yi7,YmO in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;apply K;reflexivity.
- destruct(Child Ge Le High Test At Arm)as(Stack&Body).
enough(Both:G y/\Live y)by exact(conj(conj(proj1 Both)(or_introl(proj2 Both)))(or_intror(conj Stack(proj2 Both)))).
destruct(Yg8T ep y Me Arm)as(en&z&Same&Visit&Exit).
pose proof(Move ep en Same Ge)as Gen.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Same;exact Me).
pose proof(Yps x ep en High(Ynk ep en Same))as Hentry.
pose proof(Shift ep en Same Le)as Len.
assert(Een:empty_word en)by exact(YrK _ _ _ _ _ Visit(YrK _ _ _ _ _ At Empty)).
destruct(Body en Same Visit Gen Len Hentry)as(Normal&Raised).
assert(Post:forall result,((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Qcw.finish_body,en)=(Some result,z) ->Yg8V x en z ->G z/\Yg8U en z).
{ intros result Flow Eval[((start&Bank&Head) &Fields&Create&Msg)|Gz];[|exact Gz].
pose proof(YAO x ep en bs tx msg Replay(YzK ep en bs tx msg Same))as Ext.
pose proof(Yqa en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(Yfa x ep en bs tx msg fence first Pres(Ya3 ep en bs tx msg fence first Same))as Reservations.
pose proof(Yf0L x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:Yg7t bs tx log msg fence first x).
{ intros owns RT b len O Sep.
exact(Yf1g x bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)owns b len Lx RT O Sep). }
destruct(Yg7y bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt(proj1(proj1(proj2 Gen)))ReservedWords(YerH x ep en log Same Pass)Seed(Yg7w bs pl rows n bo arr tx log buf msg fence first x address(w2n packet+96)Lx Fields))as[(Entry&Back)|(ptr&Cur&Tag)];[|exact(Create ptr Cur Tag)].
specialize(Msg Entry).
destruct Entry as(J&child&rec&parent&prev&kind&message&St&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&Rlog).
split.
2:{ destruct Msg as[Direct|Sites0];[exact Direct|right].
pose proof St as(Ac&Cur&_).
assert(Fc:child=ev0).
{ unfold YE in Ac,Act0.
rewrite(proj1(proj2 Hentry)_(or_introl eq_refl))in Ac;rewrite Act0 in Ac;now injection Ac. }
assert(CurX:FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(proj1(proj2 Hentry)_(or_intror(or_introl eq_refl)));exact Cur. }
assert(WordX:memory x rec=panSem.Word parent).
{ rewrite CurX in Cur0;injection Cur0 as<-.
rewrite<-(proj1 Hentry rec RecLow);exact(proj1 Link). }
assert(Sites1:Yg8Q en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)).
{ destruct(classic(packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)))as[Clear|Bad].
- pose proof(Yg5R x ep en parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)M Tx Addr LowLog Reg Before After Epi Same(YerH x ep en log Same Pass) (proj2(Back rec parent Cur(proj1 Link)))Clear)as Safe.
intros site f args u body ls rt r end0[<-|[]]Reach Here Pu Entry Run0 Flow0.
change(YAY(strlit "incorporate_child_on_success"))with finish_other.
intros _ _ _ _ Conflict;destruct(Conflict eq_refl)as(rc&p&C0&P0&Fail&_).
rewrite Cur in C0;injection C0 as<-;rewrite(proj1 Link)in P0;injection P0 as<-;contradiction.
- apply(Sites0 rec parent CurX WordX(proj1(Back rec parent Cur(proj1 Link)))Bad).
destruct(Yg5Q x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)Lx);tauto. }
destruct(Yg5s head en child rec parent prev kind message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Men Gen J St Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor)as(Copy&Push&Ret).
refine(Yg8R en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)child rec parent prev kind message Men Len St Before After Above Saved C Pk Rlog Link Kind ltac:(now rewrite Fc)Fr J Copy _ Ret Sites1).
intros site u args Reach Here.
destruct(Push site u args Reach Here)as(Act&_&Write).
exists parent;exact(conj Act(conj Fr Write)). }
exact(Yg84 head en z child rec parent prev kind message _ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Men Gen J St Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Eval). }
assert(Keep:forall result,((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Qcw.finish_body,en)=(Some result,z) ->Yg8W x en z y ->(G y/\Live y) \/G z/\Live z).
{ intros result Flow Eval[End|P];[now left|right].
destruct(Post result Flow Eval P)as(Gz&L);split;[exact Gz|].
destruct L as[L|Lex];[exact L|].
pose proof(Yg8B _ en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)Men Een Tx Addr LowLog Reg Before After(Yg8L _ en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)Men Een Before After Lex))as Pb.
refine(Pb _ _ _(SiteTracker.lr0 _ _)Len Eval _);destruct Flow as[(v& ->)|(v& ->)];[exact Logic.I|reflexivity]. }
destruct Exit as[(rv&Return&Frame)|(exn&Throw&h&u&H&Catch&U)].
+destruct(Keep _(or_introl(ex_intro _ rv eq_refl))Return(Normal z rv Return Frame))as[End|(Gz&Lz)];[exact End|].
exact(conj(Move z y Frame Gz)(Shift z y Frame Lz)).
+destruct(Raised z exn Throw)as[Room|P];[exfalso;exact(Yg7a en z exn Men Room Throw)|].
destruct(Keep _(or_intror(ex_intro _ exn eq_refl))Throw P)as[End|(Gz&Lz)];[exact End|].
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact(YI _ _ _ _ Throw Men)).
enough(Both:G u/\Live u)by exact(conj(Move u y U(proj1 Both))(Shift u y U(proj2 Both))).
refine(Yg8S head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address Before After Mh(Move z h H Gz)(Shift z h H Lz)_ Catch).
destruct Stack as(ev&rec&Fr&Lo&Gap&St).
exists ev,rec;refine(conj Fr(conj Lo(conj Gap _))).
apply(YiC y u ev rec);[|exact St].
change(Yx(Yl u)=Yx(Yl y));now rewrite U.
Qed.
End Finish.
End QbRs.
Module QbRt.
Import Qay QbF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QQ QaI QJ Qa5 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import QbED QaQ QnA Qb9 QaF QbZ Qfb Qao Qae.
Definition Yg8Z {F}(s:state 64 F)bs tx msg fence first:=exists P,YZ s bs tx msg fence first P/\P(n2w 88)(w2n bs+80-88) /\P(YD bs)64.
Lemma owned_packet_frame {F}(s t:state 64 F)bs tx msg fence first:Yl t=Yl s ->Yg8Z s bs tx msg fence first ->Yg8Z t bs tx msg fence first.
Proof.
intros Frame(P&R&W);exists P;split;[|exact W].
apply(Yjg s t bs tx msg fence first P R(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)).
- intros k _;change(FLOOKUP(globals(Yl t))k=FLOOKUP(globals s)k);now rewrite Frame.
- intros a _;change(memory(Yl t)a=memory s a);now rewrite Frame.
Qed.
Lemma Yg8a {F}(s t:state 64 F)bs tx msg fence first ev rec(op:word 8):YeqW op ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(Yz,s)=(None,t) ->Yg8Z s bs tx msg fence first ->Yg8Z t bs tx msg fence first.
Proof.
intros Price Fetch M Fr Gap Ex Call(P&R&W).
pose proof R as(h&_&_&_&H&A&Max&_).
destruct(YGE s t ev rec h op(or_introl Price)Fetch M Fr(YcS s ev rec Ex)Gap(proj1 Ex)H Max Call)as(_&Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
exists P;split;[|exact W].
apply(YfRy s t bs tx msg fence first P P(w2n bs)R R(proj1 W) (N.le_refl _)); [apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros hp Hp a _ Bound;unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-;exact(Keep a Bound).
Qed.
End QbRt.
Module QbRu.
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
Import Qy9 Q9t QaE Qb4h Qb5p Qdi Q67 Qat QvH Qm4 QbQy Qnn Qbs QaL QDz Qau Qbi Qoq Qcv.
Section Packet.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(fun x:state 64 F=>fun parent=>packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo).
  Lemma Yg8b(head:state 64 F)owns:YaV head bs tx msg fence first owns -> (forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->sourceBase<=w2n bs ->YGw head tx log address ->forall parent,Live head parent.
Proof.
intros T Cover Low Seed.
pose proof(YBW head bs tx msg fence first owns _ Cover T)as Tables.
destruct(Yetd head bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first Tables Low(N.le_refl _)Seed)as(hp&os&fs&ws&J&Cap&Dir&Targets&Layout&Owners&Ext&Reg).
intro parent;exists nil;split.
2:{ split;[apply Yeqx|intros hp0 r H R(q& [] &_)]. }
exists(n2w 0),nil;split;[exact J|split;[exact Cap|split;[exact Dir|split;[exact Targets|split;[exists hp,os,fs,ws;exact Layout|exact(conj Owners(conj Ext Reg))]]]]].
Qed.
  Lemma Yg8c(s t:state 64 F)parent hp stop:Live s parent ->table_heap_frame s t hp stop ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall b len,YcK t parent b len ->YcK s parent b len \/w2n hp<=w2n b) ->Live t parent.
Proof.
intros(prior&R&Fl&Apart)Frame J L C Before After Step.
exists prior;split;[exact(Yer1 s t hp stop bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior R Frame J L C Before After)|].
split;[exact Fl|].
intros h r H Rt Registered b len c k Alloc Seg.
destruct Frame as[Ptr Top Al(Mono&Max)Bs Ts Dom Byte Words].
destruct R as(rn&rows0&_&_&_&_& (p&old&fresh&warm&Lay) &_&Ext&Cover).
pose proof(Yde s hp p Ptr(proj1 Lay))as E;subst p.
destruct(Cover _ Registered)as(q&I&Eq).
destruct(YDQ s bs pl rows n bo arr tx log builder msg fence first rows0 q Ext I hp old fresh warm Lay)as(Rq&_).
pose proof Rq as(Base&Width&Wide&Contents).
pose proof(YcF s hp _ _ _ _ Contents Base Wide)as Bounds.
assert(Ready:Ybj t stop q).
{ split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yl6 s t hp stop _ _ _(table_lanes q)_ Contents Mono Width eq_refl Dom Byte).
intros d m a A(_&End);apply Words;destruct(Bounds d m A)as(_&_&Bound);lia. }
assert(q=r)by exact(Ya8 t stop h q r Ready Rt Eq);subst q.
destruct(Step b len Alloc)as[Old|New];[exact(Apart hp r Ptr Rq Registered b len c k Old Seg)|].
right;destruct(Bounds c k Seg)as(_&_&Bound);lia.
Qed.
End Packet.
End QbRu.
Module QbRv.
Import QaL Qau Qoq Qy9 QaU Qbd Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaF Qao QQ Qae QZ Qab QaL.
Open Scope N_scope.
Import Qfd QeR Qaa Qap QaA QfX QaF.
Import Ast.
Import QN Qhj.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qat Qa2 QZ QfI QeK QlS QbQy Qnn QnD Qb5T Qb4n.
Lemma Y3U {F}(s t:state 64 F)ev parent previous:YpO s t ev ->YH parent ->w2n ev+280<=w2n previous ->YcC s parent previous ->forall b len,YcK t parent b len ->YcK s parent b len.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_& (A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yj t p i=Yj s p i).
{ intros p i H Bound;unfold Yj;apply Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Alloc as[T|(l' &c&P&Data&Cap&Small&Heap& ->)].
- left;apply(YC2 s t parent tab b len Tab);[apply(High parent 136);lia| |exact T].
intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
- rewrite(High parent 88 ltac:(lia)ltac:(lia)),L in P;injection P as<-.
rewrite(High l 0 ltac:(lia)ltac:(lia))in Data;rewrite(High l 16 ltac:(lia)ltac:(lia))in Cap.
right;exists l,c;auto 8.
Qed.
Lemma Yg8d {F}(s t:state 64 F)op fuel:mapped s ->eval s Yar=Some(ValWord op) ->Yxl YcP fuel op=true ->evaluate(Yz,s)=(None,t) ->forall key,List.In key Qb4n.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Fetch Check Call key In.
assert(Keep:forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros z r Run Ok;exact(Yesj(YaY s op)z op fuel r M eq_refl Check Run Ok key In). }
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Keep z _ Run Logic.I).
- pose proof(YI _(YaY s op)_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
change(FLOOKUP(globals(Yl t))key=FLOOKUP(globals s)key);rewrite End.
refine(eq_trans _(Keep z _ Run eq_refl)).
exact(YbP key _(YbL key 6)Ynl ltac:(destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)entry u _(proj1 Mz)Body).
Qed.
Import QbF.
Definition Y2C {F}(s:state 64 F)tail bs pl rows n bo arr tx log buf address msg fence first lo:=forall parent previous:word 64,List.In(parent,previous)tail ->packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo.
Lemma Yg8e {F}(s t:state 64 F)tail bs pl rows n bo arr tx log buf address msg fence first lo:Yl t=Yl s ->Y2C s tail bs pl rows n bo arr tx log buf address msg fence first lo ->Y2C t tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Frame Sep p r I.
destruct(Sep p r I)as(prior&R&Fl&Clear).
exists prior;split;[exact(YJ6 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame R)|split;[exact Fl|]].
intros h q H Ready Reg b len c k Alloc Seg.
assert(Mem:memory t=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Hs:Yn s h)by(unfold Yn;rewrite<-(f_equal(@globals _ _)Frame:globals t=globals s);exact H).
assert(Rs:Ybj s h q).
{ destruct Ready as(Base&Width&Wide&Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yl6 t s h h _ _ _(table_lanes q)_ Contents(N.le_refl _)Width eq_refl); [symmetry;exact(f_equal(@memaddrs _ _)Frame)|symmetry;exact(f_equal(@be _ _)Frame)|intros;now rewrite Mem]. }
apply(Clear h q Hs Rs Reg b len c k);[|exact Seg].
unfold YcK,YeP,Yj in Alloc|-*;now rewrite Mem in Alloc.
Qed.
End QbRv.
Module QbRw.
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
Import QaE Qa2 QfI QbRu QnD Qb4n QwR Qfb QbRv QCI QlQ QbZ Qru QbF Qb9 Qb5U Q0A QEy.
Lemma Yg8f b:95<=b<=127 ->YTH(n2w b)=true.
Proof.
intros Range;pose proof(YbtM b Range)as Leaf.
unfold routed_leaf in Leaf;unfold YTH.
destruct(Yf6 _ _)as[[d[p|]]|]eqn:R;try discriminate Leaf;injection Leaf as ->.
apply forallb_forall;intros key In.
pose proof((proj1(forallb_forall _ _))push_rollback_keys_checked key In)as Q.
cbn[Q0A.push_leaf call_global_check];rewrite Q;reflexivity.
Qed.
Lemma Yg8g {F}(s t:state 64 F)(op:word 8):YqV(w2n op)=true ->mapped s ->eval s Yar=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->forall key,List.In key Qb4n.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C M Fetch Run.
destruct(YfKQ op C)as[Static|[Push|[Swap|[Data|[([|] &E)|([|] &E)]]]]].
{ exact(Yg8d s t _ 3 M Fetch Static Run). }
{ exact(YTN s t _ M Fetch(Yg8f _ Push)Run). }
all:apply(YTN s t _ M Fetch);[apply YerI;unfold YGu,YMk in*;lia|exact Run].
Qed.
Theorem Yg8h {F}(s t:state 64 F)ev rec tail root stack(op:word 8)bs pl rows n bo arr tx log buf address msg fence first lo:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YqV(w2n op)=true ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->YaB s ev rec ->Yzu s tail ->evaluate(Yz,s)=(None,t) ->Y2C s tail bs pl rows n bo arr tx log buf address msg fence first lo ->Y2C t tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After Check Fetch M N Exec Tl Run Sep p r I.
pose proof(Sep p r I)as Live.
pose proof Live as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Exec)as Low.
destruct(YGE s t ev rec hp op(or_introl(YfKQ op Check))Fetch M Fr Low Gap(proj1 Exec)H Max Run)as(_&K&W).
destruct(Ye1V s t ev rec hp(w2n op)Check Fetch M Fr Low Gap H Max Exec Run)as(_&Obs).
destruct(Ymt _ _ _ _ _ N p r I)as(Above&Fp).
assert(Hi:YpO s t ev).
{ pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros x X;apply Obs;split;[right;exact X|].
intro Ex;subst x;rewrite Yo in X by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(Yg8g s t op Check M Fetch Run)as J.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Yg8c bs pl rows n bo arr tx log buf address msg fence first lo s t p hp hp Live); [|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After|].
- constructor;[exact H|unfold Yn;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact D|exact B|exact W].
- intros b len U;left;exact(Y3U s t ev p r Hi Fp Above(Tl p r I)b len U).
Qed.
End QbRw.
Module Qnf.
Import QcM QbQx QCO QbRt Qvm QaC QCI QaE QbF QaG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaG QaI QJ QY Qa5 FrameIterationWork Qb8 Qap QaA QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qac QbU FrameIterationWork Qaj.
Import Parameters.
Import SourceSemantics.
Import QbRw QbRv QbQy Qat QbR Q3U QCZ Qh3 Qhv QlQ QIV Qa3 Qas Qai Qcj Qaw Qah Qcs Qbr.
Section Prefix.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Sep:=(fun x:state 64 F=>fun tail=>Y2C x tail bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YfY(s:state 64 F):=Yv6 start s bs tx msg fence first/\Yg8Z s bs tx msg fence first/\ forall ev rec tail,YaI s ev rec tail ->Sep s tail.
Lemma YXf(s:state 64 F):YfY s ->YfY(dec_clock s).
Proof.
intros(H&W&A);split;[exact(YfW6 start s bs tx msg fence first H)|].
split;[exact(owned_packet_frame s(dec_clock s)_ _ _ _ _ eq_refl W)|].
intros ev rec tail(E&R&C).
apply(Yg8e s(dec_clock s)tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl).
exact(A ev rec tail(conj E(conj R(YhJ(dec_clock s)s ev rec _ eq_refl C)))).
Qed.
Lemma Yg8i(s t:state 64 F)k:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YfY s ->Y7 s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k -> (YfDZ s t k ->YfY t) ->YfY t.
Proof.
intros Before After M(P&Witness&Sep0)Arena Run Work Rest.
split;[exact(YfW7 start s t k bs tx msg fence first M P Arena Run Work(fun O=>proj1(Rest O)))|].
destruct P as((B&X) &_).
pose proof B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
pose proof(Sep0 ev rec tail(conj Ev(conj Cur Spill)))as SepS.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YfDa s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next&Keep)];[exact(proj2(Rest Other))|].
destruct(YWY start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp&_).
destruct(YlL s t k(proj1 M)Run Work)as[Finish|(pc&u&b&j&Pc&Fetch&Call&Grade&End&Cost)]; [exact(proj2(Rest(or_introl Finish)))|].
destruct(YqV(w2n b))eqn:Cb;[|exact(proj2(Rest(or_intror(ex_intro _ pc(ex_intro _ b(conj Pc(conj Fetch Cb)))))))].
set(en:=Ybg(YaX s)pc)in*.
split.
{ exact(owned_packet_frame u t _ _ _ _ _ End(Yg8a en u bs tx msg fence first ev rec b(YfKQ b Cb)Fetch M Fr Gap Live Call(owned_packet_frame s en _ _ _ _ _ eq_refl Witness))). }
intros ev' rec' tail'(E&R&C).
pose proof(proj1 Next)as(Et&Crt&_).
unfold YE in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(Ymq t ev rec _ Sp _ C)as Eq;injection Eq as<-.
apply(Yg8e u t tail bs pl rows n bo arr tx log buf address msg fence first lo End).
apply(Yg8h en u ev rec tail root stack b bs pl rows n bo arr tx log buf address msg fence first lo Before After Cb Fetch M Nest Live Full Call).
exact(Yg8e s en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl SepS).
Qed.
End Prefix.
Definition Yg8j {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=YfY start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->Head(dec_clock x) ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->YrS(dec_clock x)y j ->YbX start y).
Theorem Yg8k input ctxt s0 k lower bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower) ->YB QG.entry_call start(lower) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->let Head:=YfY start bs pl rows n bo arr tx log buf address msg fence first lo in forall head,reached QG.entry_call start driver head ->Yv6 start(Yc8 head)bs tx msg fence first -> (forall parent,packet_live head head parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo) ->YbX start(Yc8 head) ->Yg8j start head lower bs pl rows n bo arr tx log buf address msg fence first lo -> (forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->Head(dec_clock x) ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->YfDZ(dec_clock x)y j ->Head y) ->forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<=clock x ->Head x/\YbX start x.
Proof.
intros D start U P Before After Head head At Seed Packets SeedB Short Next x Prefix;induction Prefix as[|x y Past IH On Step];intros Active Time.
- split;[|exact SeedB];split;[exact Seed|];split.
{ destruct(Packets tx)as(prior& (rn&L&_&_&_&_&Rt&_) &_).
apply(owned_packet_frame head(Yc8 head)_ _ _ _ _ eq_refl).
exists(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
split;[exact Rt|split;[apply YkT|left;left;right;right;right;left;left;left;split;reflexivity]]. }
intros ev rec tail C;apply(Yg8e head(Yc8 head)tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl).
intros p r _;exact(Packets p).
- pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
destruct(IH On ltac:(lia))as(Hx&Bx).
pose proof(YXf start bs pl rows n bo arr tx log buf address msg fence first lo x Hx)as Live.
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Yma start x Yb7(lower)M(Qaw.Yab guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
destruct(YaD YF YR(dec_clock x))as(j&W).
split;[|exact(Yg5M input ctxt s0 k lower head x y j D U P At Past On Step Active Time Bx W(Short x y j Past On Step Active Time Live Bx W))].
exact(Yg8i start bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)y j Before After(path_mapped _ _ _ _ M Visit)Live Arena Step W(Next x y j Past On Step Active Time Live Bx W)).
Qed.
Import QcM QpS Qd5.
  Lemma YAR {F}(start start' s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Yl t=Yl s ->YbX start' t ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->YfY start' bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Frame Bank(((_&X) &R) &Witness&Sep).
pose proof(Yfyi start' t Bank)as B.
assert(M:memory t=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(D:memaddrs t=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(C:forall e r tail,YaI t e r tail ->YaI s e r tail).
{ intros e r tail(E&K&Ch);rewrite G in E,K;exact(conj E(conj K(YhJ t s _ _ _(eq_sym M)Ch))). }
split;[split;[split;[exact B|]|]|split;[exact(owned_packet_frame s t _ _ _ _ _ Frame Witness)|]].
- intros e r tail Ct.
destruct(X e r tail(C e r tail Ct))as((l&Xl) &Pk).
destruct B as(ev&rec&tail' &root&stack&Live&Nest&Spill&_).
pose proof(proj1 Live)as(Et&Crt&_).
destruct Ct as(E&K&Ch).
unfold YE in Et;rewrite Et in E;injection E as<-;rewrite Crt in K;injection K as<-.
pose proof(Ymq t ev rec _ Spill _ Ch)as Eq;injection Eq as<-.
split;[exists l;exact(Ygw s t root stack ev rec tail' l Nest(f_equal(@Yx F)Frame)D Xl)|].
exact(YfQg s t root stack ev rec tail' Nest(proj1(proj2(proj1(proj2 Xl))))M Pk).
- intros e r tail Ct;exact(Yi3 s t _ _ _ _ _ _ M G D(f_equal(@be 64 F)Frame)(R e r tail(C e r tail Ct))).
- intros e r tail Ct;exact(Yg8e s t tail bs pl rows n bo arr tx log buf address msg fence first lo Frame(Sep e r tail(C e r tail Ct))).
Qed.
End Qnf.
Module QbRx.
Import QbQw Qb8v QaG Qno QcM QIV QaI QbRs Qnf Qb1 Qn2 QzM Qc1 QaP QJN QbR.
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
Import QN Qzw Qat Qcw.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QcM QZ Qt4 QoD Qab QJ QAm QgB FrameIterationWork QdQ Qb9 Qge.
Section Finish.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=YhG(F:=F)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Definition parent_fields(x:state 64 F):=YLl x bs tx msg/\ (forall ev,YE x ev ->Ybi x ev msg) /\ forall child rec parent previous kind message rest,YaI x child rec((parent,previous)::rest) ->Yjd x rec parent previous kind message ->kind<>n2w 2 ->Ybi x parent msg/\holds(suspended_output parent rec)(memory x) /\ Ykp x bs tx msg fence first parent.
Let LP:=Yg8U(F:=F)bs pl rows n bo arr tx log buf msg fence first packet address.
Let Post:=Yg8W head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Definition Yg8l(x en z y:state 64 F):Prop:= (G y/\Live y) \/ (G z/\LP en z) \/ (parent_fields x/\ forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Yj en rec 16=panSem.Word(n2w 2) ->G z/\LP en z).
Lemma Yg8m start x:YbX start x ->Ycp x ->YbD x msg ->Live x ->YLl x bs tx msg -> (forall ev,YE x ev ->Ybi x ev msg) ->Yfh bs pl rows n bo arr tx log builder msg fence first x.
Proof.
intros(ev&r&tail&root&stack& ((E&_) &_) &_&_&_&_&Buf&_) (child&rec&Fr&Low&Gap&St)Order(prior& (rn&L&_&_&_&_&Tables&_) &_)Reads Links.
pose proof(proj1 St)as Act;unfold YE in E,Act;rewrite E in Act;injection Act as<-.
exact(Yg5L x ev rec bs pl rows n bo arr tx log builder msg fence first Tables Order Reads Fr Low Gap St Buf(Links ev E)).
Qed.
Lemma Yg8n start s x en z y:Yl x=Yl s ->YbX start x ->Ycp x ->YbD x msg ->Live x ->YfY start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s ->Yg8l x en z y ->Post x en z y.
Proof.
intros Frame Bank Stack Order Lx Sep[Direct|[End|((Reads&Links&Fields) &Create)]].
- now left.
- right;right;exact End.
- destruct(YAR start start s x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Frame Bank Sep)as(Head&_&All).
pose proof(Yg8m start x Bank Stack Order Lx Reads Links)as J.
right;left;refine(conj(ex_intro _ start(conj Bank Head))(conj(conj J _)(conj Create _))).
+intros child rec parent prev kind message rest Chain Link Kind.
destruct(Fields child rec parent prev kind message rest Chain Link Kind)as(L&O&R).
refine(conj L(conj O(conj R _)));intros Bad;exfalso.
exact(Bad(All child rec _ Chain parent prev(or_introl eq_refl))).
+intros _;right;intros rec parent _ _(child&prev&rest&Chain)Bad;exfalso.
exact(Bad(All child rec _ Chain parent prev(or_introl eq_refl))).
Qed.
Definition Yg8o(x y:state 64 F):Prop:=forall ep,evaluate(QdQ.epilogue_call,x)=(None,ep) -> (G ep ->Live ep ->YkO x ep ->eval ep YlE=Some(ValWord(n2w 0)) ->reached Ybq x Yf8 ep ->evaluate(Yf8,ep)=(None,y) ->Ycp y/\ forall en,Yl en=Yl ep ->reached Yf8 ep Qcw.finish_body en ->G en ->Live en ->YkO x en -> (forall z rv,evaluate(Qcw.finish_body,en)=(Some(panSem.Return rv),z) ->Yl y=Yl z ->Yg8l x en z y) /\ (forall z exn,evaluate(Qcw.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) ->Yg7Z en \/Yg8l x en z y)).
Theorem Yg8p start s x y:Yl x=Yl s ->YbX start x ->Ycp x ->YbD x msg ->Live x ->YfY start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s ->Yg8o x y ->Yg8X head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y.
Proof.
intros Frame Bank Pl Order Lx Sep Sites ep E A B C D H Run.
destruct(Sites ep E A B C D H Run)as(Stack&Body);split;[exact Stack|].
intros en Same At Gen Len Protect.
destruct(Body en Same At Gen Len Protect)as(Ret&Err);split.
- intros z rv R Z;exact(Yg8n start s x en z y Frame Bank Pl Order Lx Sep(Ret z rv R Z)).
- intros z exn R;destruct(Err z exn R)as[Room|Rest];[now left|right;exact(Yg8n start s x en z y Frame Bank Pl Order Lx Sep Rest)].
Qed.
End Finish.
Import Qa5 Qbr FrameIterationWork QaR Qap QaA.
Definition Yg8q {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=YfY start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->Head(dec_clock x) ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->YfDZ(dec_clock x)y j ->Head y).
Import Qhv.
  Lemma YtZ {F}(start s t:state 64 F):Yl t=Yl s ->clock t<=clock s ->YbX start s ->YbX start t.
Proof.
intros Frame Cut(ev&rec&tail&root&stack&Live&Nest&Spill&L&Banks&Buf&Ch).
assert(M:memory t=memory s)by exact(f_equal(@memory 64 F)Frame).
destruct(YWY start s t root stack ev rec tail Nest Spill L Cut ltac:(intros;now rewrite M))as(Sp&La).
exists ev,rec,tail,root,stack;split.
- change(QbZ.YaB(Yl t)ev rec);now rewrite Frame.
- split;[exact Nest|split;[exact Sp|split;[exact La|split;[now rewrite M|]]]].
change(QbI.Yad(Yl t)ev/\ exists fp,FLOOKUP(globals(Yl t))(strlit "frame_mem_ptr")=Some(ValWord fp) /\ parked_buffers(memory(Yl t))fp((ev,rec)::tail)=true).
rewrite Frame;exact(conj Buf Ch).
Qed.
End QbRx.
Module QbRy.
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
Import Qhr QadL Qe8 QaF Qb4Z QadZ QvS QCk Qb9 QEy QwR.
Lemma read_price_cases(op:word 8):YeqW op -> (YdBb(w2n op)=true \/YeqS(w2n op)=true) /\ (YdC1(w2n op)=true \/w2n op=231 \/w2n op=232).
Proof.
unfold YdC1,YeqS,YdC0,YdBb,YdAr.
repeat rewrite orb_true_iff;repeat rewrite andb_true_iff;repeat rewrite N.leb_le;repeat rewrite N.eqb_eq.
intros[S|[P|[Sw|[C|[([] &J)|([] &X)]]]]];unfold YGu,YMk in*;tauto.
Qed.
Import QYf Qql QdN Qb4O Qb4P.
Theorem Yg8r {F}(s t:state 64 F)(op:word 8)bs pl rows n bo arr tx log builder msg fence first:Ysw s op ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->YeT s bs pl rows n bo arr tx log builder msg fence first ->YmJ bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->YeT t bs pl rows n bo arr tx log builder msg fence first/\ YmJ bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros Check Fetch M Ix(ev&rec&a&b&Fr&Low&Gap&L)Call.
assert(Same:forall z r,evaluate(dispatcher,YaY s(w2w op))=(r,z) ->Yah r ->Yl z=Yl s).
{ intros z r Run Good.
destruct Check as[(Pop&Zero)|(Byte&owner&m&flag&Static)].
- exact(Yeq5(YaY s(w2w op))z(w2w op)r Pop eq_refl(proj1 M)Zero Run).
- exact(proj2(Yepx(w2n op)(YaY s(w2w op))z owner m flag r Byte eq_refl(proj1 M)Static Run Good)). }
split.
- exact(proj2(YdeK s t ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap(conj(proj1 L)Ix) (fun z r Run Good=>YkF s z ev rec bs pl rows n bo arr tx log builder msg fence first(Same z r Run Good) (conj(proj1 L)Ix))Call)).
- exists ev,rec,a,b;refine(conj Fr(conj Low(conj Gap _))).
exact(YdBS s t ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first a b Fetch M Fr Low Gap L(fun z r Run Good=>Yhw s z ev rec bs pl rows n bo arr tx log builder msg fence first a b(Same z r Run Good)L)Call).
Qed.
End QbRy.
Module QbRz.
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
Import QQ Qe0 QlD QZ Qaa Qak Qaq QaU QaF Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdI QRJ QlN QgP Qb4Y QYL QgD QadL Qhr.
Definition Yg8s {F}(origin x:state 64 F)ev rec:=YRY origin x ev rec/\ forall off,off=168 \/off=176 ->Yj x ev off=Yj origin ev off.
Lemma Yg8t {F}(origin:state 64 F)(site:prog 64)(s:state 64 F)ev rec f args cost:YsD f=Some cost ->mapped s ->YH ev ->YN site f args ->forall p ls rt r z,Yg8s origin s ev rec ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->Yg8s origin z ev rec.
Proof.
intros Price M Fr Here p ls rt r z(Live&Slots)Entry Body Good.
split;[exact(YeqQ origin site s ev rec f args cost Price M Fr Here p ls rt r z Live Entry Body Good)|].
intros off Choice;rewrite<-(Slots off Choice).
pose proof(proj1(proj1 Live))as Ev.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
pose proof Entry as(vs&Args&Look&_).
set(en:=set_locals ls(dec_clock s))in*.
unfold YsD in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+destruct(YDF en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
unfold Yj;apply(proj2(proj2(YFC en z ev sp v Ev Read Body))).
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia.
+unfold Yj;now rewrite(f_equal fst(YQF en z tag ex(proj1 M)Body):memory z=memory en).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(YnQ 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yxb en z ev v(proj1 M)Ev ltac:(lia)Body)as(Gl&Mem).
unfold Yj;apply Mem;left;rewrite Yo by lia;lia.
Qed.
Theorem Yg8u {F}(s t:state 64 F)(op:word 8)bs pl rows n bo arr tx log builder msg fence first:Ysj s op ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->YmJ bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->YmJ bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros(other&Active&Short)Fetch M(ev&rec&a&b&Fr&Low&Gap&L)Call.
pose proof L as(St&G);unfold YE in Active;rewrite(proj1 St)in Active;injection Active as<-.
exists ev,rec,a,b;refine(conj Fr(conj Low(conj Gap _))).
apply(YdBS s t ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first a b Fetch M Fr Low Gap L);[|exact Call].
intros z r Run Good;set(en:=YaY s(w2w op))in*.
assert(Data:forall x y,Yx y=Yx x ->Yg8s s x ev rec ->Yg8s s y ev rec).
{ intros x y Eq(A&B);split;[exact(Ye17 s x y ev rec Eq A)|].
intros off H;unfold Yj;rewrite(f_equal fst Eq:memory y=memory x);exact(B off H). }
destruct(YeqP ev rec(fun x=>Yg8s s x ev rec) (fun x H=>proj1(proj1 H))Data(fun site x=>Yg8t s site x ev rec)en z(w2w op)r Short eq_refl M Fr(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl))Run Good)as((Stack&Keys&Heap) &Slots).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact Stack|apply(YzE s z bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption].
- intros k In;apply Keys;apply in_or_app;right;apply in_or_app;now left.
Qed.
End QbRz.
Module QbS0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import QvS Qql Qa3 QoG Qb4Z Qnh Qb4a.
Theorem Yg8v {F}(s t:state 64 F)ev rec(op:word 8)bs pl rows n bo arr tx log builder msg fence first:Ybk s ev 16=0 ->w2n op<>71 ->w2n op<>74 ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yz,s)=(None,t) ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Height NoBalance NoBlob Fetch M Fr Low Gap Live Run.
destruct(YeqS(w2n op))eqn:Extra;[exact(YeqT s t ev rec(w2n op)bs pl rows n bo arr tx log builder msg fence first Extra Fetch M Fr Low Gap Live Run)|].
destruct(YdBb(w2n op))eqn:Static;[exact(YdeP s t ev rec op bs pl rows n bo arr tx log builder msg fence first(or_introl Static)Fetch M Fr Low Gap Live Run)|].
apply(YeqL s t ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first);try assumption.
rewrite Height;destruct(N.eq_dec(YuE(w2w op))0)as[Z|NZ];[destruct(YeqV op Z Extra Static);contradiction|lia].
Qed.
End QbS0.
Module Qjv.
Import Qn2 QbRx QbRy QbRz Qa3 Qb5t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QQ QaG QaI QJ Qaf Qa5 FrameIterationWork Qb8 QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qac Qr8 QbU FrameIterationWork QaB.
Import Parameters.
Import Qhr QadL QL6 QSl QoG Qe8 QqU QyR QbQw Qb8v Qb1 QpW QcM QbI QJ3 Qbr QaF Qb4Z QbC4 Qnh QgD QbS0 QadZ QvS QCk Qb9 QEy QwR.
Lemma read_price_cases(op:word 8):YeqW op -> (YdBb(w2n op)=true \/YeqS(w2n op)=true) /\ (YdC1(w2n op)=true \/w2n op=231 \/w2n op=232).
Proof.
unfold YdC1,YeqS,YdC0,YdBb,YdAr.
repeat rewrite orb_true_iff;repeat rewrite andb_true_iff;repeat rewrite N.leb_le;repeat rewrite N.eqb_eq.
intros[S|[P|[Sw|[C|[([] &J)|([] &X)]]]]];unfold YGu,YMk in*;tauto.
Qed.
Section Joint.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qat.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@YmJ F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix:= (fun x:state 64 F=>YeT x bs pl rows n bo arr tx log builder msg fence first).
Definition Yuv(x:state 64 F):=Ix x/\W x.
Lemma Y39(x y:state 64 F):Yl y=Yl x ->Yuv x ->Yuv y.
Proof.
intros E(I&B);split;[exact(YMq x y _ _ _ _ _ _ _ _ _ _ _ _ E I)|exact(Yo5 bs pl rows n bo arr tx log builder msg fence first x y E B)].
Qed.
Lemma Yg8w(x start:state 64 F):Yuv x ->YbX start x ->Yfh bs pl rows n bo arr tx log builder msg fence first x/\(forall ev,YE x ev ->Ybi x ev msg).
Proof.
intros(I&W0) (ev&r&tail&root&stack& ((E&_) &_) &_&_&_&_&Buf&_).
pose proof W0 as(c&rec&a&b&Fr&Lo&Gap&St&_&_&Links).
pose proof(proj1 St)as A;unfold YE in E,A;rewrite A in E;injection E as<-.
split.
- split;[exact I|split;[exact W0|exists c,rec;exact(conj Fr(conj Gap(conj St Buf)))]].
- intros u U;unfold YE in U;rewrite A in U;now injection U as<-.
Qed.
  Definition YZ0(head a b:state 64 F):Prop:=exists pre next,driver_prefix head pre/\Yan Yaq pre=true/\ evaluate(YR,dec_clock pre)=(None,next) /\Yan Yaq next=true/\ Yl a=Yl(dec_clock pre) /\Yl b=Yl next/\ clock b=clock next/\clock b<clock pre.
Definition Yg8x(head:state 64 F)lower:Prop:= (forall a b,reached driver head Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->lower<=clock b ->YZ0 head a b ->~Yeu3 a -> ~Ya b(strlit "go")(n2w 0) ->Yuv a ->Yuv b) /\ (forall a b(op:word 8),reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YZ0 head a b ->Yuv a -> (~YdeO a op ->~Ye5 a op -> (forall ev,YE a ev ->Ybk a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\ (Ix b ->~Yf5p a op ->~Ye5 a op ->W b)).
Theorem Yg8y head lower:mapped head ->Yuv head ->Yg8x head lower ->forall x,driver_prefix head x ->lower<=clock x ->reached driver head Yb7 x/\(Yan Yaq x=true ->Yuv(dec_clock x)).
Proof.
intros Mh Seed(Finish&Other)x Past.
induction Past as[|u v Past IH On Iter];intro Bound.
- split;[apply YaxI|intros _;exact(Y39 head(dec_clock(Yc8 head))eq_refl Seed)].
- destruct(Ye8 u On)as(w&Guard&NZ&Cl).
pose proof(evaluate_clock _ _ _ _ Iter)as Clock;change(clock v<=clock u-1)in Clock.
assert(Strict:clock v<clock u)by lia.
destruct(IH ltac:(lia))as(At&Live).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
split;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None v Guard NZ Cl Iter(or_introl eq_refl))]|].
intro Again.
assert(Origin:forall a b,Yl a=Yl(dec_clock u) ->Yl b=Yl v ->clock b=clock v ->YZ0 head a b).
{ intros a b A B E;assert(Lt:clock b<clock u)by lia;exists u,v;exact(conj Past(conj On(conj Iter(conj Again(conj A(conj B(conj E Lt))))))). }
specialize(Live On).
destruct(YbMV driver head _ v(YJ _ _(proj1 Mh)_ _ Inside)Inside Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
+assert(Go:~Ya fin(strlit "go")(n2w 0)).
{ intro Stop;destruct(Ye8 _ Again)as(ww&Test&Pos&_).
pose proof(Ycw(dec_clock u)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yaq eval]in Test;rewrite Go in Test;injection Test as<-;contradiction Pos;reflexivity. }
eapply(Y39 fin);[reflexivity|].
apply(Finish mid fin Site Done End Bound(Origin mid fin Frame eq_refl eq_refl));[|exact Go|exact(Y39 _ _ Frame Live)].
intros(Kind&Clean);apply Go.
assert(Epi:forall ep,evaluate(QdQ.epilogue_call,mid)=(None,ep) ->Yl ep=Yl mid).
{ destruct Clean as[Ok|(z&Snap&Count)];intro ep;[exact(YdC9 mid ep(YJ _ _(proj1 Mh)_ _ Site)Ok)|exact(YdCO mid ep z(YJ _ _(proj1 Mh)_ _ Site)Snap Count)]. }
destruct(Yetp mid fin Done Epi Kind End)as(ep&Same&Exit).
exact(YbMN ep fin Exit).
+eapply(Y39 out);[reflexivity|].
set(a:=Ybg(YaX(dec_clock u))pc)in*.
pose proof(Y39(dec_clock u)a eq_refl Live)as La.
destruct(YTW a out Body)as(op&Fetch).
destruct(Other a out op Site Fetch Body Bound(Origin a out eq_refl eq_refl eq_refl)La)as(Index&More).
pose proof(path_mapped _ _ _ _ Mh Site)as Ma.
destruct La as(I&Wa).
destruct(classic(Ysw a op))as[Early|Late].
{ exact(Yg8r a out op bs pl rows n bo arr tx log builder msg fence first Early Fetch Ma I Wa Body). }
assert(Post:Ix out).
{ destruct Wa as(ev&rec&ca&cb&Fr&Lo&Gap&Stack&_).
assert(Standard:YdeO a op ->Ix out).
{ intro Test;exact(proj2(YdeP a out ev rec op bs pl rows n bo arr tx log builder msg fence first Test Fetch Ma Fr Lo Gap(conj Stack I)Body)). }
destruct(classic(YdeO a op))as[Test|No];[exact(Standard Test)|].
destruct(classic(YeqW op))as[Price|Unpriced].
- destruct(proj1(read_price_cases op Price))as[Sw|Ext];[apply Standard;now left|].
exact(proj2(YeqT a out ev rec(w2n op)bs pl rows n bo arr tx log builder msg fence first Ext Fetch Ma Fr Lo Gap(conj Stack I)Body)).
- pose proof(proj1 Stack)as Active.
destruct(classic(Ysj a op))as[(c&E&Short)|Enough].
+unfold YE in E,Active;rewrite Active in E;injection E as<-.
exact(proj2(YeqL a out ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first Short Fetch Ma Fr Lo Gap(conj Stack I)Body)).
+destruct(classic(Ix out))as[Yes|Miss];[exact Yes|apply(Index No ltac:(unfold Ye5;tauto))].
intros c E Zero;unfold YE in E,Active;rewrite Active in E;injection E as<-.
destruct(classic(w2n op=71 \/w2n op=74))as[Yes|Not];[exact Yes|exfalso;apply Miss].
exact(proj2(Yg8v a out ev rec op bs pl rows n bo arr tx log builder msg fence first Zero ltac:(tauto)ltac:(tauto)Fetch Ma Fr Lo Gap(conj Stack I)Body)). }
split;[exact Post|].
*destruct(classic(Yf5p a op))as[Test|No].
2:{ destruct(classic(Ysj a op))as[Short|Enough].
{ exact(Yg8u a out op bs pl rows n bo arr tx log builder msg fence first Short Fetch Ma Wa Body). }
destruct(classic(YeqW op))as[Price|Unpriced];[|exact(More Post No ltac:(unfold Ye5;tauto))].
destruct(proj2(read_price_cases op Price))as[Old|Ext].
- exfalso;apply No;left;now left.
- exact(YfH1 a out(w2n op)bs pl rows n bo arr tx log builder msg fence first Ext Fetch Ma Wa Body). }
destruct Wa as(ev&rec&ca&cb&Fr&Lo&Gap&L).
exists ev,rec,ca,cb;refine(conj Fr(conj Lo(conj Gap _))).
destruct Test as[Test|Test].
-- exact(YdC4 a out ev rec op bs pl rows n bo arr tx log builder msg fence first ca cb Test Fetch Ma Fr Lo Gap L Body).
-- exact(YdBT a out ev rec(w2w op)3 bs pl rows n bo arr tx log builder msg fence first ca cb Test Fetch Ma Fr Lo Gap L Body).
Qed.
End Joint.
Import Qno Qat Qb9 QbQy.
Theorem Yg8z {F} (head:state 64 F)lower bs pl rows n bo arr tx log buf msg fence first(packet:word 64)address:let builder:=BuilderKeyBuffer buf in mapped head ->Ycp head ->YbD head msg -> (forall ev,YE head ev ->Yad head ev) -> (forall parent,packet_live head head parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)) -> (YLl head bs tx msg/\(forall ev,YE head ev ->Ybi head ev msg)) ->Yg8x bs pl rows n bo arr tx log builder msg fence first head lower ->forall pre,driver_prefix head pre ->Yan Yaq pre=true ->lower<=clock pre ->Yuv bs pl rows n bo arr tx log builder msg fence first(dec_clock pre).
Proof.
intros builder M(ev&rec&Fr&Lo&Gap&St)Order Buf Packets(Seed&Links)Steps pre Prefix On Time.
pose proof(proj1 St)as E.
destruct(Packets ev)as(prior& (rn&L&_&_&_&_&Tables&_) &_).
destruct(Yg5L head ev rec bs pl rows n bo arr tx log builder msg fence first Tables Order Seed Fr Lo Gap St(Buf ev E) (Links ev E))as(I&W&_).
destruct(Yg8y bs pl rows n bo arr tx log builder msg fence first head lower M(conj I W)Steps pre Prefix Time)as(_&Live).
exact(Live On).
Qed.
Lemma Yg90 {F}(start pre:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yuv bs pl rows n bo arr tx log builder msg fence first(dec_clock pre) ->YbX start pre ->Yfh bs pl rows n bo arr tx log builder msg fence first(dec_clock pre).
Proof.
intros R B;exact(proj1(Yg8w bs pl rows n bo arr tx log builder msg fence first(dec_clock pre)start R(YtZ start pre(dec_clock pre)eq_refl(N.le_sub_l _ _)B))).
Qed.
End Qjv.
Module Qm8.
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
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Import QaN Qva Qbo Qan QlJ Qlq QG.
Import Qke.
Import QN QJ ProtectedGlobal.
Import Qaq Qav Qae.
Import alignment.
Import Qan QlJ QaS QoF Qfm.
Import words alignment.
Import panSem panProps.
Import SourceSemantics Parameters.
Import QN QT QJ Qaq QQ QG SiteTracker Qae.
Import extra.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qc4 QaS Qav Qbo Qlq QG Qan QlJ QoF Qfm.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi.
Import QbEz.
Lemma Yg91:forallb(YaG YfVo writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem Yg92 {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YfVo p=true ->reached QG.entry_call s p u ->YaK(w2n YG)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YfVq Ygu _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YfVq Yne _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YfVq YnI _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybwq entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
refine(YnV YE8 c(w2n YG)Cc _ YfVo Yg91 Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaS _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
Import QXH QaF Qae.
  Theorem YT4 {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s Yz u ->Y5v u.
Proof.
intros M Base Reach.
assert(Ob:YfVo Yz=true)by(vm_compute;reflexivity).
split;[exact(YHM s u Yz M Base Ob Reach)|].
intros hp Hp;destruct(Yg92 s u Yz M Base Ob Reach)as(hp' &H&L1&L2).
unfold Yn in Hp;rewrite Hp in H;injection H as<-;exact L1.
Qed.
End Qm8.
Module QbS1.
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
Import QPR Qr6 Qao SiteTracker QbR1 QJ QQ QT QN Qzs ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics.
Import QaI Qah Qbr Qcw QG Qa5 QaR QaP FrameIterationWork.
Import QRk Qke Qav Qlq QfT Qae Qaw QbK.
Definition Yg93(p:prog 64):=match p with|Dec k One(Var Global g)(Dec child One(Var Global e)_)=>bool_decide(k=strlit "rec") &&bool_decide(g=strlit "cur_cont") &&bool_decide(child=strlit "child") &&bool_decide(e=strlit "ev") |_=>false end.
Example child_return_heap_checks:forallb(YaG Yg93 Qke.writer_family)(functions guestAst)=true/\ forallb(YaG Yg93 YjP)(functions guestAst)=true/\ excludes_site Yg93 YjP Ygu=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yg94 input ctxt s0 k fin:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Qcw.finish_body fin ->exists hp ew,Yn fin hp/\w2n hp<=scratchStart/\FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew).
Proof.
intros D start Hit;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct child_return_heap_checks as(Writers&Init&First).
destruct(Ydad start fin Yg93 Qcw.finish_body M(Yab _ _ _ D)Writers Init eq_refl eq_refl First eq_refl Hit)as(hp&H&_&Bound&_).
destruct(YeQ input ctxt s0 k _ _ fin(strlit "evm_empty")D Hit(or_introl eq_refl))as(ew&E).
exists hp,ew;auto.
Qed.
End QbS1.
Module QbS2.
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
Import QaG QJ QT Qao QQ ProtectedGlobal QcK Qj6 SiteTracker QZ.
Import panSem.
Import Qj6 Qdu QG QpX Qbj.
Import QRT QQ3 QaG QU QT Qac QQ QZ ProtectedGlobal Qat Qae Qab Qao.
Import Qb5f Q9O QaP Q9u Qb5g Qb5h QaN QcK Q2i QJ.
Import SiteTracker Qr6 Qjk QCz.
Import lemmas.
Import QT QU Qao QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import QZ Qbj Qac Qef.
Import QcP RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import alignment.
Import alist.
Import QG QT QQ QZ Qfx QaG QaI QJ Qa5 QaR Qab QU.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Qae Q2i QQ3 QcK Qac Qbj.
Import extra.
Import QtQ.
Import QvR QQ3.
Import QPR QTG SiteTracker QE7 QeN Qr6 Qjk Quz Qzs Ql8 QZ Qao QaG Qef QQ Qae QT QJ QU Qac Qab.
Import Qto Qj6 Qke.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QU QaP Qao.
Import QZ QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import Qbj Qac.
Import Qef Qul PlacedSites.
Import QcP Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import Qkz Qom.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau QEc.
Import Qiq QSz QaT QjZ QCy QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 Qzs ProtectedGlobal.
Import QaP QWv QJ7 QbI Qto Quz QbRU Ql8 QBW QRs QvR QiV.
Import Qeg.
Import Q73 Qbj Qae QcP QbRb Qac Qbr QaR QaI QbF Qa3 QaG QU QO2 QPC Qof Qsu QbJ Qao QBm QQ.
Import Qr6 Qj5 QUU Qjk QEN Qada.
Import FrameIterationWork Qa5 QZ Qab Qcw Qer QJ QG QT.
Import QaX.
Import ffi.
Import Qom QaMh Qa3 QCy QAm.
Import QPR Qto SiteTracker QE7 QeN Qr6 Qjk Quz Qzs Ql8 Qao QaG Qef QQ QT QJ QU Qac.
Import Qau QuH Qab.
Import QaI Qbr Qcw QG Qa5 QaR QJ7 QaP QbI QZ FrameIterationWork.
Import Qke Qae Qs2 QiV QTG QWv QbS1.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma Yg95 {F}(fin:state 64 F)(ev parent:word 64):mapped fin ->YE fin ev ->YH ev ->YH parent ->w2n ev<=w2n parent ->YqJ fin ev ->forall ds a,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->evaluate(Yir,ds)=(None,a) ->parent_fields ds a parent.
Proof.
intros M Ev Fc Fp Le Ready ds a D Mem Run.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ D))as Md.
assert(Ch:Ya ds(strlit "child")ev)by(unfold Ya;rewrite(YU5 fin ds D);exact Ev).
assert(Rd:YqJ ds ev).
{ apply(Yfrr fin ds ev Mem);[exact(eq_trans(proj2 Md)(eq_sym(proj2 M)))|exact(reached_byte_order _ _ _ _(Yaa _ _ _ _ D))|exact Ready]. }
exact(Yfrq ds a ev parent Md Ch Fc Fp Le Rd Run).
Qed.
  Theorem Yg96 input ctxt s0 k(fin:state 64 HostMemory.HostMemory)child rec parent prev(rd cp base sp cap fp:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Qcw.finish_body fin -> ((forall a,parent_watch parent prev a ->Yek(w2n a)(globals fin))) -> (mapped fin) -> (FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child)) -> (FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec)) -> (memory fin rec=Word parent) -> (Yj fin rec 0=panSem.Word parent) -> (YH child) -> (YH parent) -> (w2n child+280<=w2n prev) -> (w2n prev+104<=w2n parent) -> (scratchStart<=w2n prev) -> (Yg1 fin parent) -> (Yj fin parent 144=panSem.Word rd) -> (Yj fin parent 216=panSem.Word cp) -> ((cp=n2w 0 \/w2n rd+w2n cp<=w2n prev)) -> (Yj fin parent 8=panSem.Word base) -> (Yj fin parent 16=panSem.Word sp) -> (Yj fin parent 232=panSem.Word cap) -> (w2n sp<w2n cap) -> (w2n cap<=1024) -> (w2n base+32*w2n cap<=w2n parent) -> ((w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base)) -> (holds(suspended_output parent rec)(memory fin)) -> (Yad fin parent) -> (FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp)) -> (w2n fp<=w2n prev) -> ((forall ds a,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->evaluate(Ydl,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart)) -> ((forall sn mid,lreach(Yh guestFn_finish_child)fin YcA sn ->Yl sn=Yl fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yg1 mid parent/\YrO mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16)) -> ((forall ds v a,lreach(Yh guestFn_finish_child)fin Yef ds ->evaluate(Ydl,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent)) -> (YqJ fin child) -> ((forall sn mid,lreach(Yh guestFn_finish_child)fin YcA sn ->Yl sn=Yl fin ->evaluate(YcA,sn)=(None,mid) ->YqJ mid child)) -> ((forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Ydl x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->Yje(set_locals ls(dec_clock x))parent(Yz3 parent prev) /\Yvy x(Yz3 parent prev))) ->YFf fin child rec parent prev.
Proof.
intros D start Reach H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H18 H19 H20 H21 H22 H23 H24 H26 H27 H28 H29 H32 H33 H35 H36 H37 H38.
destruct(Yg94 input ctxt s0 k fin D Reach)as(hp&ew&Hp&Hpl&Emp).
assert(Room:YrO fin parent prev)by(destruct H14 as[Z|L];[left;rewrite H13,Z;reflexivity|right;exists rd,cp;auto]).
assert(Le:w2n child<=w2n parent)by lia.
assert(Roll:forall ds a,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->evaluate(Yir,ds)=(None,a) ->parent_fields ds a parent)by exact(Yg95 fin child parent H1 H2 H6 H7 Le H36).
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
split;[exact(fun L=>Yg5W fin parent rec H26 H27 L)|].
split;[exact H26|].
split;[exact H27|].
split;[exact H28|].
split;[exact H29|].
split;[exact(fun ds arm s len Dd Mem A W Run Sc Ev L0 L80=>Yfro fin rec parent prev hp ew H1 H3 H5 H7 H11 Room H10 H9 Hp Hpl Emp Roll H32 ds arm s len parent rec Dd Mem A W Run Sc Ev L0 H3 L80)|].
split;[exact Roll|].
split;[exact H32|].
split;[exact H33|].
split;[exact(Yfry fin rec child parent H1 H2 H3 H5 H6 H7 Le H37)|].
split;[exact H35|].
split;[exact H36|].
split;[exact H37|].
exact H38.
Qed.
End QbS2.
Module QA7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ Qaa QbL Qef Qtn Qa6 QDw Qhv QtQ Qwf Qj5 Qa3 QbF QPa Qgi Qkh Qai Qbr QG QaR Qa5.
Import SourceSemantics.
Import QC1.
Import panSem.
Import Qbv QbF Qef Qtn Qao Qaa QZ Qa3 Qab.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QN QQ QdP.
Import asm.
Import Qp5 Qa6 QlW.
Import QZ Qaa QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5 Qef QaG.
Import FrameIterationWork.
Import Qzs.
Import Qai Qa3 QnV Qbv QG QJ Qau Qa7 QK1 QaN QIs QCE.
Import QC1 QGW.
Import Q4O QT QN QZ QQ Qa6 Qao Qaa.
Import QbL ProtectedGlobal Qab.
Import QPh QD2.
Import ffi.
Import QyQ Qer Qvv.
Import ProtectedGlobal.
Import QPh Qnr QD2 QaP Qa6 QDw Qwf Qgi QtQ.
Import QG Qai QJ Qa5 FrameIterationWork Qbr Qcw Qof Qab QQ QN QT QaX QaI QZ QaG QaR.
Import Qao Qbv Qaa QbL Qgq Qve Qef.
Import QcM QZ5 QC1 Qhv Qa3 Qj5 QbF Qtn.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Lemma spill_head {F}(s:state 64 F)a b l:spill_chain s a b l ->exists t,l=(a,b)::t.
Proof. intros S;destruct S;eauto. Qed.
  Theorem Yg97 {F}(start s y:state 64 F)lower ev rec parent prev rest root stack fp:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->lower<=clock s ->nested_frames root stack((ev,rec)::(parent,prev)::rest) ->spill_chain s ev rec((ev,rec)::(parent,prev)::rest) ->launch_chain start s root rec stack ->parked_banks(memory s)((parent,prev)::rest)=true ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->parked_buffers(memory s)fp((ev,rec)::(parent,prev)::rest)=true ->clock y<=clock s ->Yd9 s y parent prev ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory s)rec 56)) -> (forall i,i=24 \/i=32 \/i=40 ->memory y(parent+n2w i)%w=memory s(parent+n2w i)%w) ->YE y parent ->FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) ->empty_word y ->Yg1 y parent ->Yu8 y parent prev ->YbX start y.
Proof.
intros M Base U P Low N Sp L PB Fp PBuf Clk Obs Fy Keep4 Act Cur Emp Pl Ex.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Sp as[|e r p0 q0 kind msg tl Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0&Ht);injection Ht as<- <- <-.
inversion L as[|r p1 kind1 st1 R8 R16 K1 Launched LP];subst.
assert(Ep:p1=prev).
{ destruct Link as(_&V&_);unfold Yj in*;congruence. }
subst p1.
destruct(YaM _ _ _ NP)as((FrP&GapP&_) &_).
assert(Obs16:forall i,List.In i[16;48;56] ->Yj y prev i=Yj s prev i).
{ intros i I;unfold Yj;apply Obs;apply(Y6W parent prev prev i GapP(or_introl eq_refl)); [destruct I as[<-|[<-|[<-|[]]]];lia|destruct I as[<-|[<-|[<-|[]]]];discriminate]. }
pose proof(YfDo start s y lower root stack0 ev rec parent prev rest M Base U P Low N LP Act Cur Obs16)as Rec.
destruct(YWY start s y root stack0 parent prev rest NP SpP LP Clk(fun a A=>Obs a A))as(SpY&LY).
assert(High:forall a,w2n parent+280<=w2n a ->memory y a=memory s a).
{ intros a Hi;apply Obs;split;[right;exact Hi|].
intro E;subst a;rewrite Yo in Hi by(pose proof(proj1(proj2 FrP));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(PBy:parked_banks(memory y)rest=true).
{ rewrite(YfDe s y root stack0 parent prev rest NP High).
cbn[parked_banks]in PB;apply andb_true_iff in PB as(_&R);exact R. }
destruct(Yfyk s y fp ev rec parent prev rest PBuf Fy)as(BufY&fp' &Fp' &PBufY).
{ intros a[->|[->|[->|C]]].
- exact(Keep4 24(or_introl eq_refl)).
- exact(Keep4 32(or_intror(or_introl eq_refl))).
- exact(Keep4 40(or_intror(or_intror eq_refl))).
- exact(Obs a(Yfym root stack0 parent prev rest a NP C)). }
exists parent,prev,rest,root,stack0.
split;[split;[split;[exact Act|split;[exact Cur|split;[exact Emp|exact Pl]]]|split;[exact Ex|exact Rec]]|].
split;[exact NP|split;[exact SpY|split;[exact LY|split;[exact PBy|split;[exact BufY|exists fp';split;[exact Fp'|exact PBufY]]]]]].
Qed.
End QA7.
Module QoX.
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
Import Qaw QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qas Qap QaA Qdu.
Import Qoj SiteTracker QbO QwG.
Import Qxp QUQ QPW QhK QT Qao Qam Qai Qob QJ Qab QG Qjd Qjt QQ Qah Qng QjS.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbO Qai QJ QG Qao QjS QcK.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6 Qaw.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qai Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS QQ Qap Qdu QG QJ QT QUQ Qao Qam Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import Qfx.
Import QjO.
Import QbO.
Import QT QaP Qao QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qam QaF QaA Qap Qcn QbU Qa6 QDw QtQ Qwf Qa3 QbF QPa Qgi Qkh Qbr QG Qaw QaR Qah Qas Qj5 Qa5 Qer QAD Q5S Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QG QQ QT QJ Qaw Qah Qab QFK Qxe Qai.
Import Q8S Qam FrameIterationWork QbU Qer QaF Qcn Qgi QaI Qap QaA Qao Qas.
Import QCO.
Import Relations.
Import Qbr QCO Qai Qa5 FrameIterationWork Qer Qa3 QaR QaI.
Import panSem.
Import QbF Qas Qao Qa3 Qab.
Import lemmas.
Import QT QQ QdP.
Import asm.
Import Qp5 Qap QaA Qam Qa6 QlW.
Import Qas QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5.
Import FrameIterationWork Qcn.
Import Qzs Qn2.
Import Qai Qap QaA QT Qam QQ Qao Qa3 QnV Qa6 Qas Qah QG QJ.
Import ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs QCE.
Import QcM Qbr.
Import finite_map alist.
Import QT QJ QO2 QG QPC Qof Qsu QbJ Qao QBm QQ Qcw Qr6 Qj5 QUU QEN.
Import Qa5 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG Qas QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QaR QfC.
Import Qa3 Qgi.
Import ProtectedGlobal.
Import Qke QiY QQ QT QJ Qap.
Import alist.
Import panProps.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qva Qah Qaw Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI QT Qao QQ Qap QaA QuP QbY QiY Qab QbU.
Import FrameIterationWork.
Import QJ Qai Qas QjO Qet QRx QCO.
Import Qam Qbs QaF QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QCO.
Import BBPc.
Import Qpf QgA QV5.
Import BBCopy Qm8.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yg98 {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y7(dec_clock x) ->YbX start y.
Definition Yg99 {F}(start:state 64 F)lower:=Yg4v start lower/\Yg98 start lower.
Theorem Yg9A input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg99 start lower ->Yg5J start lower.
Proof.
intros D start U P(Clean&Disp);split;[exact Clean|].
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(N.eq_dec(w2n op)32)as[E|N32].
- exfalso;apply NK;split;[exact E|exact(YT4 start a M(Yab _ _ _ D)Site)].
- exact(Disp head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp N32 Pc Site Body Ey Fetch P2 Arena).
Qed.
  End QoX.
Module QbS3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qbd QaP Qao Qer QaI QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaU QfX QaF QaA Qap Qaj QEH Qa6 QDw QtQ QbZ Qwf Qj5 Qa3 QbF QPa Qgi Qkh Qbr QaR Qa5.
Import SourceSemantics.
Import QRx QlQ.
Import lemmas.
Import QbI QGm QaF QlQ QrA.
Open Scope N_scope.
  Lemma Yg9B {F}(s t:state 64 F)ev rec op(L:state 64 F->Prop):eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r -> (YdL s z ev rec/\Yjj z ev rec) \/(exists rv,r=Some(panSem.Return rv) /\L z)) ->evaluate(Yz,s)=(None,t) -> (YdL s t ev rec/\Yad t ev) \/(exists z,L z/\t=set_locals(locals s)z).
Proof.
intros Fetch M Fr Gap Action Call;set(en:=YaY s op)in*.
destruct(YaD YF Yz s)as(grade&W).
destruct(YgS s t op grade(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Action z _ Run Logic.I)as[(Bw&Bs)|(rv' &_&Lz)].
+left;split;[exact(Ysc s z _ ev rec eq_refl Bw)|exact(proj2(YO3 z(set_locals(locals s)z)ev rec eq_refl Bs))].
+right;exists z;split;[exact Lz|reflexivity].
- destruct(Action z _ Run eq_refl)as[(Bw&Bs)|(rv' &E&_)];[|discriminate E].
left.
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct Bw as(Lz&Keep).
split.
+split.
*exact(Yey u t ev rec(f_equal(@Yx _)End)(Y9G entry u ev rec err v Mz Fr Gap Lz Arg Body)).
*intros a Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(eq_trans(Ydyp entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body a Watch)(Keep a Watch)).
+destruct(YO3 z entry ev rec eq_refl Bs)as((Ez&Cz&Bz&Sz) &Gz).
destruct(YX6 entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et&Ct&Bt&St).
exact(proj2(YO3 u t ev rec End(conj(conj Et(conj Ct(conj Bt St)))(Ydc9 entry u ev rec err v Mz Bz Ez Cz Fr Gap Arg Body Gz)))).
Qed.
End QbS3.
Module Qeu.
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
Import QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qdu.
Import Qoj QaU SiteTracker QbO QwG.
Import Qxp QUQ QPW QhK QZ QT Qao Qob QJ Qab QG Qjd Qjt Qng QjS.
Import Base.
Import SourceSemantics.
Import QT QbO QJ QG QZ Qao QjS QcX QcK.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS Qdu QG QJ QT QaU QUQ Qao QZ Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import Qfx.
Import QbO.
Import QT QaP Qao QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import QZ QaU QzM Qcn Qa6 QDw QtQ Qwf Qa3 QbF QPa Qgi Qkh Qbr QG QaR Qj5 Qa5 Qer QcX Q5S.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QG QT QJ QZ Qab QFK Qxe.
Import Q8S FrameIterationWork Qer Qcn Qgi QaI Qao.
Import Relations.
Import Qbr Qa5 FrameIterationWork Qbv Qer Qa3 QZ QaR QaI.
Import panSem.
Import Qbv QbF Qao QZ Qa3 Qab.
Import lemmas.
Import QT QdP.
Import asm.
Import Qp5 Qa6 QlW.
Import QZ QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5.
Import FrameIterationWork Qcn.
Import QdQ Qzs Ql8.
Import QT QZ Qao Qa3 QnV Qa6 Qbv QG QJ Qae.
Import ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs QCE.
Import QcM Qbr.
Import finite_map alist.
Import QT QJ QO2 QG QPC Qof Qsu QbJ QZ Qao QBm Qcw Qr6 Qj5 QUU QEN.
Import Qa5 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QZ QaR QfC.
Import Qa3 Qgi.
Import ProtectedGlobal.
Import Qke QiY QT QJ.
Import alist.
Import panProps.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qva Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI QT Qao QZ QuP QbY QiY QcX Qab.
Import FrameIterationWork.
Import QJ Qet Qbv QRx.
Import Qae Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QgA QV5.
Import BBCopy.
Import Qj6 Qdu QG QpX.
Import QRT ProtectedGlobal Qat.
Import Qb5f Q9O Qbv Q9u Qb5g Qb5h QaN Qr6 QCz.
Import QT Qao QZ QaI FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QdQ Ql3 Qer Qn6 Qcw QaU Qkc QcF Qbs Qae Q2i QQ3 QcK.
Import QtQ.
Import QQ3.
Import QPR QTG QE7 Qr6 Qzs Ql8 Qto Qj6 Qke QT QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import QaU.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qbv QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qat Qha.
Import QEc.
Import Qiq QSz QaT QjZ QRp QRT Qbs.
Import QbY QuP.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg QbR1.
Import QbRU QRs.
Import Qeg.
Import Q73 QbRb.
Import Qada Qcn.
Import Ql3 Qom QaMh QCy QAm.
Import Qdu QcK Qaqp QwG.
Import QPR Qto SiteTracker QE7 QeN Qr6 Qzs Ql8.
Import Qau QJ7 Qke QiV QTG Qbr Qgc QdQ Qof QaX QaR Qgq QGW.
Import Q4O Qao.
Import QyQ QZ QT.
Import FrameIterationWork Qer.
Import Qvv QJ.
Import ProtectedGlobal QcX.
Import Qab QaI QG QaU QPh Qnr QD2 Qbv QBW QaP Qae Qa6 QzM QDw Qwf Qa5 Qgi QtQ Q8C QbJ Qcw QcM Qa3 Qj5 QbF.
Open Scope N_scope.
  Definition YwB(start:state 64 HostMemory.HostMemory)lower:= (forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->YbE(dec_clock x)y j ->lower+1<=clock y ->YbX start x -> (forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->holds(suspended_output parent rec)(memory x)) /\ (forall rec prev,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yj x rec 8=panSem.Word prev ->w2n(Y8(memory x)rec 48)<=w2n prev) /\ (forall child rec parent prev,FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->Yj x rec 8=panSem.Word prev -> (forall mid ep en r z,reached YR(dec_clock x)Ybq mid ->Yl mid=Yl(dec_clock x) ->evaluate(Ye2,YaX(dec_clock x))=(None,mid) ->evaluate(QdQ.epilogue_call,mid)=(None,ep) ->follows_route YwW YR(dec_clock x)YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->reached QG.entry_call start Qcw.finish_body en ->Yl en=Yl ep ->evaluate(Qcw.finish_body,en)=(r,z) ->Yah r ->lower+1<=clock z -> (((forall ds a,lreach(Yh guestFn_finish_child)en Yef ds ->memory ds=memory en ->evaluate(Ydl,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart))) /\ (((forall ds v a,lreach(Yh guestFn_finish_child)en Yef ds ->evaluate(Ydl,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) /\ (((forall x args body ls rt,lreach(Yh guestFn_finish_child)en Ydl x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->Yje(set_locals ls(dec_clock x))parent(Yz3 parent prev) /\Yvy x(Yz3 parent prev))))))).
  End Qeu.
Module QbS4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab QdP.
Import asm.
Import QlW QaR QfC Qqm QJ.
Import alignment.
Import Qbb Qao Qa6 QN QT Qnr.
Import Parameters SourceSemantics.
Import Qab Q2b QPh.
Import SourceAllocation.
Import QD2 QbF Qa3.
Import QT QN Qbd QaP Qao Qer QaI QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QaF QDw Qa3.
Import QbF QUR QkI.
Import ProtectedGlobal.
Import QhC QAk.
Import Qlf QeN QiQ SiteTracker Qgi QtQ Qom.
Import QmF Qwf.
Import SourceSemantics.
Import QaF Qgi Qab.
Import Qbb SiteTracker.
Import QaN.
Import QkI.
Import Qao QnV QaN.
Import MessageFields.
Import Qa6 QDw QtQ Qwf Qj5 Qa3 QbF QPa Qgi Qkh Qbr QaR Qa5 QRx.
Import QJ QT QN Qab Qbd QaF FrameIterationWork.
Import QfE.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Yg9C op:(op=244 \/op=250) ->exists f,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\Yh(Yax op)=Yh f.
Proof. intros[->| ->];[exists guestFn_op_delegatecall|exists guestFn_op_staticcall];auto. Qed.
  Definition Yg9D {F}(s z:state 64 F)op:=exists e f0 en mid value t', (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) /\Yh(Yax op)=Yh f0/\ Yl e=Yl(YaY s(n2w op)) /\evaluate(Yh f0,e)=(Some(panSem.Return value),t') /\ Yl z=Yl t' /\reached(Yh f0)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t'=Yl mid.
  End QbS4.
Module ReachReturning.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaO Qav Qbo QbE QdM QbD QacY Qdu Qaj Qaq Qa4.
Import extra.
Import panSem panProps.
Import QN QT QJ Qaj QaU Qbm QFR Qab Qaq Qax QacZ QIs.
Open Scope N_scope.
Local Opaque evaluate.
  Section ReachReturning.
Variables(mark:prog 64->bool)(allowX:funname->bool)(leaf:prog 64->bool)(allow:funname->bool).
Fixpoint rr_check(p:prog 64):bool:=if excludes_site mark allowX p then true else match p with|Dec _ _ _ b=>rr_check b|Seq a b=>rr_check a&&rr_check b&&(excludes_site mark allowX b||fallthrough_check leaf allow a) |If _ a b=>rr_check a&&rr_check b|DecCall _ _ f _ b=>allowX f&&(excludes_site mark allowX b||allow f) &&rr_check b|Call(Some(_,None))f _=>allowX f|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis transfer:forall x y,Yl y=Yl x ->P x ->P y.
Hypothesis leaves:forall q,leaf q=true ->YdDh root start P q.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YdDi root start P site f args.
Hypothesis closed:forallb(YaG mark allowX)(functions guestAst)=true.
End ReachReturning.
End ReachReturning.
Module QS7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab QdP.
Import asm.
Import QlW QQ QaR QfC Qqm QJ.
Import alignment.
Import Qbb Qao Qa6 QN QT Qnr QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q2b Qac QPh.
Import SourceAllocation.
Import QD2 QbF Qa3.
Import QT QN Qbd QaP Qao Qer QaI QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs Qak Qaq QaF QDw Qa3.
Import QbF QaU QUR QkI.
Import ProtectedGlobal.
Import QhC Qas QAk.
Import Qlf QeN QbD QQ QiQ SiteTracker Qgi QtQ Qom.
Import Qac QY QmF Qwf.
Import SourceSemantics.
Import QaF Qgi Qab.
Import Qas QbD Qbb SiteTracker.
Import QaN.
Import QnV Qbp.
Import QaN QeN Q1B.
Import QlW QjF Qau Qa7.
Import QDw QPa Qkh Qai Qbr Qaw QaR Qah.
Import QlT.
Import QaP Qa6.
Import MessageFields.
Import QbO Qxp Qjt Qjd QjS Qac.
Import QD2 Q2b QkI QRx Qwf QtQ Qbb Qgi QAk QbF Qng QPW QbD Qas.
Import Qqf.
Import QN QT QJ QO2 QG QPC Qof Qaq Qsu QbJ Qak QBm QQ Qcw Qr6 QUU QY Qa5 Qab.
Import QaU Qj5.
Import FrameIterationWork Qbd QaF.
Import Qa9F Qa3 Qao QEN.
Import ProtectedGlobal Qa3D.
Import QbF4.
Import Base.
Import Qbp QaN QbY QSX.
Import QN QT QJ QG QQ QaT Qab Qh8 Qhl QaX Qak Qac QbJ Qbb Qha Qau.
Import Qa7 Qat.
Import words alignment.
Import panSem.
Import Qau QaT.
Import SourceSemantics Parameters.
Import Qai.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QQ QY QaX Qaq Qah QaT QG Qaw Qac Qak QgU Qbp Qas QbX Qab Qau Qfq Qa7 Qbs.
Import Ast HostMemory.
Import Qaw Qah QY QG Qak QK1 QaN Qbp QIs QbD Qadt.
Import QQ Qac QJ Qab Qha.
Import Qaq Qcg Qao.
Import QN QT Qnr Qau Qa7 QaT Qbs.
Import extra.
Import QaP QhS Qeg Qms Qai Qhi Qgq QY Qj0 Qh8 QaT Qbp Qas Qac QaYI.
Import Qbs.
Import QN QT Qak QG Qaw QQ QbD QJ QaN Qab QbO.
Import option.
Import ProtectedGlobal QaI.
Import QN QQ QT QJ.
Import alist.
Import panProps.
Import Qf1 QaN Qva.
Import Qcg Qaq Qc4 Qke QUR Qbs Qlf QeN Qom.
Import Qbr Qai QG QbF4 QbO Qak Qbd QY QaF Qn2 Qa5 Q8R QZ6 QgA QmF QV5.
Import SiteTracker Qab.
Import Qbp QAk.
Import Qaw Qah QPa QbD.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QN QT Qao QQ Qas Qa6 Qgi QtQ Qbb Qa3 Qarf QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import QG Qfx QaI QY Qa5 QaR Qab Qak.
Import QaF Qac FrameIterationWork Qbd.
Import Qbr QaX Qcw Qeg Qai.
Import QZ6 Qah Qaw QbCW QbCa QbCZ Qas QgA QaU QbD Qaq Q8R QbCR.
Import ProtectedGlobal.
Import QT QN QJ Qao QQ QbCg QoA QbCm QiQ Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom QAk QbF Qbb.
Import list.
Import QbDU QV5 QbD QbF QAk QdP Qp5.
Import QlW.
Import Qas QjF QfC.
Import QGW.
Import Q4O QT QN QQ Qa6 Qao.
Import ProtectedGlobal Qab.
Import QPh QD2.
Import ffi.
Import QyQ Qer Qvv.
Import QPh Qnr.
Import Qiq.
Import QD2 Qr6.
Import Qbs QhS Qbb Qgv.
Import QaP QXi QadT Qwf Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF QjQ.
Import Qfp QhC Qjd Qjt Qaqt.
Import QhK QaU Qdu QjS QAk Qkh Qc4 Qak QaX Qac QgU QbX Qfq Qa7 Qcg Qa3 QnV QK1.
Import QbD QIs.
Import Q0g.
Import QaI QaF FrameIterationWork.
Import QaR Qa5 QO7 QCE Qaw.
Import QT QjF QbJ Qbd QrT QlW.
Import MessageFields.
Import QGW QQ.
Import QvB Qab.
Import Qah QG Qa6 Qai Qas Qbr Qn2 Qau QUg QtQ.
Import Qha ProtectedGlobal.
Import QaT Q6q QJ QaN Qbp QN Qaq QY Qao Qgq QbO.
Import finite_map alist.
Import Qvn Qaq QvB Qke QiY Qy8 QAr QaCo Qof Qas QN QT QQ QhC QsJ Qai QlT Qaw.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma warm_safe:Yq2(Yh guestFn_warm_address).
Proof. unfold Yq2,YbL7;intros k I;cbn[YJy map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma Yg9E:complete_pairs(Yh guestFn_warm_address)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg9F:Yq2(Yh guestFn_get_account).
Proof. unfold Yq2,YbL7;intros k I;cbn[YJy map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma Yg9G:complete_pairs(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma Yg9H input ctxt s0 k lower(en z:state 64 HostMemory.HostMemory)body r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body en ->Yq2 body ->complete_pairs body=true ->evaluate(body,en)=(r,z) ->Yah r ->lower<=clock z ->Y7 en ->Y7 z.
Proof.
intros D start U P Reach Safe Complete Run Fl Low Ar.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(B:base_addr start=n2w sourceBase)by exact(Yab _ _ _ D).
assert(HR:Y9T r)by(destruct r as[[| | | |rv|tag ex|evt]|];cbn in Fl|-*;tauto).
exact(YbhF QG.entry_call start lower C0 B U P(body,en)Reach Safe Complete r z Run HR Low Ar).
Qed.
  Lemma Yg9I input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y8Y rec(set_locals ls(dec_clock x))) ->YcQ(before_mark mark body)e(rjbL o ev rec)site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(YsY a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(YfxS(before_mark mark body)e o ev rec site args Me Fe Gap Here Seeds x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
exact(conj Bz(conj Pz(Yg9H input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)warm_safe Yg9E Body Fl Lz(proj2(proj2 Ix))))).
Qed.
  Lemma Yg9J input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->YcQ(before_mark mark body)e(rjbL o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(YsY a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->QJ.entry_call x'(strlit "get_account")args p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->reached QG.entry_call start(Yh guestFn_get_account)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\ga_rt(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(YsY a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' &Rp').
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' &_&Look' &_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(reached_trans _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))). }
pose proof(YfxT input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
exact(conj Bz(conj Pz(Yg9H input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)Yg9F Yg9G Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End QS7.
Module ReachKey.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaO Qav Qbo QbE QdM QbD QacY Qdu Qaj Qaq Qa4.
Import extra.
Import panSem panProps.
Import QN QT QJ Qaj QaU Qbm QFR Qab Qaq Qax QacZ QU QIs QaO Qbc.
Import ReachReturning Q0g.
Open Scope N_scope.
Local Opaque evaluate.
  Section ReachKey.
Variables(mark:prog 64->bool)(allowX:funname->bool)(leaf:prog 64->bool)(allow:funname->bool)(key:mlstring).
Fixpoint rrk_check(p:prog 64):bool:=if excludes_site mark allowX p then true else match p with|Dec name _ _ b=>negb(bool_decide(name=key)) &&rrk_check b|Seq a b=>rrk_check a&&rrk_check b&&framed key a&& (excludes_site mark allowX b||(fallthrough_check leaf allow a&&keeps_operand_on_descent key leaf a)) |If _ a b=>rrk_check a&&rrk_check b|DecCall name _ f _ b=>negb(bool_decide(name=key)) &&allowX f&&(excludes_site mark allowX b||allow f) &&rrk_check b|Call(Some(_,None))f _=>allowX f|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(w:word 64).
Hypothesis transfer:forall x y,Yl y=Yl x ->P x ->P y.
Hypothesis leaves:forall q,leaf q=true ->forall x t,reached root start q x ->P x ->Ya x key w ->evaluate(q,x)=(None,t) ->P t.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YdEa root start P key w site f args.
Hypothesis closed:forallb(YaG mark allowX)(functions guestAst)=true.
Theorem Yg9K p:rrk_check p=true ->forall s q t,code s=Yi ->reached root start p s ->P s ->Ya s key w ->reached p s q t ->mark q=true ->P t/\Ya t key w.
Proof.
induction p;intros Check st site fin C Root Init Key At Mark;cbn[rrk_check]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaS mark allowX closed _ _ _ _ C Safe At);congruence];try discriminate Check;destruct(Ya4 _ _ _ _ At)as[(_& ->)|(x&u&Edge&Tail)];try exact(conj Init Key);pose proof(YfB _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;repeat rewrite andb_true_iff in Check.
- destruct Check as(No&Check);inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(transfer st(set_var m val st)eq_refl Init)| |exact Tail|exact Mark].
apply Yat;[apply YdEZ;exact No|exact Key].
- destruct Check as(((L&R) &Frame) &Prefix);inversion Edge;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|exact Cu|exact Next| | |exact Tail|exact Mark].
*apply orb_true_iff in Prefix as[Bad|Good];[pose proof(YaS mark allowX closed _ _ _ _ Cu Bad Tail);congruence|].
apply andb_true_iff in Good as(Good&KeepA).
eapply(YdEb root start P key w transfer leaf allow leaves calls _ Good KeepA);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|exact Key|eassumption].
*match goal with L0:evaluate(p1,st)=(None,_)|-_=>unfold Ya;rewrite(Ybf key p1 Frame st _ None L0 Logic.I);exact Key end.
- destruct Check as(L&R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL mark allowX closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(YaS mark allowX closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as(((No&Allowed) &Effect) &Rest);inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL mark allowX closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(YaS mark allowX closed _ _ _ _ Cu Off Tail);congruence.
+apply orb_true_iff in Effect as[Excluded|Paid].
{ pose proof(YaS mark allowX closed _ _ _ _ Cu Excluded Tail);congruence. }
eapply IHp;[exact Rest|exact Cu|exact Next| | |exact Tail|exact Mark].
*lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>lazymatch goal with|-P ?endp=>apply(transfer z endp eq_refl)end;eapply(calls(DecCall m(shape_of val)m0 l x)m0 l Paid(conj eq_refl eq_refl));[exact Root|exact Init|exact Key|exact E|exact B]end.
*apply Yat;[apply YdEZ;exact No|exact Key].
Qed.
End ReachKey.
End ReachKey.
Module QbS5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab QdP QZ.
Import asm.
Import QlW QaR QfC Qqm QJ.
Import alignment.
Import Qad Qbb QU Qao QZ Qa6 QN QT Qnr.
Import Parameters SourceSemantics.
Import Qab Q2b QPh.
Import SourceAllocation.
Import QD2 QbF Qa3 QbZ.
Import QT QN QU Qbd QaP Qao QZ Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QZ QDw Qa3.
Import QbF QUR QkI.
Import ProtectedGlobal.
Import QhC QAk.
Import Qad Qlf QeN QiQ SiteTracker Qgi QtQ Qom.
Import QmF Qwf QbZ.
Import SourceSemantics.
Import Qgi Qab Qcq.
Import Qbb SiteTracker.
Import QaN.
Import QnV.
Import QaN QeN Q1B.
Import QlW QjF Qau Qa7.
Import QDw QPa Qkh Qbr QaR.
Import QaP Qa6 Qcq.
Import MessageFields.
Import QbO Qxp Qjt Qjd QjS.
Import QD2 Q2b Qad QkI QRx Qwf QtQ Qbb QbZ Qgi QAk QbF Qng QPW.
Import QN QT QJ QU QO2 QPC Qof Qsu QbJ QZ QBm Qcw Qr6 QUU Qa5 Qab.
Import Qj5.
Import FrameIterationWork Qbd.
Import Qa9F Qa3 Qao QEN.
Import ProtectedGlobal Qa3D.
Import QbF4.
Import Base.
Import QaN QbY QSX.
Import QN QT QJ QaT Qad Qab QU QZ Qh8 Qhl QaX QbJ Qbb Qha Qau.
Import Qa7 Qat.
Import words alignment.
Import panSem.
Import Qau QaT Qad.
Import SourceSemantics Parameters.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QaX Qad QaT QZ QU QgU QbX Qab Qau Qfq Qa7 Qbs.
Import Ast HostMemory.
Import QK1 QaN QIs Qp0 Qadt.
Import QU QJ Qab Qha.
Import Qao.
Import QN QT Qnr QZ Qau Qa7 QaT Qad Qbs.
Import extra.
Import QaP QhS Qeg Qms Qhi Qgq Qj0 Qh8 QaT QZ.
Import Qbs.
Import QN QT Qad QJ QaN Qab QU QbO.
Import option.
Import ProtectedGlobal QaI.
Import Qad QN QU QT QJ.
Import alist.
Import panProps.
Import Qf1 QaN Qva.
Import Qc4 Qke QUR Qbs Qad Qlf QeN Qom.
Import Qbr QbF4 QbO Qbd Qa5 Q8R QZ6 QgA QmF QV5.
Import SiteTracker Qab.
Import QAk.
Import QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QN QT QU QZ Qao Qa6 Qgi QtQ QbZ Qbb Qa3 Qarf QJ Qcq.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo Qpc.
Import QZ Qfx QaI Qa5 QaR Qab.
Import FrameIterationWork Qbd.
Import Qbr QaX Qcw Qeg.
Import QZ6 QbCW QbCa QbCZ QgA Q8R QbCR.
Import ProtectedGlobal.
Import QT QN QJ Qao QU QbCg QoA QbCm QiQ Qcq Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom QAk QbF Qbb.
Import list.
Import QbDU QV5 QbZ QbF QAk QdP Qp5.
Import QlW.
Import QjF QfC.
Import QGW.
Import Q4O QT QN QU QZ Qa6 Qao.
Import ProtectedGlobal Qab.
Import QPh QD2.
Import ffi.
Import QyQ Qer Qvv.
Import QPh Qnr.
Import Qiq.
Import QD2 Qr6.
Import Qbs QhS Qbb Qgv.
Import QaP QXi QadT Qwf Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF.
Import Qfp QhC Qjd Qjt Qaqt.
Import QhK Qdu QjS QAk QbZ Qkh Qc4 QaX QgU QbX Qfq Qa7 Qa3 QnV Qcq QK1.
Import Qp0 QIs.
Import Q0g.
Import QaI FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import QT QU QjF QbJ Qbd QrT QlW.
Import MessageFields.
Import QGW.
Import QZ Qab.
Import Qa6 Qbr Qad QkG Qau QUg QtQ.
Import Qha ProtectedGlobal.
Import QaT Q6q QJ QaN QN Qao Qgq Qls QbO.
Import finite_map alist.
Import Qke QiY Qy8 QaCo Qof QN QT QhC Qa6 QsJ Qp0 QkG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yg9L {F}(x:state 64 F)ev rec:YaB x ev rec ->w2n Yy<=w2n rec.
Proof.
intro Sx;destruct(Yfo x ev rec Sx)as(sp&_&Lo&Hi).
change(w2n Yy)with scratchStart;lia.
Qed.
  Lemma Yg9M {F}(x:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first addr:Yga x ev rec root bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->Ya x(strlit "addr")addr ->w2n Yy<=w2n rec ->Y8Y rec x.
Proof.
intros(_&_&_& (L1&L2) & (account&storage& (RM& (fl&Rows) & (R1&R2))))Ev Addr HL.
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyA x bs tx hp msg fence first _ root fl account storage RM Hp Rows R1 R2)as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj x ev 168=Word(Yq account))by(rewrite TA,R1,<-L1;apply Ybs).
exists ev,account,hp,addr;exact(conj Ev(conj S168(conj Row(conj Hp(conj Lim(conj Addr HL)))))).
Qed.
End QbS5.
Module QbS6.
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
Import QT QJ Qab QacZ QIs.
Import ReachReturning Q0g.
Import lemmas.
Import QT Qao Qab QdP.
Import asm.
Import QlW QaR QfC Qqm QJ.
Import alignment.
Import Qbb Qao Qa6 QT Qnr.
Import Parameters SourceSemantics.
Import Qab Q2b QPh.
Import SourceAllocation.
Import QD2 QbF Qa3.
Import QT Qcd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QDw Qa3.
Import QbF QUR QkI.
Import ProtectedGlobal.
Import QhC QAk.
Import Qcd Qlf QeN QiQ SiteTracker Qgi QtQ Qom.
Import QmF Qwf.
Import SourceSemantics.
Import Qgi Qab.
Import QjG Qcd Qbb SiteTracker.
Import QaN.
Import QnV.
Import QaN QeN Q1B.
Import QlW QjF Qau Qa7.
Import QDw QPa Qkh Qbr QaR.
Import Qav.
Import QaP Qa6.
Import MessageFields.
Import QbO Qxp Qjt Qjd QjS.
Import QD2 Q2b QkI QRx Qwf QtQ Qbb Qgi QAk QbF Qng QPW QjG.
Import QT QJ QO2 QPC Qof Qsu QbJ QBm Qcw Qr6 QUU Qa5 Qab.
Import Qj5.
Import FrameIterationWork.
Import Qa9F Qa3 Qcd Qao QEN.
Import ProtectedGlobal Qa3D.
Import QbF4.
Import Base.
Import QaN QbY QSX.
Import QT QJ QaT Qab Qh8 Qhl QaX QbJ Qbb Qha Qau.
Import Qa7 Qat.
Import words alignment.
Import Qau QaT.
Import SourceSemantics Parameters.
Import QT QJ QaN Qc4 ProtectedGlobal Qav.
Import QaX QaT QgU QbX Qab Qau Qfq Qa7 Qbs.
Import Ast HostMemory.
Import QK1 QjG QIs Qcd QHk Qadt.
Import Qha.
Import Qao.
Import Qnr Qau Qa7.
Import QaP QhS Qeg Qms Qhi Qgq Qj0 Qh8 QaT.
Import Qbs.
Import QT QJ QaN Qab QbO.
Import option.
Import ProtectedGlobal QaI.
Import QT QJ.
Import alist.
Import panProps.
Import Qf1 QaN Qva.
Import Qav Qc4 Qke QUR Qbs Qlf QeN Qom.
Import Qbr QbF4 QbO QjG Qcd Qa5 Q8R QZ6 QgA QmF QV5.
Import SiteTracker Qab.
Import QAk.
Import QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QT Qao Qa6 Qgi QtQ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import Qfx QaI Qa5 QaR Qab.
Import FrameIterationWork.
Import Qbr Qav QaX Qcw Qeg.
Import QZ6 QbCW QbCa QbCZ QgA Q8R QbCR.
Import ProtectedGlobal.
Import QT QJ Qao QbCg QoA QbCm QiQ Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom QAk QbF Qbb.
Import list.
Import QbDU QV5 QbF QAk QdP Qp5.
Import QlW.
Import QjF QfC.
Import QGW.
Import Q4O QT Qa6 Qao.
Import ProtectedGlobal Qab.
Import QPh QD2.
Import ffi.
Import QyQ Qer Qvv.
Import QPh Qnr.
Import Qiq.
Import QD2 Qr6.
Import Qbs QhS Qbb Qgv.
Import QaP QXi QadT Qwf Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF.
Import Qfp QhC Qjd Qjt Qaqt.
Import QhK Qdu QjS QAk Qkh Qc4 QaX QgU QbX Qfq Qa7 Qa3 QnV QK1 QjG.
Import QHk QIs.
Import Q0g QLk.
Import QaI FrameIterationWork.
Import QaR Qa5 QO7 QCE QIk.
Import QT QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qab.
Import Qa6 Qbr Qau QUg QtQ.
Import Qcd Qha ProtectedGlobal.
Import QaT Qav Q6q QJ QaN Qao Qgq QbO.
Import finite_map alist.
Import Qke QiY.
Import Qy8 QaCo Qof QhC Qa6 Qdu QjG QaN QO7.
Import QT QJ ProtectedGlobal Qgv.
Import QyQ.
Import ReachKey QIk QLk QHk QCE Qcd Qav.
Open Scope N_scope.
Local Opaque evaluate.
  Definition wmark(key:mlstring)(q:panLang.prog 64):bool:=match q with|panLang.Call(Some(None,None))f[Var Local n]=>bool_decide(f=strlit "warm_address") &&bool_decide(n=key)|_=>false end.
Lemma Yg9N key q:wmark key q=true ->q=YdEz key.
Proof.
unfold wmark;intro H;destruct q;try discriminate H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply andb_true_iff in H as(H1&H2);apply bool_decide_spec in H1,H2;subst;reflexivity.
Qed.
Fixpoint grow_bad(m:panLang.prog 64->bool)(bad:list mlstring)(n:nat):list mlstring:=match n with O=>bad|S n'=>let nb:=List.map fst(List.filter(fun it=>negb(YaG m(fun f=>negb(Ydx bad f))it))(functions guestAst))in if Nat.eqb(List.length nb)0 then bad else grow_bad m(bad++nb)n' end.
Definition Yg9O:=Eval vm_compute in grow_bad(wmark(Yhs 244))[]20.
Definition Yg9P:=Eval vm_compute in grow_bad(wmark(Yhs 250))[]20.
Definition wax(op:N)f:=negb(Ydx(if N.eqb op 244 then Yg9O else Yg9P)f).
Definition wlf op(q:panLang.prog 64):bool:=YdDl q||wmark(Yhs op)q.
Definition wal f:=YdEc f||bool_decide(f=strlit "calculate_delegation_cost").
Example warm_closed op:(op=244 \/op=250) ->forallb(YaG(wmark(Yhs op))(wax op))(functions guestAst)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Example warm_check op:(op=244 \/op=250) ->rrk_check(wmark(Yhs op))(wax op)(wlf op)wal(Yhs op)(YoC op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
  End QbS6.
Module QbS7.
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
Import QT QJ Qab Qaq QacZ QIs.
Import ReachReturning Q0g.
Import lemmas.
Import QT Qao Qab QdP.
Import asm.
Import QlW QaR QfC Qqm QJ.
Import alignment.
Import Qbb Qao Qa6 QT Qnr.
Import Parameters SourceSemantics.
Import Qab Q2b QPh.
Import SourceAllocation.
Import QD2 QbF Qa3.
Import QT Qcd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs Qaq QDw Qa3.
Import QbF QUR QkI.
Import ProtectedGlobal.
Import QhC QAk.
Import Qcd Qlf QeN QiQ SiteTracker Qgi QtQ Qom.
Import QmF Qwf.
Import SourceSemantics.
Import Qgi Qab.
Import Qcd Qbb SiteTracker.
Import QaN.
Import QnV.
Import QaN QeN Q1B.
Import QlW QjF Qau Qa7.
Import QDw QPa Qkh Qbr QaR.
Import Qav.
Import QaP Qa6.
Import MessageFields.
Import QbO Qxp Qjt Qjd QjS.
Import QD2 Q2b QkI QRx Qwf QtQ Qbb Qgi QAk QbF Qng QPW.
Import QT QJ QO2 QPC Qof Qaq Qsu QbJ QBm Qcw Qr6 QUU Qa5 Qab.
Import Qj5.
Import FrameIterationWork.
Import Qa9F Qa3 Qcd Qao QEN.
Import ProtectedGlobal Qa3D.
Import QbF4.
Import Base.
Import QaN QbY QSX.
Import QT QJ QaT Qab Qh8 Qhl QaX QbJ Qbb Qha Qau.
Import Qa7 Qat.
Import words alignment.
Import Qau QaT.
Import SourceSemantics Parameters.
Import QT QJ QaN Qc4 ProtectedGlobal Qav.
Import QaX Qaq QaT QgU QbX Qab Qau Qfq Qa7 Qbs.
Import Ast HostMemory.
Import QK1 QIs Qcd Qadt.
Import Qha.
Import Qaq.
Import Qao.
Import Qnr Qau Qa7.
Import QaP QhS Qeg Qms Qhi Qgq Qj0 Qh8 QaT.
Import Qbs.
Import QT QJ QaN Qab QbO.
Import option.
Import ProtectedGlobal QaI.
Import QT QJ.
Import alist.
Import panProps.
Import Qf1 QaN Qva.
Import Qaq Qav Qc4 Qke QUR Qbs Qlf QeN Qom.
Import Qbr QbF4 QbO Qcd Qa5 Q8R QZ6 QgA QmF QV5.
Import SiteTracker Qab.
Import QAk.
Import QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QT Qao Qa6 Qgi QtQ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import Qfx QaI Qa5 QaR Qab.
Import FrameIterationWork.
Import Qbr Qav QaX Qcw Qeg.
Import QZ6 QbCW QbCa QbCZ QgA Qaq Q8R QbCR.
Import ProtectedGlobal.
Import QT QJ Qao QbCg QoA QbCm QiQ Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom QAk QbF Qbb.
Import list.
Import QbDU QV5 QbF QAk QdP Qp5.
Import QlW.
Import QjF QfC.
Import QGW.
Import Q4O QT Qa6 Qao.
Import ProtectedGlobal Qab.
Import QPh QD2.
Import ffi.
Import QyQ Qer Qvv.
Import QPh Qnr.
Import Qiq.
Import QD2 Qr6.
Import Qbs QhS Qbb Qgv.
Import QaP QXi QadT Qwf Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF.
Import Qfp QhC Qjd Qjt Qaqt.
Import QhK Qdu QjS QAk Qkh Qc4 QaX QgU QbX Qfq Qa7 Qa3 QnV QK1.
Import QIs.
Import Q0g.
Import QaI FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import QT QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qab.
Import Qa6 Qbr Qau QUg QtQ.
Import Qcd Qha ProtectedGlobal.
Import QaT Qav Q6q QJ QaN Qaq Qao Qgq QbO.
Import finite_map alist.
Import QiY.
Import Qy8 QaCo Qof QhC Qa6 Qdu QaN QO7.
Import ProtectedGlobal Qgv.
Import QyQ.
Import ReachKey QCE Qcd.
Import QhK Qaq QT Qke QaP QDC QaMp QJ QbS6 Qav.
Open Scope N_scope.
Local Opaque evaluate.
Fixpoint nsuffix n(p:panLang.prog 64):option(panLang.prog 64):=match n with|O=>Some p|S k=>match p with panLang.Seq _ q|panLang.Dec _ _ _ q|panLang.DecCall _ _ _ _ q=>nsuffix k q|_=>None end end.
Section SuffixReach.
Variables(m:panLang.prog 64->bool)(ax:funname->bool).
Fixpoint nonly n(p:panLang.prog 64):bool:=match n with|O=>true|S k=>negb(m p) &&match p with panLang.Seq a q=>excludes_site m ax a&&nonly k q|panLang.Dec _ _ _ q=>nonly k q|panLang.DecCall _ _ f _ q=>ax f&&nonly k q|_=>false end end.
Hypothesis closed:forallb(YaG m ax)(functions guestAst)=true.
  End SuffixReach.
  Definition wcall(q:panLang.prog 64):bool:=match q with|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "warm_address")|_=>false end.
Lemma Yg9Q q f args:YN q f args ->f=strlit "warm_address" ->wcall q=true.
Proof. intros Here ->;destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[wcall];apply bool_decide_spec;reflexivity. Qed.
Definition Yg9R:=Eval vm_compute in grow_bad wcall[]20.
Definition wcx f:=negb(Ydx Yg9R f).
Example wcall_closed:forallb(YaG wcall wcx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QbS7.
Module QBB.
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
Import QT QJ Qab QacZ QIs.
Import ReachReturning Q0g.
Import lemmas.
Import QT Qao Qab QdP.
Import asm.
Import QlW QaR QfC Qqm QJ.
Import alignment.
Import Qbb Qao Qa6 QT Qnr.
Import Parameters SourceSemantics.
Import Qab Q2b QPh.
Import SourceAllocation.
Import QD2 QbF Qa3.
Import QT QaP Qao Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QDw Qa3.
Import QbF QUR QkI.
Import ProtectedGlobal.
Import QhC QAk.
Import Qlf QeN QiQ SiteTracker Qgi QtQ Qom.
Import QmF Qwf.
Import SourceSemantics.
Import Qgi Qab.
Import QjG QlC Qbb SiteTracker.
Import QaN.
Import QnV.
Import QaN QeN Q1B.
Import QlW QjF Qau Qa7.
Import QDw QPa Qkh Qbr QaR.
Import QaP Qa6.
Import MessageFields.
Import QbO Qxp Qjt Qjd QjS.
Import QD2 Q2b QkI QRx Qwf QtQ Qbb Qgi QAk QbF Qng QPW QjG QlC.
Import QT QJ QO2 QPC Qof Qsu QbJ QBm Qcw Qr6 QUU Qa5 Qab.
Import Qj5.
Import FrameIterationWork.
Import Qa9F Qa3 Qao QEN.
Import ProtectedGlobal Qa3D.
Import QbF4.
Import Base.
Import QaN QbY QSX QlC.
Import QT QJ QaT Qab Qh8 Qhl QaX QbJ Qbb Qha Qau.
Import Qa7 Qat.
Import words alignment.
Import Qau QaT.
Import SourceSemantics Parameters.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import QaX QaT QgU QbX Qab Qau Qfq Qa7 Qbs.
Import Ast HostMemory.
Import QK1 QjG QlC QIs Qadt.
Import Qha.
Import Qao.
Import Qnr Qau Qa7.
Import QaP QhS Qeg Qms Qhi Qgq Qj0 Qh8 QaT.
Import Qbs.
Import QT QJ QaN Qab QbO.
Import option.
Import ProtectedGlobal QaI.
Import QT QJ.
Import alist.
Import panProps.
Import Qf1 QaN Qva.
Import Qc4 Qke QUR Qbs Qlf QeN Qom.
Import Qbr QbF4 QbO QjG QlC Qa5 Q8R QZ6 QgA QmF QV5.
Import SiteTracker Qab.
Import QAk.
Import QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QT Qao Qa6 Qgi QtQ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import Qfx QaI Qa5 QaR Qab.
Import FrameIterationWork.
Import Qbr QaX Qcw Qeg.
Import QZ6 QbCW QbCa QbCZ QgA Q8R QbCR.
Import ProtectedGlobal.
Import QT QJ Qao QbCg QoA QbCm QiQ Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom QAk QbF Qbb.
Import list.
Import QbDU QV5 QbF QAk QdP Qp5.
Import QlW.
Import QjF QfC.
Import QGW.
Import Q4O QT Qa6 Qao.
Import ProtectedGlobal Qab.
Import QPh QD2.
Import ffi.
Import QyQ Qer Qvv.
Import QPh Qnr.
Import Qiq.
Import QD2 Qr6.
Import Qbs QhS Qbb Qgv.
Import QaP QXi QadT Qwf Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF.
Import Qfp QhC Qjd Qjt Qaqt.
Import QhK Qdu QjS QAk Qkh Qc4 QaX QgU QbX Qfq Qa7 Qa3 QnV QK1 QjG.
Import QIs QlC.
Import Q0g.
Import QaI FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import QT QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qab.
Import Qa6 Qbr Qau QUg QtQ.
Import Qha ProtectedGlobal.
Import QaT Q6q QJ QaN Qao Qgq QbO.
Import finite_map alist.
Import QiY.
Import Qy8 QaCo Qof QhC Qa6 Qdu QaN QO7.
Import ProtectedGlobal Qgv.
Import QyQ.
Import ReachKey.
Import QhK QT Qke QaP QDC QaMp QJ Qzs QbS7 QjG QCE QlC.
Open Scope N_scope.
Local Opaque evaluate.
  Definition YgC(op:N):=if N.eqb op 244 then guestFn_op_delegatecall else guestFn_op_staticcall.
Example cut_setup op:(op=244 \/op=250) ->nsuffix 7(Ydz(Yh(YgC op)))=Some(YoC op).
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
  End QBB.
Module QbS8.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qav Qbo Qdu.
Import extra.
Import panSem panProps.
Import QN QT QJ Qab QacZ QU QIs.
Import ReachReturning Q0g.
Import lemmas.
Import QT QN QU Qao Qab QdP.
Import asm.
Import QlW QQ QaR QfC Qqm QJ.
Import alignment.
Import Qbb QU Qao Qa6 QN QT Qnr QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q2b QPh.
Import SourceAllocation.
Import QD2 QbF Qa3.
Import QT QN QU QaP Qao Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QDw Qa3.
Import Ql5 QnD QbF QUR QkI.
Import ProtectedGlobal.
Import QhC Qas QAk.
Import Qlf QeN QQ QiQ SiteTracker Qgi QtQ Qom.
Import QY QmF Qwf.
Import SourceSemantics.
Import Qgi Qab.
Import Qas QlC Qbb SiteTracker.
Import QaN.
Import QnV.
Import QaN QeN Q1B.
Import QlW QjF QFS Qb1 Qau Qa7.
Import QDw QPa Qkh Qbr QaR.
Import Qav.
Import QaP Qa6.
Import MessageFields.
Import QbO Qxp Qjt Qjd QjS Ql5.
Import QD2 Q2b QkI QRx Qwf QtQ Qbb Qgi QAk QbF QbF3 Qng QPW QlC Qas.
Import QN QT QJ QU QO2 QG QPC Qof Qsu QbJ QBm QQ Qcw Qr6 QUU Qbo QY Qa5 Qab.
Import Qj5.
Import FrameIterationWork.
Import Qa9F Qa3 Qao QEN.
Import ProtectedGlobal Qa3D.
Import QbF4.
Import Base.
Import QaN QbY QSX QlC.
Import QN QT QJ QG QQ QaT Qab QU Qh8 Qhl QaX QbJ Qbb Qha Qau.
Import Qa7 Qat.
Import words alignment.
Import Qau QaT.
Import SourceSemantics Parameters.
Import QN QT QJ QaN Qc4 ProtectedGlobal Qav.
Import QQ QY QaX QaT QG QU Qbo QgU Qas QbX Qab Qau Qfq Qa7 Qbs.
Import Ast HostMemory.
Import QnD.
Import QK1 QlC QIs Qp0 Qadt.
Import Qha.
Import Qao Qb1.
Import Qnr Qau Qa7.
Import QaP QhS Qeg Qms Qhi Qgq QY Qj0 Qh8 QaT Qas.
Import Qbs.
Import QN QT QG QQ QJ QaN Qab QU QbO.
Import option.
Import ProtectedGlobal QaI.
Import QN QU QQ QT QJ.
Import alist.
Import panProps.
Import Qf1 QaN Qva Qbo.
Import Qav Qc4 Qke QUR Qbs Qlf QeN Qom.
Import Qbr QG QbF4 QbO QY QlC Qb1 Qa5 Q8R QZ6 QgA QmF QV5.
Import SiteTracker Qab.
Import QAk.
Import Qos QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QN QT QU Qao QQ Qas Qa6 Qgi QtQ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import QG Qfx QaI QY Qa5 QaR Qab.
Import FrameIterationWork.
Import Qbr Qav QaX Qcw Qeg.
Import QZ6 QbCW QbCa QbCZ Qas Ql5 QgA Q8R QbCR.
Import ProtectedGlobal.
Import QT QN QJ Qao QU QQ QbCg QoA QbCm QiQ Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom QAk QbF Qbb.
Import list.
Import QbDU QV5 QbF QAk QdP Qp5.
Import QlW.
Import Qas QjF QfC.
Import Ql5 QGW.
Import Q4O QT QN QU QQ Qa6 Qao.
Import ProtectedGlobal Qab.
Import QPh QD2.
Import ffi.
Import QyQ Qer Qvv.
Import QPh Qnr.
Import Qiq.
Import QD2 Qr6.
Import Qbs QhS Qbb Qgv.
Import QaP QXi QadT Qwf Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF.
Import Qfp QhC Qjd Qjt Qaqt.
Import QhK Qdu QjS QAk Qkh Qc4 QaX Qbo QgU QbX Qfq Qa7 Qa3 QnV Ql5 QFS QnD QK1.
Import Qp0 QIs QlC.
Import Q0g.
Import QaI FrameIterationWork.
Import QaR Qa5 QO7 QCE Qb1.
Import QT QU QjF QbJ QrT QlW.
Import MessageFields.
Import QGW QQ.
Import Qab.
Import QG Qa6 Qas Qbr Qau QUg QtQ.
Import Qha ProtectedGlobal.
Import QaT Qav Q6q QJ QaN QN QY Qao Qgq QbO.
Import finite_map alist.
Import QiY.
Import Qy8 QaCo Qof Qas QhC Qa6 Qb1 Qdu QaN QO7.
Import ProtectedGlobal Qgv.
Import QyQ.
Import ReachKey.
Import QG QY QhK QT QU Qke QaP QDC QaMp QJ Qav Qbo Qzs QRJ QlC Qab.
Import QN QQ QBB QbS7 QS2 Qos QCE Qp0.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma Yg9S {F}(s mid:state 64 F)key f args ev rec root bs pl rows n bo arr tx log builder msg fence first cost:YsD f=Some cost ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Yga s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yyp s mid key f args ->Yga mid ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Price M Fe Fr Place(Arenas&Ar&Stack&Links&a&b&G)Bind.
pose proof(YdCy s bs pl rows n bo arr tx log builder msg fence first root ev a b G Fe Links)as Child.
destruct(YZG s mid key f args ev rec cost bs pl rows n bo arr tx log builder msg fence first a b Price M Fe(conj Stack Child)Bind)as((St&New) &High&Gl).
split;[destruct Arenas as(h&f' &top&Ptr&Ord);exists h,f',top;split;[unfold YaH in*;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in*;now rewrite Gl|split;[exact St|split;[exact(proj2(proj2 New))|]]].
exists a,b.
destruct Place as[->|Above];[exact New|].
destruct(YdDO s mid ev root High Fr Above)as(KeepA&KeepB).
assert(Share:Ybi mid root msg).
{ destruct G as(_& (floor&A&B&_) &_);destruct New as(_& (hp&Pa&Pb&_) & (At&Bt));unfold Ybi;split;congruence. }
exact(YdCy mid bs pl rows n bo arr tx log builder msg fence first ev root a b New Fr Share).
Qed.
Section ChainReach.
Variables(m:panLang.prog 64->bool)(ax:funname->bool)(key:mlstring).
Fixpoint donly n(p:panLang.prog 64):bool:=match n with|O=>true|S k=>negb(m p) &&match p with panLang.DecCall _ _ f _ q=>ax f&&match YsD f with Some _=>true|None=>false end&&donly k q|_=>false end end.
Hypothesis closed:forallb(YaG m ax)(functions guestAst)=true.
  Lemma Yg9T {F} ev rec root bs pl rows n0 bo arr tx log builder msg fence first nn:YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->forall p cut(s u:state 64 F)q bound,nsuffix nn p=Some cut ->donly nn p=true ->mapped s ->Yga s ev rec root bs pl rows n0 bo arr tx log builder msg fence first -> (bound=true ->Ya s key(ev+n2w 240)%w) ->reached p s q u ->m q=true ->exists z,reached p s cut z/\reached cut z q u/\mapped z/\ Yga z ev rec root bs pl rows n0 bo arr tx log builder msg fence first/\ (scanned_to key nn p bound=true ->Ya z key(ev+n2w 240)%w).
Proof.
intros Fe Fr Place;induction nn;intros p cut s u q bound Cut Check M Ps Prev At Mark.
- injection Cut as<-;exists s;split;[constructor|split;[exact At|split;[exact M|split;[exact Ps|]]]].
cbn[scanned_to];exact Prev.
- cbn[donly]in Check;apply andb_true_iff in Check as[Nm Rest].
destruct(Ya4 _ _ _ _ At)as[(<- &_)|(a&en&Edge&More)].
{ rewrite Mark in Nm;discriminate Nm. }
destruct p;try discriminate Rest;cbn[nsuffix]in Cut.
apply andb_true_iff in Rest as[AxP Dn];apply andb_true_iff in AxP as[Ax Pr].
destruct(YsD _)as[cost|]eqn:Price in Pr;[clear Pr|discriminate Pr].
pose proof(proj1 M)as C.
inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL m ax closed _ _ _ _ _ _ C E Ax)as Off end.
assert(Ce:panSem.code(set_locals ls(dec_clock s))=Yi)by exact C.
pose proof(YaS m ax closed _ _ _ _ Ce Off More);congruence.
+lazymatch type of More with reached _(set_var ?k ?val(set_locals _ ?z0))_ _=>lazymatch goal with E:QJ.entry_call s ?f ?args ?b ?ls ?rt,B:evaluate(?b,_)=(Some(panSem.Return val),z0)|-_=>assert(Bind:Yyp s(set_var k val(set_locals(locals s)z0))k f args)by(destruct E as(vs&A&L&_);exists vs,b,ls,rt,val,z0;auto);pose proof(YI _ _ _ _ B M)as Mu;pose proof(Yg9S s _ k f args ev rec root bs pl rows n0 bo arr tx log builder msg fence first cost Price M Fe Fr Place Ps Bind)as Pm;pose proof Ps as(_&_&Stack&_);pose proof(YdDr key s _ ev bound k f args M(proj1 Stack)Bind Prev)as Km;destruct(IHnn _ cut(set_var k val(set_locals(locals s)z0))u q(YdDq key bound k f)Cut Dn Mu Pm Km More Mark)as(z&Path&Last&Mz&Pz&Kz);exists z;split;[exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Path)|split;[exact Last|split;[exact Mz|split;[exact Pz|]]]];cbn[scanned_to];rewrite Price;exact Kz end end.
Qed.
End ChainReach.
Example cut_donly op:(op=244 \/op=250) ->donly wcall wcx 7(Ydz(Yh(YgC op)))=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Example cut_scanned op:(op=244 \/op=250) ->scanned_to(Yhs op)7(Ydz(Yh(YgC op)))false=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
  End QbS8.
Module QbS9.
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
Import QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qas Qap QaA Qdu.
Import Qoj SiteTracker QbO QwG.
Import Qxp QUQ QPW QhK QT Qao Qam Qob QJ Qab QG Qjd Qjt Qng QjS.
Import Base.
Import SourceSemantics.
Import QT QbO QJ QG Qao QjS QcK.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS Qap Qdu QG QJ QT QUQ Qao Qam Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import Qfx.
Import QjO.
Import QbO.
Import QT QaP Qao QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qam QaF QaA Qap Qcn QbU Qa6 QDw QtQ Qwf Qa3 QbF QPa Qgi Qkh Qbr QG QaR Qas Qj5 Qa5 Qer Q5S.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QG QT QJ Qab QFK Qxe.
Import Q8S Qam FrameIterationWork QbU Qer QaF Qcn Qgi QaI Qap QaA Qao Qas.
Import QCO.
Import Relations.
Import Qbr QCO Qa5 FrameIterationWork Qer Qa3 QaR QaI.
Import panSem.
Import QbF Qas Qao Qa3 Qab.
Import lemmas.
Import QT QdP.
Import asm.
Import Qp5 Qap QaA Qam Qa6 QlW.
Import Qas QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5.
Import FrameIterationWork Qcn.
Import Qzs.
Import Qap QaA QT Qam Qao Qa3 QnV Qa6 Qas QG QJ.
Import ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs QCE.
Import QcM Qbr.
Import finite_map alist.
Import QT QJ QO2 QG QPC Qof Qsu QbJ Qao QBm Qcw Qr6 Qj5 QUU QEN.
Import Qa5 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG Qas QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QaR QfC.
Import Qa3 Qgi.
Import ProtectedGlobal.
Import Qke QiY QT QJ Qap.
Import alist.
Import panProps.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qva Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI QT Qao Qap QaA QuP QbY QiY Qab QbU.
Import FrameIterationWork.
Import QJ Qas QjO Qet QRx QCO.
Import Qam Qbs QaF QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QCO.
Import BBPc.
Import QgA QV5.
Import BBCopy.
Import Qj6 Qdu QG QpX.
Import QRT ProtectedGlobal Qat.
Import Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import QT Qao QaI QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 Qas SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qer Qam Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import QtQ.
Import QQ3.
Import QPR QTG QE7 Qr6 Qzs Qj6 Qke QT QaP Qao.
Import Qer QaI QaF FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qap QaA Qam.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb Qas SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qat Qha.
Import Qiq QSz QaT QjZ QRp QRT Qbs.
Import QbY QuP.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 QqW Qws QoA Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg QbR1.
Import QRs.
Import Qeg.
Import Q73 QbRb.
Import Qada QjO Qcn.
Import Qom QaMh QCy QAm.
Import Qdu QcK Qaqp QwG.
Import QPR SiteTracker QE7 QeN Qr6 Qzs.
Import Qau Qke QiV QTG Qbr Qof QaX Qgq QGW.
Import Q4O.
Import QyQ QbU.
Import FrameIterationWork Qer.
Import Qvv.
Import ProtectedGlobal.
Import QaF QaI QG QPh Qas QD2 QaP.
Import QDw Qwf Qa5 Qgi QtQ Q8C QbJ Qcw QcM Qa3 Qj5 QbF Qab QdP QlW.
Import QaR Qap QaA QfC Qqm QJ.
Import Qbb Qam Qao Qa6 QT Qnr.
Import Qab Q2b QPh.
Import SourceAllocation.
Import QD2 Qa3.
Import QbF.
Import QUR QkI.
Import ProtectedGlobal.
Import QhC QAk Qlf QeN QiQ QtQ Qom QmF Qwf QaF Qgi Qab QaA.
Import Qas Qbb SiteTracker.
Import QaN.
Import QkI.
Import MessageFields.
Import QJ QT Qab QaF FrameIterationWork QbU.
Import QbS4.
Open Scope N_scope.
    Definition Yg9U {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9D a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y7(dec_clock x) ->YbX start y.
  End QbS9.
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
Import QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qas Qap QaA Qaj Qdu QbD QgM QU.
Import Qoj SiteTracker QbO QwG.
Import Qxp QUQ QPW QhK QT Qao Qam Qob QJ Qab QN QG Qjd Qjt QQ Qah Qac Qaq Qng QjS.
Import Base.
Import SourceSemantics.
Import QT QU Qah QQ QbO Qac Qaq QJ QbD QN QG Qao QjS QcK Qaj.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS QQ Qap Qdu QbD Qaj QG QJ QN QT Qaq QUQ Qao Qam Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt QdY.
Import Qfx.
Import QjO QrA.
Import QbO.
Import QT QN QU Qcd Qbd QaP Qao QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qam QbD Qaq Qac QaF QaA Qap Qaj Qcn QbU Qa6 QDw QtQ QbZ Qwf Qa3 QbF QPa Qgi Qkh Qbr QG QaR Qah Qas Qj5 Qa5 Qer QlQ QbI Q5S.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QG QQ QT QN QJ Qah QU Qab QFK Qxe Qaq.
Import Qaj Q8S Qam FrameIterationWork QbU Qer QaF Qcn QlQ Qgi QbZ QaI Qap QaA Qao Qas Qbd.
Import QCO.
Import Relations.
Import Qbr QCO Qa5 FrameIterationWork QU Qer Qa3 Qac QaR QaI.
Import panSem.
Import QbF Qas Qao Qa3 Qab.
Import lemmas.
Import QT QN QU QQ QdP.
Import asm.
Import Qp5 Qap QaA Qam Qa6 QlW.
Import Qas QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5.
Import FrameIterationWork Qcn.
Import Qzs QdY Qn2.
Import QrA Qap QaA QT QN Qam QU QQ Qao Qa3 QnV Qa6 Qac Qas Qah QG QJ.
Import ProtectedGlobal Qau Qa7.
Import Qab Qaj QK1 QjG QfE QaN Qbp QIs Qcd Qaq QbD QCE.
Import QbI QcM Qbr QlQ.
Import finite_map alist.
Import QN QT QJ QU QO2 QG QPC Qof Qaq Qsu QbJ Qao QBm Qaj QQ Qcw Qr6 Qj5 QUU QEN.
Import Qa5 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG Qas QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QaR QfC.
Import Qa3 Qgi.
Import Qaq ProtectedGlobal.
Import Qke QiY QN QU QQ QT QJ Qap.
Import alist.
Import panProps.
Import Qaj.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qva Qah Qke Qaq QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI QT QU Qao QN QQ Qap QaA QuP Qbd QbY QiY Qab QbU.
Import FrameIterationWork.
Import QJ Qas QjO QbI Qet QRx QCO.
Import Qam Qbs QaF QlQ QUR QtQ Qgi QbF QAk QbZ Qbb Qa6.
Import BBPc QlQ.
Import BBJump.
Import BBSwap.
Import QCO.
Import BBPc.
Import QgA Qoy QV5.
Import BBCopy.
Import Qj6 Qdu QG QpX.
Import QRT QQ ProtectedGlobal Qat.
Import Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import QT QN QU Qbd Qao QaI QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 Qas SiteTracker QiQ Qaj QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qer Qam Qcw Qkc QcF Qbs Q2i QQ3 Qcd QcK Qac Qaq QbD.
Import QtQ.
Import QQ3.
Import QPR QTG QE7 Qr6 Qzs QdY Qj6 Qke QT QN QU Qcd Qbd QaP Qao.
Import Qer QaI QaF FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qap QaA Qam QbD Qaq Qac.
Import Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb Qas SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qah Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU Qbp QbX Qa7 QK6 Qp8 QKu.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qat Qha.
Import Qiq QSz QaT QjZ QRp QRT Qbs.
Import QbY QuP.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 QqW Qws QoA Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg QbR1.
Import QRs.
Import Qeg.
Import Q73 QbRb.
Import Qada QjO Qcn.
Import Qom QaMh QCy QAm.
Import Qdu QcK Qaqp QwG.
Import QPR SiteTracker QE7 QeN Qr6 Qzs QdY.
Import Qau QbI Qke QiV QTG Qbr Qof Qac QaX Qgq QGW.
Import Q4O.
Import Qcd QyQ QbU Qbd.
Import FrameIterationWork Qer.
Import Qvv.
Import ProtectedGlobal.
Import QaF Qaj QaI QG Qah QbD Qaq QPh Qas QD2 QaP.
Import QDw Qwf Qa5 Qgi QtQ Q8C QbJ Qcw QcM Qa3 Qj5 QbF QbZ Qab QdP QlW.
Import QaR Qap QaA QfC Qqm QJ.
Import Qbb Qam QU Qao Qa6 QN QT Qnr QQ.
Import QQ Qab Q2b Qac QPh.
Import SourceAllocation.
Import QD2 Qa3.
Import QbF.
Import QUR QkI.
Import ProtectedGlobal.
Import QhC QAk Qlf QeN QQ QiQ Qaj QtQ Qom Qac QmF Qwf QbZ QaF QgM Qgi Qab QaA QrA QlQ.
Import QdY Qas QbI QjG Qcd QbD Qbb SiteTracker.
Import QaN.
Import QaN QeN Q1B.
Import QlW QjF Qao.
Import QaP Qa6 Qj5 ProtectedGlobal QU.
Import QBm MessageFields.
Import Qxp Qjt Qjd QjS QN QT QJ Qac Qaq.
Import QD2 Q2b QkI QRx Qwf.
Import Qbb QAk QbF Qng QPW.
Import Qaj Qqf QdY QrA QtQ Qbr QG Qah QQ QbF4 QbO QbU Qbd QjO QjG QbD Qcd Qa3 QaF Qap QaA Qcn Qn2 QbZ.
Import FrameIterationWork QlQ.
Import QfJ Qgi Qa5 Q8R QZ6 QbI Qas QgA QmF QV5.
Import SiteTracker Qab.
Import Qzr Qbp QbS9 Qkt QbF8 QbS4 QbS3 QgM QfE Qoy.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition Yg9V {F}(s z:state 64 F):=exists e en mid value t',Yl e=Yl(YaY s(n2w 242)) /\evaluate(Yh guestFn_op_callcode,e)=(Some(panSem.Return value),t') /\ Yl z=Yl t' /\reached(Yh guestFn_op_callcode)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t'=Yl mid.
  Theorem Yg9W {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 242)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s -> (forall e,reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yl e=Yl(YaY s(n2w 242)) ->forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yb4(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args) ->evaluate(Yz,s)=(None,t) -> (YdL s t ev rec/\Yad t ev) \/(exists z,Yg9V s z/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yix _ start s t(n2w 242)(proj1 M)Root Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 242))(strlit "op")(n2w 242)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 242))=Yi)by exact(proj1 M).
assert(Op:242=241 \/242=242 \/242=244 \/242=250)by(right;left;reflexivity).
apply(Yg9B s t ev rec(n2w 242)(fun z=>Yg9V s z)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaY s(n2w 242)) ->Yx h=Yx s/\mapped h/\YaB h ev rec/\Yad h ev/\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yey s h ev rec MGh Sx)|split;[exact(Yed s h ev MGh Bf)|]]]].
unfold Y7,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfXQ _ start _ z 242 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 242)with guestFn_op_callcode in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfww start h t' ev rec value Cs AtH Mh Fe Gap(WW h AtH En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm)].
+left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(Yey t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yed t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists h,en,mid,value,t';split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact Inner|split;[exact CallG|exact SFm]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXR _ start _ z 242 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 242)with guestFn_op_callcode in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfwx start h t' ev rec exn Cs AtH Mh Fe Gap(WW h AtH En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(Yey t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Ytn t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
  Definition Yg9X {F}(start:state 64 F):=forall s e ev rec,reached QG.entry_call start Yz s ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yl e=Yl(YaY s(n2w 242)) ->YaB s ev rec ->forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yb4(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args.
  Definition Yg9Y {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9D a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,Yg9V a z/\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y7(dec_clock x) ->YbX start y.
Theorem residuals5_of_6 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg9X start ->Yg9Y start lower ->Yg9U start lower.
Proof.
intros D start WW Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(N.eq_dec(w2n op)242)as[E242|N242].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44(fun H=>False_ind _(N242 H))P2 Arena). }
destruct(classic(exists z,Yg9V a z/\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44(fun _=>Lz)P2 Arena). }
apply(Yg52 start x y u pc Bx Run Ey P2).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yar=Some(ValWord(n2w 242)))by(rewrite Fetch,<-E242;reflexivity).
destruct(Yg9W start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Re Fe=>WW a e ev rec Site Re Fe Ex)Body)as[Ok|Bad];[exact Ok|exfalso;exact(NLz Bad)].
Qed.
  End QbSA.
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
Import Qhz Qlp Qb8 QbK Qaw QdJ QaI Qa5 FrameIterationWork.
Import Qu3 QfP QaR Qbr QLY Qkh QND QkA QRV Qtn Qcp Qcj Qas QqS Qpj Qcs QxX QhF Qhx Qef Qbn QSk QbN QaM QRm Qap QaA Qqh Qf0 Qw5 Qaj Qee Qaz QMb Qzi Qdu Qbm Qbf QcY Q21 QaJ QbD QgM QbOd QU.
Import Qoj Qhg Qnb QaH Qaa QaU QbL QaG SiteTracker QbO QY QNp QwG Qc1.
Import Qxp QUQ QPW Qgk Qag Qcl Qco Qch Qlw QhK Qak Q2N Qzj Qd3 QTU QZ QT Qea Qao Qam Qmx Qai QdD Qob Qdy Qaf QJ Qab Qcf Quq QN QG Qi7 QZU Qjh Q9Q QbMm Q0l Q6C Qb4 Qqz Qdj Qcc Qjd Qjt Qkk Qc9 Q1n Qhk QQ Qah Qac Qaq QuR Qkp Qjz Qng QjS QcP.
Import Base.
Import SourceSemantics.
Import QS0 QT QD4 QU Qan Qah Q62 Q9P Qni QaE QQ QbO Qa9 QfH Qac Qai QdH Q4M Qaf Qaq QJ QbD QY QN Qdm QG Qay Qbx Qak Q2A Qod Q94 QZ Qao Qbn QaG QdD Qzj QjS QcX QcK QcP QAl QcQ Qaj.
Import Parameters.
Import extra.
Import QS8 Q5F Qbj Qdy Qc9 QuR Q1p Q3G QZE QRI QRt QcK Qco Qxe QuA QFK QOl Qa6 Qaw.
Import QlV Qdv QZU QoZ QdH QbE7 QbB3 QbB0 QAA Qea Qjh Qyn QfH Qo0 QdX Qav Qi7 QbB2 Qai QcH Qcf Quq QcP Qb4 Qab QbO.
Import Qjd SiteTracker.
Import Q6T Q2N Q0I Qzi Qjt Qaa QjS QaG QQ Qlw Qd3 QbL QcT QaH QaW Qap Qdu QbD Qaj QdD QZn QG QJ Qaf QN QT Qaq QY QaU Qbm Qgk QUQ Qmx Qao Qag Qcl Qam Qjz QZ Q9b QnL QbQi QPW.
Import list.
Import Q8F Qgk Qgp QCq Qym QZB Q8q QbBW QbBX QbBZ Q92 QbBj QAA Qyn Qrl Qj6 Qch Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qmx Qob Qoj Qo6 QoS QjS QlV Qi7 Qjt QRm Qlu Q6T QdY Qhz QoV.
Import Qfx QtW Qcf QjJ QJS QaD Qaz.
Import Qr8 QjO QaB QL2 QL6 QqU QdI QdN QLL QyR QvS QaL Qmf QGm QrA QUx QHQ Q3o Q3v QX0.
Import Q1X QbO QfP QbEO QUB QE5.
Import QT QN QU Qcd Qa2 Qbz Qbd Qek QkM QaP Qao QaG Qll QaI FrameIterationWork QJ Qab.
Import QmE QaC Qdi Qbs QQ Qag ProtectedGlobal Qco Qae Qad QY.
Import Qds Qhj Qam Qe0 QlD Qmn QmB QdO QZ Qaa Qi0 Qfd QfK Qak QbD Qaq Qbj Qa9 QaU Qac Qh9 Qfu QeR Qmd QfX QbL QaF QnH QaA Qap Qbm Qaj Ql2 QmR Qef QkO QEH QKE QpR QCk Qur QyG QzM QaH Qd3 Qcl Qqh Qcp QDK Qcc Qbn Qtn QLv Qcn QbU Qa6 QQZ QDw Qu3 Qhv QtQ QbZ Qwf Qa3 QbF Qf0 Qea QNb QPa Qgi Qkh Qfb Qcs Qbr QG Qaf Qaw QaR Qah Qb8 Qas QLw QSa Qu5 Q5t QC1 Qj5 QLY Qa5 Qb4 Qkx QuR QWh Qcj QbR Qer QxG Q9a QxS QAi Qg3 QVO QcX QfS Qh7 Qb6 QcH QxY QbEF Qjb Qot QIV QiA QyI Q4Q Qk8 QbK QbEG QbEH QbEI QTQ QbEJ QbEM QLQ QuZ QwR QlQ Q2d QRn QbI Qp3 QaJ QbQC Qnh QuE Q3M QXG QAD Qpm Qtq QbQR Q5S QdE QbQj Qc9 Qai Ql0 QX3 QEr.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qua Qss QC5 Qu3 QcH QfP QAi QlV Qdy Q3G QbQH QbQI Qb4 QbQJ Qtx Qkh Qkx QbQG QfZ Qg1 Qg4 Qmo Qhf Qpc QdL Qb2 Qb6 QbQk Qdv Qm7 Qrt.
Import Q1p Qfx Q0l Q1X QZE QcK Qc9 QG QQ QT QN QJ Qaa Qaw Qah QU QZ QY Qab QdD Qqz Qhk QOl QFK Qx4 Qxe Qw6 Q0o Q93 QNA QEj QNo Qaq QTl Qne Ql0 QXG QuR QE5 Qai Qdj Qco Qaf QuA QRt QRI Qag Qcl QX3 QEr.
Import QaG Qaj Q8S Qnh QgD Qam FrameIterationWork QbU Qer QaF Qcn QlQ Qgi QbZ QaI Qap QaA Qao Qea Qas Qbd.
Import QmI QCO QdE.
Import Relations.
Import Qrf QSY Qbr QCO Qai QcH QaJ Qcs Qp3 Qa5 FrameIterationWork QU QaG Qaa Qbv Qh7 Qer Qa3 QY Qac Q3M QZ QaR Qb8 QbK QmI Qyb Qx9 QaI.
Import Qtq QIV QC1 Qb4 QfP QC5 QB8 Qu5 QbR.
Import panSem.
Import QQL Qbv Qu5 QB8 QbF Qas Qpj QcP Qef Qtn Qao Qaa QZ Qa3 QaH Qab QNb Qcp.
Import lemmas.
Import QT QN QU Qkj Qub QQ QME QJz QaZ QaY Qlv QtD QdP.
Import asm.
Import QPv QpB QeH QBX Qm3 Qnq QpG Qbq Qp5 Qbu QoO Qmb QbQ Qap QaA Qbe Qa1 Qax QeQ Qam QaH QaM Qa6 QlW QsH.
Import QiN QZ Qaa QjM Qas QhP QjF QaO QfC.
Import alignment.
Import Qr6 Qcl QEN Qjk Qsu Qco QuV Qcw.
Import QP5 QSl Qef QkD Qe8 QaG Qds.
Import QK4 QYf QEH Q9m QW8 QqU QgB Qh7 FrameIterationWork Qcn.
Import Qye QdQ Qfd QcE QfK QeR Qbm QaB Qbc Qql QFR QSd QT8 QA9 Qzs Quz Q9K QrP QTh Qbz Ql8 Q7x QbA6 QR9 QbA4 QVa QSB QC0 QTA QbA5 QCh QBl Qus QdY QWn Qn2 QUV QbAB Qi0 Q7o.
Import QKU QrA Qai Qap QaA QT QN Qqy QgT Qam QaY QU QQ QZ QiN Qc2 Qao Qa3 QzO QEY QnV QkN QaM QaH Qa6 QaZ QaO Qpa Qsp QmO Qa1 Qaz QeQ QBY Qld QsO Qcz QcY QE9 Ql5 Qbn Qa4 Qba Qax QeC QcW Qfv Qlm Qak Quc Qvz QFZ QGl Qaf Qac QY Qas Qbv Qcq Qib Qah Qaa QgE Qjm QbL Qox QG QbK QJ QFy QqG QuB QHW QGT QFI Qae Qcc.
Import Qa2 Qc1 QpT Qk6 Qcp Qbi Qbj QzY QFS QGL QdI Qi5 Qb1 Qjq QGK Qag ProtectedGlobal Qau Qa7 Qgg QcI.
Import QJL QdN QEA QKF Qhg QLb Qee QnD QK0 Qmf QzT Qab Qaj QK1 QjG QfE QEO Qqr QlC QaN Qbp Qkm QIs Qcd Qp0 QHk Qaq QbD QCE QF0 QLk QIk QQH QiP Q4W.
Import QR3 QC1 QbI QcM QXG Qbr QlQ Qkx QIV Qhv.
Import finite_map alist.
Import QN QT QJ Qaf QU Qyt QaO QbH QrP Qd6 QO6 Qci QO2 QG QsY QzX QPC Qof Qaq Qsu Qli QbJ QPu QaB QZ Qep Qao Qya Qak QBm Qhg Qaj QbK QQ QGv QRH QbL Qcw Qr6 Qc1 Qbz Qco QuV QFl QgZ Qj5 QUU Qjk QEN.
Import QdJ Qbo QY Qa5 FrameIterationWork QtV.
Import QnE Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG Qas Q2f Qpq QmT QjR QuM Qsl Qjf QbX QHc QAN Q4c QtU Qs7 Qe7 Qe9 Qs3 Qje QjX Q5m QTI QT6 QpM Qgl Q51 Qkw Q5J Q6o QSX QVC Qak QbQ QZd Q7g QW6 Qoa.
Import Qa5 FrameIterationWork Qvv QyQ QZ Qbe QaR QfC.
Import QAX Qh7 Qa3 QfQ Qhh Qyb QRz QbR Qb5 Qpt QtH Qmz QFH QnE Q6x Qb4 Qgi QX3 Qnc.
Import Qaq Qaf Qcg QlT Qvn QaEv Qk5 Qdj QvB ProtectedGlobal Qqq QcP Qmw QAP Qlu Qav.
Import Qbz QY QaJ QYq Qke QiY QdX Q8h Qad Qax QN QU Qes QpC Qa1 QjM Qbw Qdd Qbq QQ QT Qfz QaB Qnt Qgt Qlx QoH QjU QJ Qo3 Qiz Qpo Qnz Qmu QmA Qdf Qap Qbu Qi2 Qaz QeC Qep QhO QoK.
Import alist.
Import panProps.
Import Ql4 Qqj QoY Qgn QcZ Qo1 Qsv Qsr QfW Qlx QdB Qc8 QmY Qaj Qi8.
Import Qf1 Qrs Qrk QpA Qpw QsK QsU Qt6 QsZ Qs4 Qsh Qs1 Qk7 QtK.
Import QrC ProtectedGlobal QnC QfY Qa2.
Import Qs0 Qrg QkS Qoz Qqw QsE QqX QaN Qn1 QqT QuN Qrm QuF Qu9 Qva Qvh Qt1 Qqd Qbo Qan QlJ Qcm Qlq QoP QcS Qah Qaw QbH QmK QmV Qke Qaq Qci Qcg QgF Qvn QlT QsY QBE Qsu QkP Qbw QvB Qag Qvw Qy8 QAP Qmw QaJ QfT Qa5 QBf QAr QbG QBF QCt QCR QjF QbJ Qep Qwa QrT QaO Qc1 QlR QlW QxK QeQ Qkl QBS Qfu Qwn.
Import MessageFields QjM.
Import QQ9 QmX QGW Qys.
Import QYR Qaf Qav QbN QIH QaV QJd QG QdT Qb2 Qbg QPM Qdj QaI QXw Qc7 QwB QT Qax QU Qaa Qaz Qao QaB QN QQ QdA QaH QaM Qap QaA Qhc Qa1 QaK QZ Qos Qe0 Qy2 Qy5 QuP Qc2 QgP Qbd Qej Qlg QbY QoB QaeJ Q1u QiY QpO QcE QcX Qab QbU Qrh QaZ.
Import FrameIterationWork QnE.
Import QJ QY QbB Qbc Qyy Qai QaW Qas Qnc Q5P Qcj Qcs QjO QHQ Qkx QU6 QUS QOr QLH QyS Qlk QWk QRn QbI QkT QGg QFO QSY Qet Qbv Qcq QRx QvN QlN Qus QM4 QbQl QuZ QLQ QEr QXG QE5 QCO QX3.
Import QbQm Qr8 Qk8 Qcp Q9M Q9N Qad Qae QfK QQC QwR Q9Y QUx Qam QYL Qt8 Qb4O Qb4P QgD QaQ Qb9 QeK Qxw Qbs QrL QaF QlQ QEy QvS QbD7 QUR Qd5 QtQ Qhv Qgi QfI Qru QbF QAk Qfb QbZ QlS QpR QMI QMP QMj QOY Quk Qd6 Qbb QOz Qa6 Qn3 QaY Qfr Q0A Q2y Q2L Qad5 QTJ QCk.
Import BBPc QCI QCk QvS QlQ.
Import QUB QEr Qcj Qcs.
Import Qpy QbQn QwR.
Import BBJump QbQo QEy.
Import BBSwap QbQp.
Import QpH QbQq QCO QgD QpJ QbQr.
Import QpK BBPc.
Import Qpf QbQs QgA Qoy QbQt QbQu QbQv QXH QkT QE5 QGg Qcq QV5.
Import BBCopy Qm8.
Import QdH QdL QeP Qf2 Qyv QSm Qcl QzX Qj6 QqR QfK QQN Q77 Qdu QG QfU QpX.
Import QAx QSU QRT QIo QyY QbL Qaf QQ QrL Qds QaE Qm4 ProtectedGlobal QaC Qat QaK.
Import QRD Qb5f Q9O QSq Qib Q0s Q53 Qbv Q9u Qb5g Qb5h QCh QQp Qc8 QaN QbDn Qch Q6U Q80 Qr6 Qjk QaO Q6a QCz.
Import QT QN QU Qbd Qek QkM Qao Qaa QZ QaG Qll QaI QaF FrameIterationWork QJ Qab.
Import QwZ QgT QlD QmR QmE Qa2 QkO Qmd Qs8 QcP QwV RunInvCont Qqn Qw7 QiP Qwb.
Import SiteEm Qu8 QvF QiY QlT Qmw QoB Qav QdX QvY PlacedSites Ql1 Qro HandlerFam3 Qul QvQ QuU CoreSites2 QvA QvV Qug Qq7 QgP QvE QvD QfH Qas Qax Qbw QcT QbE SiteTracker QvW Qrf Qqu Qvl Qjo Qe0 Qh9 Qbf QvP QvM QiQ Qvo Qak Qaj QuG QjF Qfu Qu6 QvT Qc2 Qbn Qn5 Qa6 QeN Qqp QqW Qj9 Qws QvJ Qf7 QeT QaY QaP Qq8 Qwe QoA Qhc Qbb Qv7 QvK QvX Qo0 CoreSites3 QaD Quj Qbz Qex Qvj.
Import QJ3 QdQ QyR QqU QY QgB Ql3 QaZ Qge Qer QNM Qn6 QyG Qam Q8i Qur Qag Qfv Qa1 Qcw QaU Qyy Qkc QcF QjV QaQ Qbs Qae Qad QaW QbK Q9Z Q7S Q2i QQ3 Qcd Qco Qi0 Qpx Qnw QcK QOW Q6K Q9k QS6 Qps Qac Qaq QbD Qbm QkA Qbj.
Import QQp Q90 QbRF Q8d Q7Y QCh QdH Q91 Q8j Q9g Qhv QOW QfU QSm QtQ.
Import QbRG QR0 QvR QQ3 QzX QAJ.
Import QPR QTG QE7 QEQ Qr6 Qjk Quz Qzs Ql8 QA9 QC0 QsH Qcp QrP Qc8 QdY Qrn QcY Qbq QSg Q4i Qto Qj6 QId QoF Qke Qav Qfm Qcr QaS QLf Qbt Qco QT QN QU Qcd Qa2 Qbz Qbd Qek QkM QaP Qq8 Qao.
Import Qaa QZ QaG Qll Qer QaI QaF FrameIterationWork QJ Qab QmE QaC.
Import Qdi Qbs QQ Qag ProtectedGlobal Qae Qad QY Qds QnH QfX QbL.
Import Qhj Qap QaA Qam Qe0 QlD QaU Qmn QmB QdO Qi0 Qfd QfK Qak QbD Qaq Qbj Qa9 Qac Qh9 Qfu Qaf.
Import QeR Qmd Qbm Qaj Ql2 QmR Qef QkO Qbf Ql1 Qul PlacedSites.
Import QwZ QuU QvE QgT Qs8 QcP Qa6 Qc2 Qbn QwV RunInvCont QvD.
Import QfH Qqn SiteEm QvM QvP QvT Qw7 QiP QiQ.
Import Qvo Qwb Qo0 Qu8 QvX QvF QiY QlT Qmw QoB QdX QvY.
Import Qro HandlerFam3 QvQ CoreSites2 QvA QvV Qpx Qug Qq7 Qn5 CoreSites3.
Import Quj Qhc Qbb QgP Qv7 Qas Qax Qbw QvK QcT QbE SiteTracker.
Import QvW Qrf Qqu Qvl Qjo QuG QjF Qu6 QeN Qqp QqW Qj9 Qws QvJ Qf7 QeT QaY Qwe QoA Qa1 QaD Qex Qvj Qnw QCg QCl QqR QHR QEp QbT QHL Qd4 Qc4 QbH QG Qdn Qcg Qfa QKX QGi QKw QKO QAf QdR QKR QLe QCS QBp QC4 Qhl Qdo QEk QfW Qgs Qb7 Qkb QGH QFN QF1 QGf QB9 Qx4 Qbc QwU Qyk QfF Qan QaV Qah QaJ QcB Qa8 Qyp Qbo Qvw Qw6 QbK Qcm QdK Qjs Qeg Qt3 Qd1 Qvr Qf6 QC3 QnG QcR QF4 QeZ QG9 Qai Qut Qk5 Qgq QdF Qgu QGS Qof QbG QGk Qf2 QfB QbN QhK QaL Qhm QAU QzW QF8 Qdl Qm2 QKz QIc QKG QuV Qaz QwE QCG QFY QiT QGN QG1 QKo QbJ Qep QdA Qfr QcE Qwa QrT QaO Qc1 Qsh QlR Qhg Qcc Qne Qea Qcl QDB QyW QB4 QwG QCb QGz Qpj Qvn QvB QDv QHB QGA QHX QgE QGM Qcq Qys.
Import QDU QCH QHC QJm Qkq QJM LowCells QJ5 QJ6 QJn QJu Qjq.
Import Qbv QIS QKj QIz QjL QDE QKt Qaw Qdt Qe6 QK7 QKY QKe QJ9 Qqk QoN QBZ QLd QLc Qc0 Qfq QbC Qck QcJ Qat Qay Qgf Qbl Qfn QkW QaW QhD QKk QHY QcQ Qxa QeJ Qie Qce Qbg Qbx QuJ QtZ QDF QEz Qwl Qte QGs QH2 QeW QvZ QvU Qeo Qeh Qdr Qju QfN QDu Qez QFV QjH Qxv QE0 QpQ QbA Qar Qj8 Qa0 Qbk QaT Qbh QFo QyL QFb Qau QaK Qct QK5 QhB Qf8 Qig Qh4 QaN QcA QgV Qby Qdk Qgj QgK QaX Qa4 QcS Qe2 Qca QeE Qd9 Qfl Qc5 QeM Qdp Qdh QcG Qgo Qff Qgh QgL Qec QgX Qdb QeS Qij Qhp Qic QhY Qhe Qis QgU Qit Qh1 Qiv Qio Qh5 Qiw Qil QhG QhJ Qfh QgJ QiB QiC Qip Qix QiI QiE QiF Qg7 Qgb QiJ QiD QcV Qia Qel QiL Qiy Qid QhV QhW Qbp Qcz QeA QiO QbX Qiu Qhw Qi3 Qb2 QiU Qev QhZ QiZ Qik Qi1 Qi4 QiR Qfs Qf3 QcD QiM QdT Qdz QeO Qgd QfG QeV QgY QaE QbM QdC Qd0 Qa7 QgQ Qi9 Qg0 Qho Qde QlI QgF Qci Qd6 Qg5 Qhu QlB QhN Qm0 QdV Qw3 QbB QK6 Qp8 QKu QyB Qhq.
Import words alignment.
Import QK3 QLy QLN QLs QMB QNe QLW QMJ QFq QML QNf QMM QNq QnJ QNG Qx3 QMK QNd QNj Qnb QMv QMu QNc Qjm QjZ QhC Qbq Qk6 Qcj QLr Qes QpC QjM Qdd Qfz QaB Qnt Qgt Qlx QoH QjU Qo3 Qiz Qpo Qnz Qmu QmA Qdf Qbu Qi2 QeC QhO QoK Ql4 Qqj QoY QaM Qgn QcZ Qo1 QaH Qsv Qsr QaZ QdB Qc8 QpA QmY Qi8 Qf1 Qrs Qrk Qpw QsK QsU Qt6 QsZ Qs4 Qs1 Qk7 QtK QrC QnC QfY Qs0 Qrg QkS Qoz Qqw QsE QqX Qn1 QqT QuN Qrm QuF Qu9 Qva Qvh Qt1 Qqd QlJ Qlq QoP QmK QmV QsY QBE Qsu QkP Qy8 QAP QfT Qa5 QBf QAr QBF QCt QCR QLD QLJ QBm QLU Qlm QLM QMk QNk Qkz QjJ QMR QNE Qj5 Qcf QdJ Qc7 Qhx QfQ Qdc QcW QnK Qa3 Qgm QhP Qph QqY Qre Qkl Qdx QnP QlM Qga QtS Qr9 QCM Qsa Qr3 Qtv QjD Qx5 Qwo Qyt QeP Qfv Qxh Qt2 QN5 QNZ QM6 QCm QCa QNr QNF Qrl QMl QLO QtD QNs QuT Qlh Qei QBH Qr0 QrD QN6 Qtb.
Import Parameters SourceSemantics.
Import option.
Import QMS QxJ QMe Qch QLj QK9 QKD QJT QDt QKV Qw4 Qrd Qba QIM QED QEh QK8 QcY QBx QMQ Qe3 QpB QA4 QkF QE6 QJK QMt QM1 Qxj QzG QAp QHy QLK Qe2 Qel QuT Qa8 Qlh Qtb QN7 Qj3 QhS Qms Qhi QmZ QnT QnU QkC QgH Qdg QdG Qem Qj0 Qhn QjW QiS Qgx QnR Qjc Qnm QnW Qft Qh8 QlP Qnk QnZ Qn0 Qnl Qf9 Qg9 QdZ QeL QoE QeU Qme QhR QkY Qnu Qou QmP Qk2 QmD QkE Qjj Qp2 Qr1 Qpi Qn8 QyK QnF Qyw Qmp QuO Qfw QDY QxC QGe QGq QGr QGx QF3 QF5 QOd QvG QAq QcV QAV QAe Qzu QxA QJf QOo.
Import QN0 Qtc Qqq QtR Qom QNH LinRel QGO QDZ QGt QHS LinDom.
Import QHm QJH QNt QOB QEg QAA QLl Qrl.
Import ZArith.
Import QAw Qgp Qym QIe QIf QEL QJg QKl QKP Qp6 Qyn QFL.
Import QdH Quk QyF QDC QMC QLF RmdEffect ShaEffect.
Import QOC QOp QMG Qtb QvG QAq QcV Qx3 QEX QIt QH8 Qrx QMz QNR QtB QEG QxT QIA QuK Qvb QIi QIB QNg QLa QM3 QIm QNS QM2 QNT QJa QOf QLT Qyv QKA QOe QCq QNY QNi QOD Qw8 QCz QOx QOE QMU QON QHq QOU Qy1 QOF.
Import QxJ Qj6 QqR Qj9 QcT SiteTracker Qex Qkq.
Import QdG Qse Qv6 QoR QpY Qem Qae QaK Qn4 Qej QeU QeL QZ Qeg Qt3 Qa2 Qav Qbz QdX.
Import Classical.
Import QDQ Qkz.
Import Qcm QrD QvH QHr QOO Qbk QJ8 QI6 QDr Qb1 Qbt QLG Qa9 Qbx QaE QN8 QDO QIv QN9 QHD QEa QxZ Qwy QCA Qxm.
Import Qww QEI Qm6 FirstDirectRows Qy1 Qat Qha.
Import QRl QM5 QQY QLV QdM QOM QOA QO1 QjI QMT QAH QHu QaC QbS QcJ QbC Qbi QaQ Qcv QPQ QN4 Qbl Qfw QaL QkQ QIU QKW QG3 QeB Qa8 QEc QQo QAt QGh QQT QDD QLE QCj QqV QQw QKv QRS Qbh Qfj QkU QJU QPg QJe QL3 QtC.
Import QQD QRN QbA QR8 QSn QPH QOn QMA QDl QL8 QRB QSy QL1 QR5 Qon QQU Qiq QrE QR6 QSz QLx QwT QSc QoL QrK QS9 QSC QSr QSp Qxr QeE QaT Qc5 Qa0 QxC QTc QDz QOV Quw Qey QTn QFJ QIl QGE QTo QjZ QRp Qm4 QAx QSU Q7W QUM QRT QfK QQN Qbs Qi0 QmB Q6s Qmn QIo.
Import QmX QbY Q9l Qpa QAz QxM Q8p QuP Qakw Qlg QaDB.
Import Q5C QUk QbEi QbRJ QqN.
Import SiteEm Qu8 QvF QiY QvY PlacedSites Ql1 HandlerFam3 Qul QvQ QuU CoreSites2 QvA QvV Qpx Qug Qq7 QgP QvE QvD QfH QbE QvW Qrf Qqu Qvl Qjo Qe0 Qh9 Qbf QvP QvM QiQ Qvo QuG QjF Qfu Qu6 QvT Qn5 Qqp QqW Qj9 Qws QvJ Qf7 QeT Qq8 Qwe QoA Qhc Qv7 QvK QvX Qo0 CoreSites3 QaD Quj Qvj Qnw QCg QCl QcT Qro QqR Qj6 QAw QFq QuT Qgp.
Import Qym QIe QxJ QDZ QGt QHS LinDom LinRel QGO QfB QDt QIf.
Import QbRI QEg QRD QbR1.
Import QbRK QbRL QbRM QbRN QbR4 QbRO QbRP QAJ QbRQ QbRR QHU Qbw QbRS QbRU QRs QbRV QbRH QcB QaV Qp3 QSS QTb QDR.
Import QeP Qf2 Qeg.
Import Qvw.
Import Q73 QSw Qbj QQq QJj Q6m Q60 QbMk QbKp QbRW QbRY QbRZ QbRb Q4i Qsi Qor QoI QRz QaJw.
Import Qada QbB QjO Qcn Qr8 QBl.
Import QQ2 Ql3 QJ3 Q09 Qom Qus QzU QlN QDL QaMh QbRc QPZ QWP Qub Qch QCy QAm QzO Qw8 QaY QZl QaW.
Import QlT Qmw QoB QdX Qan QLY Qdu Qage Qbm QcK Qaqp QwG QgB Qaqr Qadg Qadf Qyv QNM Qa9A Qkd.
Import Qx2 QZo QdO QgT QYD QMF QIj QDG Qqy QSN QNN Qxj QzG.
Import QPR Qto QSg QR0 SiteTracker QE7 QeN QEQ Qex Qr6 Qjk Qye Quz Qzs Ql8 QA9 QC0 QsH QeR QrP Qc8 QdY.
Import Qi5 QCh Q9E QFj QTA QPw QcI Qau Qmk QuH QyL QJ7 QbI QRk Qci Qke Qav Qlq QfT QcS Qbo QiV QTG QWv QbS1 Qxy QbS2 Qb6 Qai Qxs QAi QfP QcH QY Qbr Qgc Qmt QdQ Qly QyR QqU QdR Qby QbG Qof Qac QaX QaJ QFl QaG QGv QaKC QkP QyT QXp Qgq QqS Qhz Qlp Qli QLu Qi7 Qqh Qve Qkx Qef Q0E Ql5 QTx QGW QgE.
Import Q3f Qpj.
Import Q4O Q2w QSR Q4u QRK Q48 Q3C Qbq Q0W Q0G.
Import QEC Qcd QyQ Qwc QBk QbU Qbd.
Import QKc Qx9 FrameIterationWork Qer QfQ.
Import Qvv Qc2 QEV QEW QIr QJA Qhh QAX Qh7.
Import Qa2 ProtectedGlobal QcX QJt QI7 QfS.
Import Qhj Qd3 QbR QJ2 QLB QCd QzL QdD QfX QaF Qaj Qw5 QtV QaI Qcf QdJ Qba Qaf QG Qah Qag Qcl Qbz Qco QbD Qaq QaU Qb4 Qzi Quq Qc7 QFH QnE Qjh Q2l QQP QiN Qcc QbL QbK Q4d QOg QPh Q4X QVU QpZ Q5w Qas QaS Q1i Q5k QH4 QD2 QCC Q2c Qbv Q5B Q3E Q0O QNp QWI QGI QBW QPp QaP Qf4 Qwk Q3F QgR.
Import QdI QTK QU8 QnD QdN QzM QX1 QYg QVd QYo QU9 QC5 QDw Qwf QiA Qjb Qot Qea QDK Qa5 Qru Qgi QtQ QwH QcP Qu5 QB8 Q8C QbJ Qak Qcw Qge Qs2 Qjy QhA QgZ Qcs Qb8 Qcq Qu3 Qbn QcM QZ5 Q07 QC1 Qhv Qa3 Qj5 QbF Qtn Qcp QbZ QA7 Qpf Qaw QvR QoX Qep QdA Qab Qax QeH Qib QaO QrI QdP QcE QVn QxK QlW QVN QhI.
Import QXR QKp Qbu QaR Qap QaA QfC Qqm QJ QWl.
Import Qc1 Q9T QaBN QkE Qbc Qae QaCb Qad Qej Qn4 QbA3 QhT Qbb QaH QaM Qam QU Qaz Qao Qd8 Qk1 QaK Qar QZ QDs Qa6 Qaa Qr7 Qa1 QaB QN QT QFQ Qnr QQ QbA1 QhR QeU Qrw QoR QaDg QpY Qem QaZ QaN2.
Import QaDh QSu QaCC QaAU QXj Qayq Qb9r Qayr QyN QBn Qb9w QB7 Qbc QQA Qem QQ QeL QaC4 QaBr QQd QNL QAh QSJ Qab QbA2 QUO QrI QxM QbA0 Q7P Q2b QnF QaS Qb9s Qdg QDs QbA3 QDi QlP QT7 Qac QOg QCC QPh.
Import SourceAllocation.
Import QD2 QbAQ Q37 QbAT QbAU Q7P QbAf Qjc QDs QbR Qa3.
Import QLw QSN QrL Qds Qmd QzM QpT Ql2 QnD QaeP QU9 QC5 QVd QTM QgR QbF Qwk Qar Qmn QDG QadJ QIj QaS Qae QGI QOh QdO Qcp Qef Qtn QgT QmB Qs8 QaU Qe0 QlD QaG.
Import QbAh QlS Q2D QaQ Qbk Qa0 QaC Qbh QaL Qey Qbi QUR QkI QH4.
Import QbDW ProtectedGlobal QbDX QbDV QbDj QbDk.
Import QhC QX2 Qd5 QAk QU4 Qru QfI QbDi QbDZ QKH QDn Qad Qbw Qax Qlf QeN QQ QbDh QbDY QbAt Qaz QiQ Qp6 Qbm Qaj Qhv QtQ Qfb QFO Qom Qaa Qac QY QHV QmF Q1j Qwf QbZ QbDm QaF QgM QpS QfX Qf0 Q2m Qgi Qd3 Qab Qxw QeK QaA QbDr QbDv QbDx Q6L Qld QBY Qbv Qu3 QbDw QaH QHU Qa60 Qa2 Qbn Qcq QfK QrA QbDu Quz Qsp Q4E QOi Qbj QlQ QaD.
Import QAF QdY Qas QbI QBu QjG QlC Qqn QgP QkW Qbf QfH QlN QzK Qir Qcd Qfd QbD QaM Qbb Qhc QqN QiP SiteTracker.
Import QbDy QGa QaN Qqr.
Import QbDz.
Import QbE0 QkV QbE1.
Import QOi QbHt QbCx QwR QadU.
Import QadK QoV QUx QGm Qak Qyy Qek.
Import Qeu QBu QaN QfH QeN QaKx Q1B Qa7W.
Import QNN QlW QjF QMF QaM QdI Qad4 Qql QkD Q6L QHU Quz Qa60 Qcc Qkk QbE3 Qaid QEA QdN Qe8 Qb4U Qds QbDo QbE5 Qjq QJ4 Qqr QMp Qadj QGI QH4 Qao Qps.
Import QRV QZ5 QFl.
Import QRm Ql0 Qlu QcP QoB QlT Qav Qmw QRk Qbm Qcf QdX QbBU QbBT QRH Qhg.
Import Qlw.
Import QpT Qjm QgE Qk6 Qot Qa2 QaP Qa6 QbL Qj5 QDK Qea Ql2 ProtectedGlobal QaH QU Qcq.
Import Qee QAI QB4 QdA QlR Qa1 Qaa Qjb QTU Qaz QyW.
Import QsO QmO QaY QBm QGv Qya MessageFields.
Import QbE6 Qxp Qjt Qnb Qwk QbBw Qjd QbE8 QjS QdD QaU QN QT QJ Qag Qcl Qac Qaq QbBx QuH QEO Qld Ql5 QaG.
Import QDs Q37 QCC QD2 Q2b QXj Qem QaK Qad QkI QbAj QRx QLw QbAh QOh Qef QdO QU4 QbAk QarC QEy QfX Qhj Qf0 Qd3 Qar4 QLv QzM Qtn Qwf Qu3 Qbv.
Import Qbb QTM QaS Qae Q2m Qfb Qh3 QfI QAk QgR QlS Qar QX2 QbF QbE9 QbF3 Qng QPW Qjz QkA.
Import QcE QaD QbK Qba Qbj QTF QlN Qus QzU Qa9L Qaj Qbf QBO Qnw Qcz QjN QDn QbDx Qqf QbDw Qpa QdY QrA QaZ QtQ Qbr Qai QG QY Qah QQ QeK QpS QbF4 QsP QbDy QbF2 Q3U QbO QaJ QCZ QbU Qbd Qr8 QjO QaB QbF6 QDV QSL QCi Q35 QjG QlC QbD Qcd QB8 Qa3 QbR QaF Qap QaA Qb8 Q4P Qbn Qh7 Qcp Qc1 Qcn Qn2 Qb1 QJ7 QXV Qkx Q07 QK4 QbZ Qru.
Import QCI Qhv QIV FrameIterationWork Qd5 QlQ.
Import QfJ QuZ QU6 QC1 QbE2 Qgi QbEA QUt QOr Qlk Qa5 QbED Q8R QyS QaQ QnA QLH Q9v QZ6 QbEE QUS Qay QmL QWk QEr QbI Qas Qcj QmS QGg QE5 Qir QgA QmF QV5 Qoe QbF1 Qoc QXH.
Import QbDk QbDj QbDX QbDV SiteTracker Qab.
Import Qzr Qbp QbSA QbO3 QGP QbS9 Qkt QbF8 QbS4 QbS3 QgM QbF5 QfE Qoy QoX.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition Yg9Z {F}(s z:state 64 F):=exists e en mid value t',Yl e=Yl(YaY s(n2w 241)) /\evaluate(Yh guestFn_op_call,e)=(Some(panSem.Return value),t') /\ Yl z=Yl t' /\reached(Yh guestFn_op_call)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t'=Yl mid.
  Theorem Yg9a {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 241)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s -> (forall e,reached QG.entry_call start(Yh guestFn_op_call)e ->Yl e=Yl(YaY s(n2w 241)) ->forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yb4(Yh guestFn_op_call))e(rjbL e ev rec)site f args) ->evaluate(Yz,s)=(None,t) -> (YdL s t ev rec/\Yad t ev) \/(exists z,Yg9Z s z/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yix _ start s t(n2w 241)(proj1 M)Root Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 241))(strlit "op")(n2w 241)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 241))=Yi)by exact(proj1 M).
assert(Op:241=241 \/241=242 \/241=244 \/241=250)by(left;reflexivity).
apply(Yg9B s t ev rec(n2w 241)(fun z=>Yg9Z s z)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaY s(n2w 241)) ->Yx h=Yx s/\mapped h/\YaB h ev rec/\Yad h ev/\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yey s h ev rec MGh Sx)|split;[exact(Yed s h ev MGh Bf)|]]]].
unfold Y7,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfXQ _ start _ z 241 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 241)with guestFn_op_call in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfx7 start h t' ev rec value Cs AtH Mh Fe Gap(WW h AtH En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm)].
+left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(Yey t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yed t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists h,en,mid,value,t';split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact Inner|split;[exact CallG|exact SFm]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXR _ start _ z 241 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 241)with guestFn_op_call in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfx8 start h t' ev rec exn Cs AtH Mh Fe Gap(WW h AtH En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(Yey t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Ytn t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
  Definition Yg9b {F}(start:state 64 F):=forall s e ev rec,reached QG.entry_call start Yz s ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yl e=Yl(YaY s(n2w 241)) ->YaB s ev rec ->forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yb4(Yh guestFn_op_call))e(rjbL e ev rec)site f args.
  Definition Yg9c {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9D a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,Yg9V a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,Yg9Z a z/\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y7(dec_clock x) ->YbX start y.
Theorem residuals6_of_7 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg9b start ->Yg9c start lower ->Yg9Y start lower.
Proof.
intros D start WW Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(N.eq_dec(w2n op)241)as[E241|N241].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun H=>False_ind _(N241 H))P2 Arena). }
destruct(classic(exists z,Yg9Z a z/\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun _=>Lz)P2 Arena). }
apply(Yg52 start x y u pc Bx Run Ey P2).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yar=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
destruct(Yg9a start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Re Fe=>WW a e ev rec Site Re Fe Ex)Body)as[Ok|Bad];[exact Ok|exfalso;exact(NLz Bad)].
Qed.
  End BBCall.
Module QbSB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab QdP.
Import asm.
Import QlW QQ QaR QfC Qqm QJ.
Import alignment.
Import Qbb QU Qao Qa6 Qaa QN QT Qnr QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q2b Qac QPh.
Import SourceAllocation.
Import QD2 QbF Qa3 QbZ.
Import QT QN QU Qcd Qbd QaP Qao Qaa Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs Qak Qaq QDw Qa3.
Import QbF QUR QkI.
Import ProtectedGlobal QAF.
Import QhC Qas QAk.
Import Qcd Qlf QeN Qbf QbD QQ QBu QiQ SiteTracker Qbm Qaj QOi Qgi QtQ Qom.
Import Qaa QbI Qfd Qac QY QmF Qwf QbZ.
Import SourceSemantics.
Import Qgi Qab Qbv Qcq QrA QOi.
Import QAF Qas QbI QBu QjG Qqn QgP QkW Qbf QfH QlN Qcd Qfd QbD Qbb SiteTracker.
Import QGa QaN.
Import QnV Qbp.
Import QOi QBu QaN QfH QeN Q1B.
Import QlW QjF Qau Qa7.
Import QDw QPa Qkh Qbr QaR.
Import QaP Qa6 Qcq.
Import Qaa.
Import MessageFields.
Import QbO Qxp Qjt Qjd QjS Qac QEO.
Import QD2 Q2b QkI QRx Qwf Qbv QtQ Qbb QbZ Qgi QAk QbF Qng QPW QjG QbD Qas.
Import QTF QlN Qbf Qcz QjN Qqf QrA.
Import QN QT QJ QU QO2 QG QPC Qof Qaq Qsu QbJ Qak QBm QQ Qcw Qr6 QUU QY Qa5 Qab.
Import Qj5.
Import FrameIterationWork Qbd.
Import Qbm Qa9F Qa3 Qcd Qao QEN.
Import ProtectedGlobal Qa3D Qaj.
Import QbF4 QsP QDV QSL Qkt QbI.
Import Base.
Import Qbp QT QaN QbY QSX QN QJ.
Import QDV Q4F.
Import Qkt QrA QkL Qyq QbFA QWZ QSL Qgi Qas Qa3 QtQ Qbr QG QY QQ.
Import SourceSemantics Parameters.
Import QbF4 QsP QbO QDV QSL Qak QU QJ QT QN QQ Qbd QY QjG QbD Qcd Qa3 Qn2 QbZ.
Import FrameIterationWork.
Import QfJ Qgi Qa5 Q8R QZ6 QbI Qas QgA QmF QV5.
Import SiteTracker Qab.
Import Qbp QkL QWZ QbFA Q4F Qtp QbFC.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem Yg9d {F}(start e y o:state 64 F)ev rec r:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create2)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yjy(Yh guestFn_op_create2))e(rjbL o ev rec)site f args) -> (forall site f args,YfXl f=true ->YN site f args ->YcQ(before_mark Yjy(Yh guestFn_op_create2))e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->evaluate(before_mark Yjy(Yh guestFn_op_create2),e)=(r,y) ->YaZ r ->rjbL o ev rec y.
Proof.
intros Cs Root M Fe Gap Writers Fresh Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yjs Ynx(effect_function YfXm 5)(before_mark Yjy(Yh guestFn_op_create2))=true)by exact create2_prefix_checked.
refine(YBq _ e Q T _(YpQ _ _ Q T YfXm _ M 5)M Ynx _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold YfXm in B;rewrite !orb_true_iff in B;destruct B as[[B|Cr]|Cw].
3:exact(Fresh site f args Cw Here x p ls rt r0 z At Ix Enter Body Fl).
2:{ assert(Ar:arithmetic_reader 5 f=true)by(unfold YfXa in Cr;rewrite !orb_true_iff in Cr;destruct Cr as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity).
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl). }
unfold cc_bnd,Ytc in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIG in Rd;apply YmZ in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkR _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywg _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSj(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybs _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysq x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(YkR _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywg _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YnQ 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxb(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgZ Yjy _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YGx start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
+apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Ga;subst f.
assert(Wg:(Ydx Yic(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account"))=true)by(rewrite Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(Yfwk x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
  Theorem Yg9e {F}(start e t:state 64 F)ev rec ret:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create2)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yjy(Yh guestFn_op_create2))e(rjbL e ev rec)site f args) -> (forall site f args,YfXl f=true ->YN site f args ->YcQ(before_mark Yjy(Yh guestFn_op_create2))e(rjbL e ev rec)site f args) -> (forall en,reached(Yh guestFn_op_create2)e YbT en ->YfxK e ev rec en) ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(Yh guestFn_op_create2,e)=(Some(panSem.Return ret),t) ->qbb e ev rec t \/ (exists u2 last2,reached(Yh guestFn_op_create2)e Yc4 u2/\qbb e ev rec u2/\ evaluate(Yc4,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yl t=Yl last2).
Proof.
intros Cs Root M Fe Gap Writers Fresh WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(Yg9 _ _ _ _ create2_cut _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yg9d start e pre e ev rec None Cs Root M Fe Gap Writers Fresh Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&v&w' &En&Body&Sh1&Sh2&TailRun&SFw).
pose proof(YfXn u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Yp9 e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(YfxL en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(YhE e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOh post w' e ev rec QGa.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(Ys7 QGa.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(YhE e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(YfxA u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(QGa.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(reached_trans _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.
  Theorem Yg9f {F}(start e t:state 64 F)ev rec ex:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create2)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yjy(Yh guestFn_op_create2))e(rjbL e ev rec)site f args) -> (forall site f args,YfXl f=true ->YN site f args ->YcQ(before_mark Yjy(Yh guestFn_op_create2))e(rjbL e ev rec)site f args) -> (forall en,reached(Yh guestFn_op_create2)e YbT en ->YfxK e ev rec en) ->YaB e ev rec ->Yad e ev ->Y7 e -> (forall u2 last2 exn,reached(Yh guestFn_op_create2)e Yc4 u2 ->qbb e ev rec u2 ->evaluate(Yc4,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->evaluate(Yh guestFn_op_create2,e)=(Some(Exception(strlit "EvmErr")ex),t) ->qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Writers Fresh WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YEy _ _ _ create2_cut _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(Yg9d start e t e ev rec _ Cs Root M Fe Gap Writers Fresh Ie Early eq_refl)as(Bt&Pt&_);exact(conj Bt Pt). }
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yg9d start e pre e ev rec None Cs Root M Fe Gap Writers Fresh Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(YfXg _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&En&Cases).
pose proof(YfXn u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Yp9 e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body&SFw)|(v&w' &Body&Sh1&Sh2&TailRun&SFw)].
- assert(SFt:Yl t=Yl z0)by(rewrite Exit;exact SFw).
destruct(YfxM en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+exact(YhE e z0 t ev rec SFt Iz).
+assert(SF3:Yl t=Yl last2)by(rewrite SFt;exact SF2).
exact(YhE e last2 t ev rec SF3(CX u2 last2 ex(reached_trans _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(YfxL en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(YhE e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOh post w' e ev rec QGa.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(Ys7 QGa.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(YhE e w' t ev rec SFt(conj Bw(proj2 Pw))).
+pose proof(YfxA u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y4t _ _ _ Hs TailRun)as(v' &Bad);discriminate Bad.
Qed.
End QbSB.
Module QqZ.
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
Import QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qas Qap QaA Qaj Qdu QbD QgM QU.
Import Qoj SiteTracker QbO QwG.
Import Qxp QUQ QPW QhK QT Qao Qam Qob QJ Qab QN QG Qjd Qjt QQ Qah Qac Qaq Qng QjS.
Import Base.
Import SourceSemantics.
Import QT QU Qah QQ QbO Qac Qaq QJ QbD QN QG Qao QjS QcK Qaj.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS QQ Qap Qdu QbD Qaj QG QJ QN QT Qaq QUQ Qao Qam Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt QdY.
Import Qfx.
Import QjO QrA.
Import QbO.
Import QT QN QU Qcd Qbd QaP Qao QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qam QbD Qaq Qac QaF QaA Qap Qaj Qcn QbU Qa6 QDw QtQ QbZ Qwf Qa3 QbF QPa Qgi Qkh Qbr QG QaR Qah Qas Qj5 Qa5 Qer QlQ QbI Q5S.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QG QQ QT QN QJ Qah QU Qab QFK Qxe Qaq.
Import Qaj Q8S Qam FrameIterationWork QbU Qer QaF Qcn QlQ Qgi QbZ QaI Qap QaA Qao Qas Qbd.
Import QCO.
Import Relations.
Import Qbr QCO Qa5 FrameIterationWork QU Qer Qa3 Qac QaR QaI.
Import panSem.
Import QbF Qas Qao Qa3 Qab.
Import lemmas.
Import QT QN QU QQ QdP.
Import asm.
Import Qp5 Qap QaA Qam Qa6 QlW.
Import Qas QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5.
Import FrameIterationWork Qcn.
Import Qzs QdY Qn2.
Import QrA Qap QaA QT QN Qam QU QQ Qao Qa3 QnV Qa6 Qac Qas Qah QG QJ.
Import ProtectedGlobal Qau Qa7.
Import Qab Qaj QK1 QjG QfE QaN Qbp QIs Qcd Qaq QbD QCE.
Import QbI QcM Qbr QlQ.
Import finite_map alist.
Import QN QT QJ QU QO2 QG QPC Qof Qaq Qsu QbJ Qao QBm Qaj QQ Qcw Qr6 Qj5 QUU QEN.
Import Qa5 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG Qas QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QaR QfC.
Import Qa3 Qgi.
Import Qaq ProtectedGlobal.
Import Qke QiY QN QU QQ QT QJ Qap.
Import alist.
Import panProps.
Import Qaj.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qva Qah Qke Qaq QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI QT QU Qao QN QQ Qap QaA QuP Qbd QbY QiY Qab QbU.
Import FrameIterationWork.
Import QJ Qas QjO QbI Qet QRx QCO.
Import Qam Qbs QaF QlQ QUR QtQ Qgi QbF QAk QbZ Qbb Qa6.
Import BBPc QlQ.
Import BBJump.
Import BBSwap.
Import QpH QCO.
Import BBPc.
Import QgA Qoy QV5.
Import BBCopy.
Import Qj6 Qdu QG QpX.
Import QRT QQ ProtectedGlobal Qat.
Import Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import QT QN QU Qbd Qao QaI QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 Qas SiteTracker QiQ Qaj QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qer Qam Qcw Qkc QcF Qbs Q2i QQ3 Qcd QcK Qac Qaq QbD.
Import QtQ.
Import QQ3.
Import QPR QTG QE7 Qr6 Qzs QdY Qj6 Qke QT QN QU Qcd Qbd QaP Qao.
Import Qer QaI QaF FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qap QaA Qam QbD Qaq Qac.
Import Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb Qas SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qah Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU Qbp QbX Qa7 QK6 Qp8 QKu.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qat Qha.
Import Qiq QSz QaT QjZ QRp QRT Qbs.
Import QbY QuP.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 QqW Qws QoA Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg QbR1.
Import QRs.
Import Qeg.
Import Q73 QbRb.
Import Qada QjO Qcn.
Import Qom QaMh QCy QAm.
Import Qdu QcK Qaqp QwG.
Import QPR SiteTracker QE7 QeN Qr6 Qzs QdY.
Import Qau QbI Qke QiV QTG Qbr Qof Qac QaX Qgq QGW.
Import Q4O.
Import Qcd QyQ QbU Qbd.
Import FrameIterationWork Qer.
Import Qvv.
Import ProtectedGlobal.
Import QaF Qaj QaI QG Qah QbD Qaq QPh Qas QD2 QaP.
Import QDw Qwf Qa5 Qgi QtQ Q8C QbJ Qcw QcM Qa3 Qj5 QbF QbZ Qab QdP QlW.
Import QaR Qap QaA QfC Qqm QJ.
Import Qbb Qam QU Qao Qa6 QN QT Qnr QQ.
Import QQ Qab Q2b Qac QPh.
Import SourceAllocation.
Import QD2 Qa3.
Import QbF.
Import QUR QkI.
Import ProtectedGlobal.
Import QhC QAk Qlf QeN QQ QiQ Qaj QtQ Qom Qac QmF Qwf QbZ QaF QgM Qgi Qab QaA QrA QlQ.
Import QdY Qas QbI QjG Qcd QbD Qbb SiteTracker.
Import QaN.
Import QeN Q1B.
Import QlW QjF.
Import QaP Qa6 QU.
Import QBm MessageFields.
Import Qxp Qjt Qjd QjS Qac Qaq.
Import QD2 Q2b QkI QRx Qwf.
Import Qbb QAk QbF Qng QPW.
Import Qqf QtQ Qbr QG Qah QbO.
Import QjG QbD Qcn Qn2 QbZ QlQ QfJ Qgi Qa5 Q8R QZ6 Qas QgA QmF QV5.
Import SiteTracker.
Import QbU QjO Qab.
Import Qj5.
Import FrameIterationWork Qbd QaF.
Import Qa9F Qa3 Qcd Qao Qam QEN.
Import ProtectedGlobal Qa3D Qaj.
Import QbF4 QdY QbI Qbp QT QaN Qap QaA QbY QQ QSX QN QJ.
Import QrA QkL QbFA Q4F.
Import QbFC.
Import BBCall Qtp QbSB QbFB QbSA Qkt QbS4 QbS3 QgM QfE Qoy.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition Y7O {F}(s z:state 64 F)op:=exists e value t' u2 last2,Yl e=Yl(YaY s(n2w op)) /\evaluate(Yh(Yax op),e)=(Some(panSem.Return value),t') /\ Yl z=Yl t' /\reached(Yh(Yax op))e Yc4 u2/\ evaluate(Yc4,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yl t'=Yl last2.
  Definition Yg9g {F}(e:state 64 F)ev rec:= (forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yjy(Yh guestFn_op_create))e(rjbL e ev rec)site f args) /\ (forall site f args,YfXb f=true ->YN site f args ->YcQ(before_mark Yjy(Yh guestFn_op_create))e(rjbL e ev rec)site f args) /\ (forall en,reached(Yh guestFn_op_create)e YbT en ->YfxK e ev rec en) /\ (forall u2 last2 exn,reached(Yh guestFn_op_create)e Yc4 u2 ->qbb e ev rec u2 ->evaluate(Yc4,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
Theorem Yg9h {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 240)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s -> (forall e,reached QG.entry_call start(Yh guestFn_op_create)e ->Yl e=Yl(YaY s(n2w 240)) ->Yg9g e ev rec) ->evaluate(Yz,s)=(None,t) -> (YdL s t ev rec/\Yad t ev) \/(exists z,Y7O s z 240/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yix _ start s t(n2w 240)(proj1 M)Root Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 240))(strlit "op")(n2w 240)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 240))=Yi)by exact(proj1 M).
assert(Op:240=240 \/240=245)by(left;reflexivity).
apply(Yg9B s t ev rec(n2w 240)(fun z=>Y7O s z 240)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaY s(n2w 240)) ->Yx h=Yx s/\mapped h/\YaB h ev rec/\Yad h ev/\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yey s h ev rec MGh Sx)|split;[exact(Yed s h ev MGh Bf)|]]]].
unfold Y7,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yl z=Yl t' ->qbb h ev rec t' ->YdL s z ev rec/\Yjj z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(Yey t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yed t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfXi _ start _ z 240 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 240)with guestFn_op_create in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH En)as(Wr&Fr&WG&CX).
destruct(YfxO start h t' ev rec value Cs AtH Mh Fe Gap Wr Fr WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&_&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[exact Rest|exact SF2]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXj _ start _ z 240 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 240)with guestFn_op_create in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH En)as(Wr&Fr&WG&CX).
left;exact(Done h t' MGh HEnd(YfxP start h t' ev rec exn Cs AtH Mh Fe Gap Wr Fr WG Sh Bh Ah CX HRun)).
Qed.
  Definition Yg9i {F}(e:state 64 F)ev rec:= (forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yjy(Yh guestFn_op_create2))e(rjbL e ev rec)site f args) /\ (forall site f args,YfXl f=true ->YN site f args ->YcQ(before_mark Yjy(Yh guestFn_op_create2))e(rjbL e ev rec)site f args) /\ (forall en,reached(Yh guestFn_op_create2)e YbT en ->YfxK e ev rec en) /\ (forall u2 last2 exn,reached(Yh guestFn_op_create2)e Yc4 u2 ->qbb e ev rec u2 ->evaluate(Yc4,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
Theorem Yg9j {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 245)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s -> (forall e,reached QG.entry_call start(Yh guestFn_op_create2)e ->Yl e=Yl(YaY s(n2w 245)) ->Yg9i e ev rec) ->evaluate(Yz,s)=(None,t) -> (YdL s t ev rec/\Yad t ev) \/(exists z,Y7O s z 245/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yix _ start s t(n2w 245)(proj1 M)Root Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 245))(strlit "op")(n2w 245)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 245))=Yi)by exact(proj1 M).
assert(Op:245=240 \/245=245)by(right;reflexivity).
apply(Yg9B s t ev rec(n2w 245)(fun z=>Y7O s z 245)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaY s(n2w 245)) ->Yx h=Yx s/\mapped h/\YaB h ev rec/\Yad h ev/\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yey s h ev rec MGh Sx)|split;[exact(Yed s h ev MGh Bf)|]]]].
unfold Y7,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yl z=Yl t' ->qbb h ev rec t' ->YdL s z ev rec/\Yjj z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(Yey t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yed t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfXi _ start _ z 245 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 245)with guestFn_op_create2 in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH En)as(Wr&Fr&WG&CX).
destruct(Yg9e start h t' ev rec value Cs AtH Mh Fe Gap Wr Fr WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&_&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[exact Rest|exact SF2]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXj _ start _ z 245 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 245)with guestFn_op_create2 in AtH,HRun.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH En)as(Wr&Fr&WG&CX).
left;exact(Done h t' MGh HEnd(Yg9f start h t' ev rec exn Cs AtH Mh Fe Gap Wr Fr WG Sh Bh Ah CX HRun)).
Qed.
  Definition Yg9k {F}(start:state 64 F):=forall s e ev rec,reached QG.entry_call start Yz s ->YaB s ev rec -> (reached QG.entry_call start(Yh guestFn_op_create)e ->Yl e=Yl(YaY s(n2w 240)) ->Yg9g e ev rec) /\ (reached QG.entry_call start(Yh guestFn_op_create2)e ->Yl e=Yl(YaY s(n2w 245)) ->Yg9i e ev rec).
  Definition Yg9l {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9D a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,Yg9V a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,Yg9Z a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,Y7O a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y7(dec_clock x) ->YbX start y.
Theorem residuals7_of_8 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg9k start ->Yg9l start lower ->Yg9c start lower.
Proof.
intros D start WW Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(classic(w2n op=240 \/w2n op=245))as[Eop|Nop].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41(fun H=>False_ind _(Nop H))P2 Arena). }
destruct(classic(exists z,Y7O a z(w2n op) /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41(fun _=>Lz)P2 Arena). }
apply(Yg52 start x y u pc Bx Run Ey P2).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct Eop as[E|E].
- assert(Fa:eval a Yar=Some(ValWord(n2w 240)))by(rewrite Fetch,<-E;reflexivity).
destruct(Yg9h start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Re Fe=>proj1(WW a e ev rec Site Ex)Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;apply NLz;rewrite E;exact Bad].
- assert(Fa:eval a Yar=Some(ValWord(n2w 245)))by(rewrite Fetch,<-E;reflexivity).
destruct(Yg9j start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Re Fe=>proj2(WW a e ev rec Site Ex)Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;apply NLz;rewrite E;exact Bad].
Qed.
  End QqZ.
Module QbSC.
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
Import QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qas Qaj Qdu QbD QgM QU.
Import Qoj SiteTracker QbO QY QwG.
Import Qxp QUQ QPW QhK QT Qao Qob QJ Qab QN QG Qjd Qjt QQ Qaq Qng QjS.
Import Base.
Import SourceSemantics.
Import QT QU QQ QbO Qaq QJ QbD QY QN QG Qao QjS QcK Qaj.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS QQ Qdu QbD Qaj QG QJ QN QT Qaq QY QUQ Qao Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt QdY.
Import Qfx.
Import QrA.
Import QbO.
Import QT QN QU Qcd Qbd QaP Qao QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QY.
Import QbD Qaq QaF Qaj Qa6 QDw QtQ QbZ Qwf Qa3 QbF QPa Qgi Qkh Qbr QG QaR Qas Qj5 Qa5 Qer QlQ QbI Q5S.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QG QQ QT QN QJ QU QY Qab QFK Qxe Qaq.
Import Qaj Q8S FrameIterationWork Qer QaF QlQ Qgi QbZ QaI Qao Qas Qbd.
Import Relations.
Import Qbr Qa5 FrameIterationWork QU Qer Qa3 QY QaR QaI.
Import panSem.
Import QbF Qas Qao Qa3 Qab.
Import lemmas.
Import QT QN QU QQ QdP.
Import asm.
Import Qp5 Qa6 QlW.
Import Qas QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5.
Import FrameIterationWork.
Import Qzs QdY.
Import QrA QT QN QU QQ Qao Qa3 QnV Qa6 QY Qas QG QJ.
Import ProtectedGlobal Qau Qa7.
Import Qab Qaj QK1 QjG QfE QlC QaN Qbp QIs Qcd Qaq QbD QCE.
Import QbI Qbr QlQ.
Import finite_map alist.
Import QN QT QJ QU QO2 QG QPC Qof Qaq Qsu QbJ Qao QBm Qaj QQ Qcw Qr6 Qj5 QUU QEN.
Import QY Qa5 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG Qas QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QaR QfC.
Import Qa3 Qgi.
Import Qaq ProtectedGlobal.
Import QY Qke QiY QN QU QQ QT QJ.
Import alist.
Import panProps.
Import Qaj.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qva Qke Qaq QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI QT QU Qao QN QQ QuP Qbd QbY QiY Qab.
Import FrameIterationWork.
Import QJ QY Qas QbI Qet QRx.
Import Qbs QaF QlQ QUR QtQ Qgi QbF QAk QbZ Qbb Qa6.
Import BBPc QlQ.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QgA QV5.
Import BBCopy.
Import Qj6 Qdu QG QpX.
Import QRT QQ ProtectedGlobal Qat.
Import Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import QT QN QU Qbd Qao QaI QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 Qas SiteTracker QiQ Qaj QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QY Qer Qcw Qkc QcF Qbs Q2i QQ3 Qcd QcK Qaq QbD.
Import QtQ.
Import QQ3.
Import QPR QTG QE7 Qr6 Qzs QdY Qj6 Qke QT QN QU Qcd Qbd QaP Qao.
Import Qer QaI QaF FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QY.
Import QbD Qaq.
Import Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb Qas SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU Qbp QbX Qa7 QK6 Qp8 QKu.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qat Qha.
Import Qiq QSz QaT QjZ QRp QRT Qbs.
Import QbY QuP.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 QqW Qws QoA Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg QbR1.
Import QRs.
Import Qeg.
Import Q73 QbRb.
Import Qada.
Import Qom QaMh QCy QAm.
Import Qdu QcK Qaqp QwG.
Import QPR SiteTracker QE7 QeN Qr6 Qzs QdY.
Import Qau QbI Qke QiV QTG QY Qbr Qof QaX Qgq QGW.
Import Q4O.
Import Qcd QyQ Qbd.
Import FrameIterationWork Qer.
Import Qvv.
Import ProtectedGlobal.
Import QaF Qaj QaI QG QbD Qaq QPh Qas QD2 QaP.
Import QDw Qwf Qa5 Qgi QtQ Q8C QbJ Qcw Qa3 Qj5 QbF QbZ Qab QdP QlW.
Import QaR QfC Qqm QJ.
Import Qbb QU Qao Qa6 QN QT Qnr QQ.
Import QQ Qab Q2b QPh.
Import SourceAllocation.
Import QD2 Qa3.
Import QbF.
Import QUR QkI.
Import ProtectedGlobal.
Import QhC QAk Qlf QeN QQ QiQ Qaj QtQ Qom QY QmF Qwf QbZ QaF QgM Qgi Qab QrA QlQ.
Import QdY Qas QbI QjG QlC Qcd QbD Qbb SiteTracker.
Import QaN.
Import QeN Q1B.
Import QlW QjF.
Import QaP Qa6 QU.
Import QBm MessageFields.
Import Qxp Qjt Qjd QjS Qaq.
Import QD2 Q2b QkI QRx Qwf.
Import Qbb QAk QbF Qng QPW.
Import Qqf QtQ Qbr QG QbO.
Import QjG QbD QbZ QlQ QfJ Qgi Qa5 Q8R QZ6 Qas QgA QmF QV5.
Import SiteTracker.
Import Qzr.
Import Qab.
Import Qj5.
Import FrameIterationWork Qbd QaF.
Import Qa9F Qa3 Qcd Qao QEN.
Import ProtectedGlobal Qa3D Qaj.
Import QbF4 QdY QbI Qbp QT QaN QbY QQ QSX QN QlC QJ.
Import QrA.
Import BBCall QbSA QbS4 QbO3 Qkt QbF8 QbS3 QgM QbF5 QfE QY.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem Yg9m {F}(start s t:state 64 F)ev rec op: (op=244 \/op=250) ->panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s -> (forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yl e=Yl(YaY s(n2w op)) ->forall site f args,Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(Ydz(Yh f0))e(rjbL e ev rec)site f args) ->evaluate(Yz,s)=(None,t) -> (YdL s t ev rec/\Yad t ev) \/(exists z,Yg9D s z op/\t=set_locals(locals s)z).
Proof.
intros Op Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yix Yz s s t(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w op))=Yi)by exact(proj1 M).
apply(Yg9B s t ev rec(n2w op)(fun z=>Yg9D s z op)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
destruct(Yg9C op Op)as(f0&Kind&Fb).
assert(Tr:forall h,Yl h=Yl(YaY s(n2w op)) ->Yx h=Yx s/\mapped h/\YaB h ev rec/\Yad h ev/\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yey s h ev rec MGh Sx)|split;[exact(Yed s h ev MGh Bf)|]]]].
unfold Y7,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(Yeqp _ s _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfwm start h t' f0 ev rec value Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)Sh Bh Ah HRun)as(en&mid&flag&Inner&CallG&Qg&Ien&One&Rej).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;exists rv;split;[reflexivity|].
rewrite F1 in CallG.
exists h,f0,en,mid,value,t';split;[exact Kind|split;[exact Fb|split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact Inner|split;[exact CallG|exact(One F1)]]]]]]].
+left.
destruct(Rej F1)as((St&Ot) &Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(Yey t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yed t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfX1 _ s _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfwr start h t' f0 ev rec exn Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(Yey t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Ytn t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
Theorem Yg9n {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 242)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s -> (forall e,reached Yz s(Yh guestFn_op_callcode)e ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yl e=Yl(YaY s(n2w 242)) ->forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yb4(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args) ->evaluate(Yz,s)=(None,t) -> (YdL s t ev rec/\Yad t ev) \/(exists z,Yg9V s z/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yix Yz s s t(n2w 242)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 242))(strlit "op")(n2w 242)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 242))=Yi)by exact(proj1 M).
assert(Op:242=241 \/242=242 \/242=244 \/242=250)by(right;left;reflexivity).
apply(Yg9B s t ev rec(n2w 242)(fun z=>Yg9V s z)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaY s(n2w 242)) ->Yx h=Yx s/\mapped h/\YaB h ev rec/\Yad h ev/\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yey s h ev rec MGh Sx)|split;[exact(Yed s h ev MGh Bf)|]]]].
unfold Y7,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfXQ _ s _ z 242 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 242)with guestFn_op_callcode in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfww start h t' ev rec value Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm)].
+left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(Yey t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yed t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists h,en,mid,value,t';split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact Inner|split;[exact CallG|exact SFm]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXR _ s _ z 242 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 242)with guestFn_op_callcode in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfwx start h t' ev rec exn Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(Yey t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Ytn t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
Theorem Yg9o {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 241)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s -> (forall e,reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yl e=Yl(YaY s(n2w 241)) ->forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yb4(Yh guestFn_op_call))e(rjbL e ev rec)site f args) ->evaluate(Yz,s)=(None,t) -> (YdL s t ev rec/\Yad t ev) \/(exists z,Yg9Z s z/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yix Yz s s t(n2w 241)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 241))(strlit "op")(n2w 241)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 241))=Yi)by exact(proj1 M).
assert(Op:241=241 \/241=242 \/241=244 \/241=250)by(left;reflexivity).
apply(Yg9B s t ev rec(n2w 241)(fun z=>Yg9Z s z)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaY s(n2w 241)) ->Yx h=Yx s/\mapped h/\YaB h ev rec/\Yad h ev/\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yey s h ev rec MGh Sx)|split;[exact(Yed s h ev MGh Bf)|]]]].
unfold Y7,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfXQ _ s _ z 241 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 241)with guestFn_op_call in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfx7 start h t' ev rec value Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm)].
+left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(Yey t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yed t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists h,en,mid,value,t';split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact Inner|split;[exact CallG|exact SFm]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXR _ s _ z 241 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 241)with guestFn_op_call in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfx8 start h t' ev rec exn Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(Yey t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Ytn t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
    End QbSC.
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
Import QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qdu.
Import Qoj SiteTracker QbO QwG.
Import Qxp QUQ QPW QhK QT Qao Qob QJ Qab QN QG Qjd Qjt Qaq Qng QjS.
Import Base.
Import SourceSemantics.
Import QT QbO Qaq QJ QN QG Qao QjS QcK.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS Qdu QG QJ QN QT Qaq QUQ Qao Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import Qfx.
Import QbO.
Import QT QN Qbd QaP Qao QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qaq QaF Qa6 QDw QtQ QbZ Qwf Qa3 QbF QPa Qgi Qkh Qbr QG QaR Qj5 Qa5 Qer Q5S.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QG QT QN QJ Qab QFK Qxe Qaq.
Import Q8S FrameIterationWork Qer QaF Qgi QbZ QaI Qao Qbd.
Import Relations.
Import Qbr Qa5 FrameIterationWork Qer Qa3 QaR QaI.
Import panSem.
Import QbF Qao Qa3 Qab.
Import lemmas.
Import QT QN QdP.
Import asm.
Import Qp5 Qa6 QlW.
Import QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5.
Import FrameIterationWork.
Import Qzs.
Import QT QN Qao Qa3 QnV Qa6 QG QJ.
Import ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN Qbp QIs Qaq QCE.
Import Qbr.
Import finite_map alist.
Import QN QT QJ QO2 QG QPC Qof Qaq Qsu QbJ Qao QBm Qcw Qr6 Qj5 QUU QEN.
Import Qa5 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QaR QfC.
Import Qa3 Qgi.
Import Qaq ProtectedGlobal.
Import Qke QiY QN QT QJ.
Import alist.
Import panProps.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qva Qke Qaq QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI QT Qao QN QuP Qbd QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx.
Import Qbs QaF QUR QtQ Qgi QbF QAk QbZ Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QgA QV5.
Import BBCopy.
Import Qj6 Qdu QG QpX.
Import QRT ProtectedGlobal Qat.
Import Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import QT QN Qbd Qao QaI QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK Qaq.
Import QtQ.
Import QQ3.
Import QPR QTG QE7 Qr6 Qzs Qj6 Qke QT QN Qbd QaP Qao.
Import Qer QaI QaF FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qaq.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU Qbp QbX Qa7 QK6 Qp8 QKu.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qat Qha.
Import Qiq QSz QaT QjZ QRp QRT Qbs.
Import QbY QuP.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 QqW Qws QoA Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg QbR1.
Import QRs.
Import Qeg.
Import Q73 QbRb.
Import Qada.
Import Qom QaMh QCy QAm.
Import Qdu QcK Qaqp QwG.
Import QPR SiteTracker QE7 QeN Qr6 Qzs.
Import Qau Qke QiV QTG Qbr Qof QaX Qgq QGW.
Import Q4O.
Import QyQ Qbd.
Import FrameIterationWork Qer.
Import Qvv.
Import ProtectedGlobal.
Import QaF QaI QG Qaq QPh QD2 QaP.
Import QDw Qwf Qa5 Qgi QtQ Q8C QbJ Qcw Qa3 Qj5 QbF QbZ Qab QdP QlW.
Import QaR QfC Qqm QJ.
Import Qbb Qao Qa6 QN QT Qnr.
Import Qab Q2b QPh.
Import SourceAllocation.
Import QD2 Qa3.
Import QbF.
Import QUR QkI.
Import ProtectedGlobal.
Import QhC QAk Qlf QeN QiQ QtQ Qom QmF Qwf QbZ QaF Qgi Qab.
Import Qbb SiteTracker.
Import QaN.
Import QeN Q1B.
Import QlW QjF.
Import QaP Qa6.
Import QBm MessageFields.
Import Qxp Qjt Qjd QjS.
Import QD2 Q2b QkI QRx Qwf.
Import QAk QbF Qng QPW.
Import QtQ Qbr QbO.
Import QbZ QfJ Qgi Qa5 Q8R QZ6 QgA QmF QV5.
Import SiteTracker.
Import Qzr.
Import Qj5.
Import FrameIterationWork Qbd QaF.
Import Qa9F Qa3 Qao QEN Qa3D.
Import QbF4 QbY QSX.
Import Qh8 Qhl QbJ Qbb Qha.
Import Qat.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QaX Qaq QaT QG QgU Qbp QbX Qab Qau Qfq Qa7 Qbs.
Import Ast HostMemory.
Import QIs Qadt.
Import Qha.
Import Qnr Qau Qa7.
Import QaP QhS Qeg Qms Qhi Qgq Qj0 Qh8 QaT Qbp QaYI.
Import QG QaN Qab QbO.
Import QaI Qaq Qc4 Qke QUR Qbs Qlf QeN QmF Qom.
Import QAk.
Import QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QN QT Qao Qa6 Qgi QtQ QbZ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qg1 Qmo.
Import QZ6 QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm QiQ Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom.
Import QbDU QV5.
Import Qnr QlW.
Import Qiq.
Import QD2 Qr6.
Import Qbs QhS Qbb Qgv.
Import QbJ QaP QXi QadT Qdu Qwf Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF.
Import QhK Qfp Qjd Qjt Qaqt QjS QAk QbZ Qkh Qc4 QaX QgU QbX Qfq Qa7 Qa3 QnV QK1.
Import QIs.
Import Q0g.
Import QaI Qbd QaF FrameIterationWork.
Import QaR Qa5 Qbr QO7 QCE.
Import Qab.
Import QG Qa6 Qau QUg QtQ.
Import Qha ProtectedGlobal.
Import QaT Q6q QJ QaN Qbp Qao Qgq QbO Qaq Qke QiY Qy8 QaCo Qof QN QT QhC.
Import BBCall QsJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition bb_ww_callWS(start:state 64 HostMemory.HostMemory)lower:=forall s u e ev rec,reached QG.entry_call start Yz s ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yl e=Yl(YaY s(n2w 241)) ->YaB s ev rec ->YH ev ->w2n rec+104<=w2n ev ->forall x p ls rt site args,reached(before_mark Yb4(Yh guestFn_op_call))e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y8Y rec(set_locals ls(dec_clock x)).
Definition bb_ww_callGS(start:state 64 HostMemory.HostMemory)lower:=forall s u e ev rec,reached QG.entry_call start Yz s ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yl e=Yl(YaY s(n2w 241)) ->YaB s ev rec ->YH ev ->w2n rec+104<=w2n ev ->forall x p ls rt site args,reached(before_mark Yb4(Yh guestFn_op_call))e site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->ga_rt(set_locals ls(dec_clock x)).
  End QbSD.
Module QLi.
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
Import QT QJ Qaj Qab QacZ QIs.
Import ReachReturning Q0g.
Import lemmas.
Import QT Qao Qab QdP.
Import asm.
Import QlW QaR QfC Qqm QJ.
Import alignment.
Import Qbb Qao Qa6 QT Qnr.
Import Parameters SourceSemantics.
Import Qab Q2b QPh.
Import SourceAllocation.
Import QD2 QbF Qa3 QbZ.
Import QT QaP Qao Qer QaI QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QaF QDw Qa3.
Import QbF QaL QUR QkI.
Import ProtectedGlobal.
Import QhC Qas QAk.
Import Qlf QeN QiQ SiteTracker Qaj Qgi QtQ Qom.
Import QmF Qwf QbZ.
Import SourceSemantics.
Import QaF Qgi Qab.
Import Qas Qbb SiteTracker.
Import QaN.
Import QnV.
Import QaN QeN Q1B.
Import QlW QjF Qb1 Qau Qa7.
Import QDw QPa Qkh Qbr QaR.
Import QaP Qa6.
Import MessageFields.
Import QbO Qxp Qjt Qjd QjS.
Import QD2 Q2b QkI QRx Qwf QtQ Qbb QbZ Qgi QAk QbF Qng QPW Qas.
Import QT QJ QO2 QPC Qof Qsu QbJ QBm Qcw Qr6 QUU Qa5 Qab.
Import Qj5.
Import FrameIterationWork QaF.
Import Qa9F Qa3 Qao QEN.
Import ProtectedGlobal Qa3D Qaj.
Import QbF4.
Import Base.
Import QaN QbY QSX.
Import QT QJ QaT Qab Qh8 Qhl QaX Qaj QbJ Qbb QaL Qha Qau.
Import Qa7 Qat.
Import words alignment.
Import QaL Qau QaT.
Import SourceSemantics Parameters.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import QaX QaT Qaj QgU Qas QbX Qab Qau Qfq Qa7 QaL Qbs.
Import Ast HostMemory.
Import QK1 QIs Qp0 Qadt.
Import Qha.
Import Qao Qb1.
Import Qnr Qau Qa7.
Import Qaj QaP QhS Qeg Qms Qhi Qgq Qj0 Qh8 QaT Qas.
Import Qbs.
Import QaL QT QJ QaN Qab QbO.
Import option.
Import ProtectedGlobal QaI Qaj.
Import QT QJ.
Import alist.
Import panProps.
Import Qaj.
Import Qf1 QaN Qva.
Import Qc4 Qke QUR Qbs Qlf QeN Qom.
Import Qbr QbF4 QbO QaF Qb1 Qa5 Q8R QZ6 QgA QmF QV5.
Import SiteTracker Qab.
Import QAk.
Import QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QT Qao Qas Qa6 Qgi QtQ QbZ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import Qfx QaI Qa5 QaR Qab.
Import QaF FrameIterationWork Qaj.
Import Qbr QaX Qcw Qeg.
Import QZ6 QbCW QbCa QbCZ Qas QgA Q8R QbCR.
Import ProtectedGlobal.
Import QT QJ Qao QbCg QoA QbCm QiQ Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom QAk QbF QaL Qbb.
Import list.
Import QbDU QV5 QbZ QbF QAk QdP Qp5.
Import QlW.
Import Qas QjF QfC.
Import QGW.
Import Q4O QT Qa6 Qao.
Import ProtectedGlobal Qab.
Import QPh QD2.
Import ffi.
Import QyQ Qer Qvv.
Import QPh Qnr.
Import Qiq.
Import QD2 Qr6.
Import Qbs QhS Qbb Qgv.
Import QaP QXi QadT Qwf Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF.
Import Qfp QhC Qjd Qjt Qaqt.
Import QhK Qdu QjS QAk QbZ Qkh Qc4 Qaj QaX QgU QbX Qfq Qa7 Qa3 QnV QK1.
Import Qp0 QIs.
Import Q0g.
Import QaI QaF FrameIterationWork.
Import QaR Qa5 QO7 QCE QhX Qb1.
Import QT QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qab.
Import Qa6 Qas Qbr Qau QUg QtQ.
Import QaL Qha ProtectedGlobal.
Import QaT Q6q QJ QaN Qao Qgq QbO.
Import finite_map alist.
Import QiY.
Import Qy8 QaCo Qof Qas QhC Qa6 Qdu QaN QO7.
Import ProtectedGlobal Qgv.
Import QyQ.
Import ReachKey.
Import QhK QT Qke QaP QDC QaMp QJ Qzs Qab Qaj.
Import QbS7 QCE QaL Qao Qb1 QbS8 QhX Qp0.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma Yqc {F}(a:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:YH ev ->YaB a ev rec ->Y7 a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yga a ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fe Sx Ba RM Links W1 W2.
split;[exact Ba|split;[|split;[exact(proj1 Sx)|split;[exact Links|exact(Yf5u a ev bs pl rows n bo arr tx log builder msg fence first RM Fe Links W1 W2)]]]].
destruct Ba as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le' &_)).
destruct(proj1(proj2 Sx))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
Qed.
  Lemma Yg9p {F}(a h:state 64 F)op ev rec bs pl rows n bo arr tx log builder msg fence first:Yl h=Yl(YaY a(n2w op)) ->YH ev ->YaB a ev rec ->Y7 a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yga h ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros En Fe Sx Ba RM Links W1 W2.
apply(YoT a h ev rec ev bs pl rows n bo arr tx log builder msg fence first); [exact(f_equal(@Yx F)En)|exact(f_equal(@memaddrs 64 _)En)|exact(f_equal(@be 64 _)En)|].
exact(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba RM Links W1 W2).
Qed.
  End QLi.
Module QsC.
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
Import QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qdu.
Import Qoj QaG SiteTracker QbO QwG.
Import Qxp QUQ QPW QhK QT Qao Qob QJ Qab QN Qjd Qjt Qng QjS.
Import Base.
Import SourceSemantics.
Import QT QbO QJ QN Qao QaG QjS QcK.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS QaG Qdu QJ QN QT QUQ Qao Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import Qfx.
Import QaL.
Import QbO.
Import QT QN Qbd QaP Qao QaG QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import QbU Qa6 QDw QtQ QbZ Qwf Qa3 QbF QPa Qgi Qkh Qbr QaR Qj5 Qa5 Qer Q5S.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QT QN QJ Qab QFK Qxe.
Import QaG Q8S FrameIterationWork QbU Qer Qgi QbZ QaI Qao Qbd.
Import Relations.
Import Qbr Qa5 FrameIterationWork QaG Qer Qa3 QaR QaI.
Import panSem.
Import QbF Qao Qa3 Qab.
Import lemmas.
Import QT QN QdP.
Import asm.
Import Qp5 Qa6 QlW.
Import QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5 QaG.
Import FrameIterationWork.
Import Qzs.
Import QT QN Qao Qa3 QnV Qa6 Qcq QJ.
Import Qi5 Qb1 ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs QCE.
Import Qbr.
Import finite_map alist.
Import QN QT QJ QO2 QPC Qof Qsu QbJ Qao QBm Qcw Qr6 Qj5 QUU QEN.
Import Qa5 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QaR QfC.
Import Qa3 Qgi.
Import ProtectedGlobal.
Import Qke QiY QN QT QJ.
Import alist.
Import panProps.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qva Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QaI QT Qao QN QuP Qbd QbY QiY Qab QbU.
Import FrameIterationWork.
Import QJ Qet Qcq QRx.
Import Qbs QUR QtQ Qgi QbF QAk QbZ Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QgA Qcq QV5.
Import BBCopy.
Import Qj6 Qdu QpX.
Import QRT ProtectedGlobal Qat.
Import Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import QT QN Qbd Qao QaG QaI FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import QtQ.
Import QQ3.
Import QPR QTG QE7 Qr6 Qzs Qj6 Qke QT QN Qbd QaP Qao.
Import QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM Qcq.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import Qkz.
Import QvH QDr Qb1 QLG QCA.
Import Qww Qm6 FirstDirectRows Qat Qha.
Import QaL.
Import Qiq QSz QaT QjZ QRp QRT Qbs.
Import QbY QuP.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 QqW Qws QoA Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg QbR1.
Import QRs.
Import Qeg.
Import Q73 QbRb.
Import Qada.
Import Qom QaMh QCy QAm.
Import Qdu QcK Qaqp QwG.
Import QPR SiteTracker QE7 QeN Qr6 Qzs.
Import Qi5 Qau Qke QiV QTG Qbr Qof QaX QaG Qgq QGW.
Import Q4O.
Import QyQ QbU Qbd.
Import FrameIterationWork Qer.
Import Qvv.
Import ProtectedGlobal.
Import QaI QPh QD2 QaP.
Import QDw Qwf Qa5 Qgi QtQ Q8C QbJ Qcw Qcq Qa3 Qj5 QbF QbZ Qab QdP QlW.
Import QaR QfC Qqm QJ.
Import Qbb Qao Qa6 QN QT Qnr.
Import Qab Q2b QPh.
Import SourceAllocation.
Import QD2 Qa3.
Import QbF QaG.
Import QaL QUR QkI.
Import ProtectedGlobal.
Import QhC QAk Qlf QeN QiQ QtQ Qom QmF Qwf QbZ Qgi Qab Qcq.
Import Qbb SiteTracker.
Import QaN.
Import QeN Q1B.
Import QlW QjF.
Import QaP Qa6 Qcq.
Import QBm MessageFields.
Import Qxp Qjt Qjd QjS QaG.
Import QD2 Q2b QkI QRx Qwf.
Import QAk QbF Qng QPW.
Import QtQ Qbr QbO.
Import Qb1 QbZ QfJ Qgi Qa5 Q8R QZ6 QgA QmF QV5.
Import SiteTracker.
Import QbU.
Import Qj5.
Import FrameIterationWork Qbd.
Import Qa9F Qa3 Qao QEN Qa3D.
Import QbF4 QbY QSX.
Import Qh8 Qhl QbJ Qbb Qha.
Import Qat.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QaX QaT QgU QbX Qab Qau Qfq Qa7 QaL Qbs.
Import Ast HostMemory.
Import QIs Qadt.
Import Qha.
Import Qi5 Qb1.
Import Qnr Qau Qa7.
Import QaP QhS Qeg Qms Qhi Qgq Qj0 Qh8 QaT.
Import QaL QaN Qab QbO.
Import QaI Qc4 Qke QUR Qbs Qlf QeN QmF Qom.
Import QAk.
Import QPa.
Import ProtectedGlobal.
Import FrameIterationWork QbU Qer.
Import Qdu QkI QfJ Qwf QN QT Qao Qa6 QaG Qgi QtQ QbZ Qbb Qa3 Qarf QJ Qcq.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qg1 Qmo.
Import QZ6 QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm QiQ Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom.
Import QbDU QV5.
Import Qnr QlW.
Import Qiq.
Import QD2 Qr6.
Import Qbs QhS Qbb.
Import QbJ QXi QadT Qwf Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF.
Import Qfp Qjd Qjt Qaqt QjS QAk QbZ Qkh Qc4 QaX QgU QbX Qfq Qa7 Qa3 QnV Qcq QK1.
Import QaI QbU FrameIterationWork.
Import Qau QUg QtQ Qha QaT Q6q.
Import Qgq QbO QiY.
Import Qy8 QaCo Qof QhC.
Import QacZ QIs.
Import ReachReturning Q0g.
Import Qa6 Qdu QaN QO7.
Import ProtectedGlobal Qgv.
Import Qbd QyQ.
Import ReachKey.
Import QhK QT Qke QaP QDC QaMp QJ Qzs Qab.
Import QN QbS7 QCE QaL Qao Qb1 QbS8 Qbr Qa5 QaG QaR.
Import BBCall QhX Qhr Qi5.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yy9 {F}(s:state 64 F)hp child a b msg:Yfp s hp child a b ->Ybi s child msg ->YbW s msg 152/\YbW s msg 160.
Proof.
intros(TA&TB&_&_&Ra&Rb&_)(L1&L2).
split;[exists hp,a;split;[rewrite TA,L1;apply Ybs|exact Ra]|exists hp,b;split;[rewrite TB,L2;apply Ybs|exact Rb]].
Qed.
  Lemma YXS {F}(x:state 64 F)pc ev rec bs pl rows n bo arr tx log builder msg fence first:let a:=Ybg(YaX(dec_clock x))pc in YmJ bs pl rows n bo arr tx log builder msg fence first(dec_clock x) ->YaB a ev rec ->Yam a bs pl rows n bo arr tx log builder msg fence first/\Ybi a ev msg/\ YbW a msg 152/\YbW a msg 160.
Proof.
intros a AW Sx.
pose proof(Yo5 bs pl rows n bo arr tx log builder msg fence first(dec_clock x)a eq_refl AW)as(ev' &rec' &a' &b' &Fr' &Lo&Gap' &Stack' &RM& (hp&Rows) &Links).
pose proof(proj1 Stack')as E;pose proof(proj1(proj1 Sx))as E2;unfold YE in E,E2;rewrite E2 in E;injection E as<-.
destruct(Yy9 a hp ev a' b' msg Rows Links)as(W1&W2).
exact(conj RM(conj Links(conj W1 W2))).
Qed.
  End QsC.
Module QbSE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qfx QaI QJ Qaf Qa5 Qb8 QaR Qab QU.
Import QaF Qao Qac Qr8 QbU FrameIterationWork QaB.
Import Parameters.
Import QL6 Qbr Qa5 QaR QadL Qhr.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section ActiveDriverTimed.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qat.builder_region.
Variables msg fence first:word 64.
  Theorem YIQ(head:state 64 F)lower:mapped head ->YmJ bs pl rows n bo arr tx log builder msg fence first head -> (forall s t,reached driver head Ybq s ->Ya s(strlit "done")(n2w 1) ->evaluate(Ybq,s)=(None,t) ->~Ya t(strlit "go")(n2w 0) ->lower<=clock t ->YmJ bs pl rows n bo arr tx log builder msg fence first s ->YmJ bs pl rows n bo arr tx log builder msg fence first t) -> (forall s t(op:word 8),reached driver head Yz s ->eval s Yar=Some(ValWord(w2w op)) -> ~Yf5p s op ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YmJ bs pl rows n bo arr tx log builder msg fence first s ->YmJ bs pl rows n bo arr tx log builder msg fence first t) ->forall pre,driver_prefix head pre ->Yan Yaq pre=true ->lower<=clock pre ->YmJ bs pl rows n bo arr tx log builder msg fence first(dec_clock pre).
Proof.
intros M Seed Finish Other pre Prefix.
enough(H:reached driver head Yb7 pre/\ (Yan Yaq pre=true ->lower<=clock pre ->YmJ bs pl rows n bo arr tx log builder msg fence first(dec_clock pre)))by exact(proj2 H).
induction Prefix as[|x y P[Previous IH]Enter Iter].
- split;[apply YaxI|intros _ _;exact(Yo5 bs pl rows n bo arr tx log builder msg fence first head(dec_clock(Yc8 head))eq_refl Seed)].
- destruct(Ye8 x Enter)as(w&G&Nz&Cl).
split;[eapply reached_child;[exact Previous|apply(while_next_run _ _ _ w None y G Nz Cl Iter(or_introl eq_refl))]|intros Next Time].
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Iter)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
pose proof(IH Enter Tx)as Live.
pose proof(reached_child _ _ _ _ _ _ Previous(while_body_run _ _ _ w G Nz Cl))as At.
destruct(YbMV driver head(dec_clock x)y(YJ _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
+eapply(Yo5 bs pl rows n bo arr tx log builder msg fence first fin);[reflexivity|];apply(Finish mid fin Site Done End);[|exact Time|exact(Yo5 bs pl rows n bo arr tx log builder msg fence first _ _ Frame Live)].
intro Stop;destruct(Ye8 _ Next)as(v&Guard&Pos&_).
pose proof(Ycw(dec_clock x)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yaq eval]in Guard;rewrite Go in Guard;injection Guard as<-;apply Pos;reflexivity.
+set(u:=Ybg(YaX(dec_clock x))pc)in*.
pose proof(Yo5 bs pl rows n bo arr tx log builder msg fence first(dec_clock x)u eq_refl Live)as Lu.
eapply(Yo5 bs pl rows n bo arr tx log builder msg fence first out);[reflexivity|];destruct(YTW u out Body)as(op&Fetch).
destruct(classic(Yf5p u op))as[Check|Residual];[|exact(Other u out op Site Fetch Residual Body Time Lu)].
destruct Lu as(ev&rec&a&b&Fr&Lo&Gap&L).
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
destruct Check as[Test|Test].
*exact(YdC4 u out ev rec op bs pl rows n bo arr tx log builder msg fence first a b Test Fetch(path_mapped _ _ _ _ M Site)Fr Lo Gap L Body).
*exact(YdBT u out ev rec(w2w op)3 bs pl rows n bo arr tx log builder msg fence first a b Test Fetch(path_mapped _ _ _ _ M Site)Fr Lo Gap L Body).
Qed.
End ActiveDriverTimed.
End QbSE.
Module Qg8.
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
Import QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qdu QU.
Import Qoj SiteTracker QbO QwG.
Import Qxp QUQ QPW QhK QT Qao Qob QJ Qab QN QG Qjd Qjt QQ Qng QjS.
Import Base.
Import SourceSemantics.
Import QT QU QQ QbO QJ QN QG Qao QjS QcK.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS QQ Qdu QG QJ QN QT QUQ Qao Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import Qfx.
Import QbO.
Import QT QN QU Qbd QaP Qao QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QaF Qa6 QDw QtQ Qwf Qa3 QbF QPa Qgi Qkh Qbr QG QaR Qj5 Qa5 Qer Q5S.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QG QQ QT QN QJ QU Qab QFK Qxe.
Import Q8S FrameIterationWork Qer QaF Qgi QaI Qao Qbd.
Import Relations.
Import Qbr Qa5 FrameIterationWork QU Qer Qa3 QaR QaI.
Import panSem.
Import QbF Qao Qa3 Qab.
Import lemmas.
Import QT QN QU QQ QdP.
Import asm.
Import Qp5 Qa6 QlW.
Import QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5.
Import FrameIterationWork.
Import Qzs.
Import QT QN QU QQ Qao Qa3 QnV Qa6 QG QJ.
Import ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs QCE.
Import Qbr.
Import finite_map alist.
Import QN QT QJ QU QO2 QG QPC Qof Qsu QbJ Qao QBm QQ Qcw Qr6 Qj5 QUU QEN.
Import Qa5 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QaR QfC.
Import Qa3 Qgi.
Import ProtectedGlobal.
Import Qke QiY QN QU QQ QT QJ.
Import alist.
Import panProps.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qva Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI QT QU Qao QN QQ QuP Qbd QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx.
Import Qbs QaF QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QgA QV5.
Import BBCopy.
Import Qj6 Qdu QG QpX.
Import QRT QQ ProtectedGlobal Qat.
Import Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import QT QN QU Qbd Qao QaI QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import QtQ.
Import QQ3.
Import QPR QTG QE7 Qr6 Qzs Qj6 Qke QT QN QU Qbd QaP Qao.
Import Qer QaI QaF FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qat Qha.
Import Qiq QSz QaT QjZ QRp QRT Qbs.
Import QbY QuP.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 QqW Qws QoA Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg QbR1.
Import QRs.
Import Qeg.
Import Q73 QbRb.
Import Qada.
Import Qom QaMh QCy QAm.
Import Qdu QcK Qaqp QwG.
Import QPR SiteTracker QE7 QeN Qr6 Qzs.
Import Qau Qke QiV QTG Qbr Qof QaX Qgq QGW.
Import Q4O.
Import QyQ Qbd.
Import FrameIterationWork Qer.
Import Qvv.
Import ProtectedGlobal.
Import QaF QaI QG QPh QD2 QaP.
Import QDw Qwf Qa5 Qgi QtQ Q8C QbJ Qcw Qa3 Qj5 QbF Qab QdP QlW.
Import QaR QfC Qqm QJ.
Import Qbb QU Qao Qa6 QN QT Qnr QQ.
Import QQ Qab Q2b QPh.
Import SourceAllocation.
Import QD2 Qa3.
Import QbF.
Import QUR QkI.
Import ProtectedGlobal.
Import QhC QAk Qlf QeN QQ QiQ QtQ Qom QmF Qwf QaF Qgi Qab.
Import Qbb SiteTracker.
Import QaN.
Import QeN Q1B.
Import QlW QjF.
Import QaP Qa6.
Import QBm MessageFields.
Import Qxp Qjt Qjd QjS.
Import QD2 Q2b QkI QRx Qwf.
Import QAk QbF Qng QPW.
Import QtQ Qbr QbO.
Import QfJ Qgi Qa5 Q8R QZ6 QgA QmF QV5.
Import SiteTracker.
Import Qj5.
Import FrameIterationWork Qbd QaF.
Import Qa9F Qa3 Qao QEN Qa3D.
Import QbF4 QbY QSX.
Import Qh8 Qhl QbJ Qbb Qha.
Import Qat.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QQ QaX QaT QG QU QgU QbX Qab Qau Qfq Qa7 Qbs.
Import Ast HostMemory.
Import QIs Qadt.
Import Qha.
Import Qnr Qau Qa7.
Import QaP QhS Qeg Qms Qhi Qgq Qj0 Qh8 QaT.
Import QG QaN Qab QbO.
Import QaI Qc4 Qke QUR Qbs Qlf QeN QmF Qom.
Import QAk.
Import QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QN QT QU Qao QQ Qa6 Qgi QtQ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qg1 Qmo.
Import QZ6 QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm QiQ Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom.
Import QbDU QV5.
Import Qnr QlW.
Import Qiq.
Import QD2 Qr6.
Import Qbs QhS Qbb.
Import QbJ QXi QadT Qwf Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF.
Import Qfp Qjd Qjt Qaqt QjS QAk Qkh Qc4 QaX QgU QbX Qfq Qa7 Qa3 QnV QK1.
Import QaI QaF FrameIterationWork.
Import Qau QUg QtQ Qha QaT Q6q.
Import Qgq QbO QiY.
Import Qy8 QaCo Qof QhC.
Import QacZ QIs.
Import ReachReturning Q0g.
Import Qa6 Qdu QaN QO7.
Import ProtectedGlobal Qgv.
Import Qbd QyQ.
Import ReachKey.
Import QG QhK QT QU Qke QaP QDC QaMp QJ Qzs Qab.
Import QN QQ QbS7 QCE Qao QbS8 Qbr Qa5 QaR.
Import BBCall Qhr.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition Ym4(start:state 64 HostMemory.HostMemory)lower:=forall head,reached QG.entry_call start driver head ->lower<=clock head ->exists bs pl rows n bo arr tx log builder msg fence first,mapped head/\YmJ bs pl rows n bo arr tx log builder msg fence first head/\ (forall s t,reached driver head Ybq s ->Ya s(strlit "done")(n2w 1) ->evaluate(Ybq,s)=(None,t) ->~Ya t(strlit "go")(n2w 0) ->lower<=clock t ->YmJ bs pl rows n bo arr tx log builder msg fence first s ->YmJ bs pl rows n bo arr tx log builder msg fence first t) /\ (forall s t(op:word 8),reached driver head Yz s ->eval s Yar=Some(ValWord(w2w op)) -> ~Yf5p s op ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YmJ bs pl rows n bo arr tx log builder msg fence first s ->YmJ bs pl rows n bo arr tx log builder msg fence first t) /\True.
  End Qg8.
Module QbSF.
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
Import QdJ QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qdu QaJ.
Import Qoj SiteTracker QbO QwG.
Import Qxp QUQ QPW QhK QT Qao Qob QJ Qab Qcf QN QG Qjd Qjt QQ Qah Qaq Qng QjS.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbO Qaq QJ QN QG Qao QjS QcK.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qcf Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS QQ Qdu QG QJ QN QT Qaq QUQ Qao Q9b QnL QbQi QPW.
Import list.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import Qfx Qcf.
Import QbO.
Import QT QN Qbd QaP Qao QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qaq QaF Qa6 QDw QtQ Qwf Qa3 QbF QPa Qgi Qkh Qbr QG QaR Qah Qj5 Qa5 Qer QaJ QAD Q5S.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo Qpc.
Import Q1p Qfx QZE QcK QG QQ QT QN QJ Qah Qab QFK Qxe Qaq.
Import Q8S FrameIterationWork Qer QaF Qgi QaI Qao Qbd.
Import Relations.
Import Qbr QaJ Qa5 FrameIterationWork Qer Qa3 QaR QaI.
Import panSem.
Import QbF Qao Qa3 Qab.
Import lemmas.
Import QT QN QQ QdP.
Import asm.
Import Qp5 Qa6 QlW.
Import QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5.
Import FrameIterationWork.
Import Qzs Qn2.
Import QT QN QQ Qao Qa3 QnV Qa6 Qah QG QJ.
Import ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs Qaq QCE.
Import Qbr.
Import finite_map alist.
Import QN QT QJ QO2 QG QPC Qof Qaq Qsu QbJ Qao QBm QQ Qcw Qr6 Qj5 QUU QEN.
Import QdJ Qa5 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QaR QfC.
Import Qa3 Qgi.
Import Qaq ProtectedGlobal.
Import QaJ Qke QiY QN QQ QT QJ.
Import alist.
Import panProps.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qva Qah Qke Qaq QBE Qsu Qy8 QaJ Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI Qc7 QT Qao QN QQ QuP Qbd QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx.
Import Qbs QaF QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QgA QV5.
Import BBCopy.
Import Qj6 Qdu QG QpX.
Import QRT QyY QQ ProtectedGlobal Qat.
Import Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import QT QN Qbd Qao QaI QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK Qaq.
Import QtQ.
Import QQ3.
Import QPR QTG QE7 Qr6 Qzs Qj6 Qke QT QN Qbd QaP Qao.
Import Qer QaI QaF FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qaq.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qah QaJ QcB Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QMR QNE Qj5 Qcf QdJ Qc7 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qat Qha.
Import Qiq QSz QaT QjZ QRp QRT Qbs.
Import QbY QuP.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 QqW Qws QoA Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg QbR1.
Import QRs QcB.
Import Qeg.
Import Q73 QbRb.
Import Qada.
Import Qom QaMh QCy QAm.
Import Qdu QcK Qaqp QwG.
Import QPR SiteTracker QE7 QeN Qr6 Qzs.
Import Qau Qke QiV QTG Qbr Qof QaX QaJ Qgq QGW.
Import Q4O.
Import QyQ Qbd.
Import FrameIterationWork Qer.
Import Qvv.
Import ProtectedGlobal.
Import QaF QaI Qcf QdJ QG Qah Qaq Qc7 QPh QD2 QaP.
Import QDw Qwf Qa5 Qgi QtQ Q8C QbJ Qcw Qa3 Qj5 QbF Qab QdP QlW.
Import QaR QfC Qqm QJ.
Import Qbb Qao Qa6 QN QT Qnr QQ.
Import QQ Qab Q2b QPh.
Import SourceAllocation.
Import QD2 Qa3.
Import QbF.
Import QUR QkI.
Import ProtectedGlobal.
Import QhC QAk Qlf QeN QQ QiQ QtQ Qom QmF Qwf QaF Qgi Qab.
Import Qbb SiteTracker.
Import QaN.
Import QeN Q1B.
Import QlW QjF.
Import Qcf.
Import QaP Qa6.
Import QBm MessageFields.
Import Qxp Qjt Qjd QjS.
Import QD2 Q2b QkI QRx Qwf.
Import QAk QbF Qng QPW.
Import QtQ Qbr QbO.
Import Qn2 QfJ Qgi Qa5 Q8R QZ6 QgA QmF QV5.
Import SiteTracker.
Import Qj5.
Import FrameIterationWork Qbd QaF.
Import Qa9F Qa3 Qao QEN Qa3D.
Import QbF4 QbY QSX.
Import Qh8 Qhl QbJ Qbb Qha.
Import Qat.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QQ QaX Qaq Qah QaT QG QgU QaJ QbX Qab Qau Qfq Qa7 Qbs.
Import Ast HostMemory.
Import QIs Qadt.
Import Qha.
Import Qnr Qau Qa7.
Import QaP QhS Qeg Qms Qhi Qgq Qj0 Qh8 QaT.
Import QG QaN Qab QbO.
Import QaI QaJ Qaq Qc4 Qke QUR Qbs Qlf QeN QmF Qom.
Import QAk.
Import Qah QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QN QT Qao QQ Qa6 Qgi QtQ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qg1 Qmo Qpc.
Import QZ6.
Import QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm QiQ Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom.
Import QbDU QV5.
Import Qnr QlW.
Import Qiq.
Import QD2 Qr6.
Import Qbs QhS Qbb.
Import QbJ QXi QadT Qwf Qgi QbCA.
Import QbD4 QfJ QkI QbF.
Import Qfp Qjd Qjt Qaqt QjS QAk Qkh Qc4 QaX QgU QbX Qfq Qa7 Qa3 QnV QK1.
Import QaF FrameIterationWork.
Import QbA8 Qn2 Qau QUg QtQ Qha QaT Q6q.
Import Qgq QbO QiY.
Import Qy8 QaCo Qof QhC.
Import QacZ QIs.
Import ReachReturning Q0g.
Import Qa6 Qdu QaN QO7.
Import ProtectedGlobal Qgv.
Import Qbd QyQ.
Import ReachKey.
Import QhK Qke QaP QDC QaMp Qzs.
Import QQ QbS7 QCE Qao QbS8 Qbr Qa5 QaR.
Import QbC7 QbC6 Qcw.
Import Q8R QlY Qah QbCJ Qab QT.
Import QdJ QaJ QcB QaI Qaq QJ Qc7 Qcf QN QG.
Import BBCall Qhr QbC9 QbCX QbCD QbC5.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem Yg9q {F}(start en:state 64 F):panSem.code start=Yi ->reached QG.entry_call start Yb5r en ->exists x y,clock en<clock x/\clock en+1<=clock y/\reached QG.entry_call start Yce x/\evaluate(start_call,x)=(None,y) /\ Yl en=Yl y.
Proof.
intros Code R;destruct driver_origins_checked as((D&P) & (D1&P1) & (D2&P2)).
destruct(Ygd _ _ _ D P QG.entry_call start en Yb5r Code eq_refl eq_refl R eq_refl)as(p&u&At&Edge& [Bad|(f&args&ls&rt&N&Call&Enter& ->)]);[discriminate Bad|].
assert(Tick:clock u<>0)by(destruct Enter as(vs&A&L&T);exact T).
unfold Yb5t in N;apply bool_decide_spec in N;subst f.
assert(I:Yb5u p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity. }
destruct(Ygd _ _ _ D1 P1 QG.entry_call start u p Code eq_refl eq_refl At I)as(q&v&Prev&Link& [T|(f&a&l&sh&Bad&_) ]);[|discriminate Bad].
apply Yb61 in T;subst q.
assert(S:u=v).
{ unfold YpA in Link;inversion Link;subst;[reflexivity|discriminate I]. }
subst u.
destruct(Ygd _ _ _ D2 P2 QG.entry_call start v YpA Code eq_refl eq_refl Prev eq_refl)as(q&x&Init&Before& [T|(f&a&l&sh&Bad&_) ]);[|discriminate Bad].
pose proof(YBs _ _ _ _ Before)as Earlier.
apply Yb62 in T;subst q;unfold Yce in Before;inversion Before;subst.
exists x,v;split;[change(clock v-1<clock x);lia|].
split;[change(clock v-1+1<=clock v);lia|].
split;[exact Init|split;[assumption|reflexivity]].
Qed.
Lemma leaf64 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(op:word 8)bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->w2n op=64 ->eval s Yar=Some(ValWord(w2w op)) ->YmJ bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->YmJ bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site Byte Fetch(ev&rec&a&b&Fr&Lo&Gap&L)Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
assert(Op:w2w op=(n2w 64:word 64))by(unfold w2w;now rewrite Byte).
rewrite Op in Fetch.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(YfHq start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr t _ ancestor_byte_checked Fetch Lo Gap L Call).
Qed.
Lemma leaf74 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(op:word 8)bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->w2n op=74 ->eval s Yar=Some(ValWord(w2w op)) ->YmJ bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->YmJ bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site Byte Fetch(ev&rec&a&b&Fr&Lo&Gap&L)Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
assert(Op:w2w op=(n2w 74:word 64))by(unfold w2w;now rewrite Byte).
rewrite Op in Fetch.
destruct(Y7G input ctxt s0 k s D Site)as(block&ws&B&W&Fit).
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in B;injection B as<-.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(YfHx start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr ws W Fit t _ blobbasefee_checked Fetch Lo Gap L Call).
Qed.
Lemma leaf8 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(op:word 8)bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->w2n op=8 ->eval s Yar=Some(ValWord(w2w op)) ->YmJ bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->YmJ bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site Byte Fetch(ev&rec&a&b&Fr&Lo&Gap&L)Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
assert(Op:w2w op=(n2w 8:word 64))by(unfold w2w;now rewrite Byte).
rewrite Op in Fetch.
destruct(Y7G input ctxt s0 k s D Site)as(block&ws&B&W&Fit).
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in B;injection B as<-.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(YfI9 start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr ws W Fit t _ addmod_byte_checked Fetch Lo Gap L Call).
Qed.
Lemma Yg9r i:List.In i YfH2 ->i<>231%nat ->i<>232%nat ->~List.In(N.of_nat i)YfHK ->N.of_nat i<>92 ->N.of_nat i<>64 ->N.of_nat i<>74 ->N.of_nat i<>8 ->List.In i YfIA.
Proof.
intros I H1 H2 Ha H92 H64 H74 H8;cbn[YfH2 List.In]in I.
repeat destruct I as[<-|I];try contradiction.
all:first[exfalso;first[congruence|apply Ha;vm_compute;tauto|apply H92;reflexivity|apply H64;reflexivity|apply H74;reflexivity|apply H8;reflexivity] |vm_compute;repeat(first[left;reflexivity|right])].
Qed.
    End QbSF.
Module QbSG.
Import Qe8 Qhr Qbi QbC Qar QaC Qac Qad.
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
Import Q9v QZ6 Qay QyX QZ.
Import QbSF QajK Qeq Qaji Qbv.
Theorem Yg9s input ctxt s0 k a out bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 64)) ->YeT a bs pl rows n bo arr tx log builder msg fence first ->YmJ bs pl rows n bo arr tx log builder msg fence first a ->evaluate(Yz,a)=(None,out) ->YeT out bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site Fetch Ix Warm Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Site)as M.
pose proof Warm as(ev&rec&ca&cb&Fe&Low&Gap&St&Rp&_).
pose proof Rp as(hp0&_&_&_&Hp0&Al&Hi0&BT&TF&FM&MF&FH&Bs&Ts&_).
change(w2n Yy)with scratchStart in Hi0.
pose proof(YfN input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yy)with scratchStart;lia))as(Ok1&Ok2).
destruct(YfLI start a out ev rec(n2w 64)bs Ms Site ancestor_byte_checked Fetch Fe Low Gap St Bs ltac:(lia)Call)as(_&Keys&W).
assert(Next:Yn out hp0)by(unfold Yn;rewrite Keys by(cbn;auto);exact Hp0).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
destruct(QbSF.leaf64 input ctxt s0 k a out(n2w 64)bs pl rows n bo arr tx log builder msg fence first D Site eq_refl Fetch Warm Call)as(_&_&_&_&_&_&_&_&New&_).
destruct Ix as((_&Cache&Idx) &Order).
split;[split;[exact New|split]|].
- set(lo:=(bs+n2w 72)%w).
assert(Bound:w2n lo=w2n bs+72)by(unfold lo;apply Yo;pose proof(w2n_lt hp0);lia).
apply(YdbH a out hp0 hp0 lo tx(YD bs)Cache Hp0 Next(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)Dom Byte).
intros x L H;apply W;lia.
- apply(YdZe a out bs pl rows n bo arr tx log builder msg fence first hp0 hp0 Rp Idx Hp0 Next(N.le_refl _)Dom Byte).
+unfold Yj;apply W;rewrite Yo by(pose proof(w2n_lt hp0);lia);lia.
+unfold Yj;apply W;rewrite Yo by(pose proof(w2n_lt hp0);lia);lia.
+intros base off q Which Slot Row Away b len x Seg[L E].
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcF a hp0 _ _ _ _ Rep Base Str b len Seg)as(FloorB&Size&Roof).
assert(P:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold Ybz;right;right;right;right;right;auto. }
specialize(Away _ _ b len P Seg);unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;apply W;lia.
- assert(Slots:forall i,i+8<=176 ->Y8(memory out)msg i=Y8(memory a)msg i).
{ intros i Fit;unfold Y8;rewrite W;[reflexivity| |];rewrite Yo by(pose proof(w2n_lt hp0);lia);lia. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Order.
Qed.
End QbSG.
Module QbSH.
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
Import QbEE Qay Qaz0 QyX QyM Qgb Qag Qbx Qa8.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydu Yz=true.
Proof. vm_compute;reflexivity. Qed.
Import Qey QUA Qar Qe8 Qad Qae.
Import QlE QhH QaC Qhr.
Import ListNotations.
Theorem Yg9t input ctxt s0 k a out bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 92)) ->YeT a bs pl rows n bo arr tx log builder msg fence first ->YmJ bs pl rows n bo arr tx log builder msg fence first a ->evaluate(Yz,a)=(None,out) ->YeT out bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site Fetch Ix(ev&rec&ca&cb&Fe&Low&Gap&St&Rp&_)Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Site)as M.
pose proof Rp as(hp0&_&_&_&Hp0&Al&Hi0&BT&TF&FM&MF&FH&Bs&Ts&_).
change(w2n Yy)with scratchStart in Hi0.
pose proof(YfN input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yy)with scratchStart;lia))as(Ok1&Ok2).
destruct(YLx input ctxt s0 k a D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u R;destruct(YkZ input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(YD bs)+52<=scratchStart)by lia.
destruct(Y8P input ctxt s0 k a out ev rec kb(YD bs)D Site Fetch Fe Low Gap St Kb Sk KF SF Call)as(_&Keys&Wint).
destruct(YBT a bs pl rows n bo arr tx log builder msg fence first Ix)as(h&old&fresh&warm&L).
pose proof(proj1 L)as Layout.
pose proof(proj1 Layout)as Ptr;unfold Yn in Ptr;rewrite Hp0 in Ptr;injection Ptr as<-.
assert(Next:Yn out hp0)by(unfold Yn;rewrite Keys by(cbn;auto);exact Hp0).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
refine(proj2(YdeA a out bs pl rows n bo arr tx log builder msg fence first hp0 hp0 old fresh warm L Next Al(conj(N.le_refl _)Hi0) (Keys(strlit "bs")ltac:(cbn;auto)) (Keys(strlit "ts")ltac:(cbn;auto))Dom Byte _)).
intros x Cell.
pose proof(YJf a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout x Cell)as Below.
pose proof(YtT a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout x Cell)as Above.
apply Wint;[split;[right;lia|]|lia].
destruct Cell as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YA in C;try lia.
pose proof Layout as(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_).
destruct(proj1 Group r I)as(_&Away).
assert(Key:YS bs pl rows n bo arr tx log builder fence first(YD bs)64)by(left;apply QhH.active_key_region).
specialize(Away _ _ b len Key Seg);unfold YU in Away;lia.
Qed.
End QbSH.
Module QbSI.
Import Qam Qat QbRt Qcn QbF QaG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaG QaI QJ QY Qa5 FrameIterationWork Qb8 Qap QaA QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qac QbU FrameIterationWork Qaj.
Import Parameters.
Import SourceSemantics.
Import QbRv QbR Q3U Qhv Qa3 Qcs Qbr Qbd Qaa QaF QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import QnD QbRv Qru QbF QuZ Qlk Qa5 QpS Qd5 Qgi Qnf QeK QbQy Qnn.
Section Stable.
Context(start:state 64 HostMemory.HostMemory)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(YfY start bs pl rows n bo arr tx log buf address msg fence first lo).
  Definition Yg9u(code:N)(en:state 64 HostMemory.HostMemory):Prop:=forall u root stack ev rec tail l,reached QG.entry_call start Yz en ->eval en Yar=Some(ValWord(n2w code)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->Ycx en bs tx msg fence first((ev,rec)::tail) ->Yg8Z en bs tx msg fence first ->evaluate(Yz,en)=(None,u) ->Ycx u bs tx msg fence first((ev,rec)::tail) /\ (exists l',xinv ev rec tail l' u) /\Yd9 en u ev rec/\ Yg8Z u bs tx msg fence first/\ forall parent prev,List.In(parent,prev)tail -> (forall b len,YcK u parent b len ->YcK en parent b len) ->packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->packet_live u u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo.
Definition Yg9v(code:N):Prop:=forall en,Yg9u code en.
Lemma Yg9w head x y j pc(b:word 8):mapped start ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Head(dec_clock x) ->source_work YF YR(dec_clock x)=Some j -> ~YbE(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b)) ->Yg9u(w2n b)(Ybg(YaX(dec_clock x))pc) ->Head y.
Proof.
intros M At Past On Step Live W NC Pc Fetch Handle.
assert(Loop:reached QG.entry_call start Yb7 x)by exact(reached_trans _ _ _ _ _ _ At(Yck head x Past)).
destruct(Ye8 x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Yka _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct Live as(Rd&Witness&Sep).
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&_).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaI(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &_).
pose proof(CR ev rec tail Cs)as Cc.
destruct(YlL(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(YgI(dec_clock x)pc pc b byte Pc Pc Fetch B0)as Eq.
set(en:=Ybg(YaX(dec_clock x))pc)in*.
assert(Bn:eval en Yar=Some(ValWord(n2w(w2n b))))by(change(eval en Yar=Some(ValWord(n2w(w2n byte))))in B0;rewrite<-Eq in B0;exact B0).
assert(Men:mapped en)by exact Mx.
assert(Xen:xinv ev rec tail l en)by exact(Ygw(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs).
assert(Cen:Ycx en bs tx msg fence first((ev,rec)::tail))by exact(Yi3(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Cc).
destruct(Handle u root stack ev rec tail l Site Bn Men Nest Xen Cen(owned_packet_frame(dec_clock x)en _ _ _ _ _ eq_refl Witness)Call)as(Cu& (ly&Xu) &Ob&Owned&Protect).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(MG:Yx y=Yx u)by exact(f_equal(@Yx _)End).
assert(Cy:Ycx y bs tx msg fence first((ev,rec)::tail))by exact(Yi3 u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail ly y)by exact(Ygw u y root stack ev rec tail ly Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:Yd9(dec_clock x)y ev rec)by(intros a Cond;change(memory(Yl y)a=memory(dec_clock x)a);rewrite End;exact(Ob a Cond)).
split;[exact(YfW8 start(dec_clock x)y ev rec tail ly bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].
destruct(YWY start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp&_).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End Owned). }
intros e r tail'(E&R&Ch).
pose proof(proj1(proj1 Xy))as(Et&Crt&_).
unfold YE in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(Ymq y ev rec _ Sp _ Ch)as Agree;injection Agree as<-.
apply(Yg8e u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
pose proof(Yg8e(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Sep ev rec tail Cs))as Earlier.
intros parent prev I.
destruct(Ymt _ _ _ _ _ Nest parent prev I)as(Above&Fp).
assert(Hi:YpO en u ev).
{ pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros a Xhi;apply Ob;split;[right;exact Xhi|].
intro Ex;subst a;rewrite Yo in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Protect parent prev I(Y3U en u ev parent prev Hi Fp Above(proj1(proj2(proj1(proj2 Xen)))parent prev I)) (Earlier parent prev I)).
Qed.
End Stable.
End QbSI.
Module QbSJ.
Import QcM Qcn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaI QJ Qa5 FrameIterationWork Qap QaA QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Qah Qbr Qbd QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qa5 QbI Qas Qcj Qai Qaw Qcs QY.
Import Qam Qaf Q5P BBPc Qoy Qk8 QlQ Qao Qaq Qb8 QJ QaF QbU Qac Qcn QbZ.
  Lemma Yg9x input ctxt s0 k lower head x y j pc0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j -> ~YbE(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc0 ->let a:=Ybg(YaX(dec_clock x))pc0 in(forall u,reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->mapped a ->Y7 a ->forall ev rec,YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YdL a u ev rec/\Yad u ev) ->YbX start y.
Proof.
intros D start U P At Past On Run Cut Bx W NC P0 a Handle.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C1.
pose proof(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)as C2.
assert(M:mapped start)by(split;[exact C1|exact C2]).
pose proof(QY.reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
destruct(Qb8.Ye8 x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(Yg4P _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(pc&u&Pc&Site&Body&Ey)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done&Fm&FinRun& ->).
destruct(YaD YF Ybq mid)as(j' &J').
apply(YCe(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
pose proof(Yma start x Yb7 lower M(Yab _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(subst y;exact Cut).
assert(Init:Yg4D(w2n fp)(globals(Ybg(YaX(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybg(YaX(dec_clock x))pc)p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y7 s).
{ intros p s args Sub Here Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg4C start s p lower M(Yab _ _ _ D)U P Al(QY.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg4K _ u(w2n fp)lower None(YJ _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
subst y;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
rewrite P0 in Pc;injection Pc as<-.
exact(Yg52 start x y u _ Bx Run Ey P2(Handle u Site Body(path_mapped _ _ _ _ M Site)Arena)).
Qed.
End QbSJ.
Module QbSK.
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
Import Qvk Qae Qnn QaL Qey Qb9H QPQ QDz Qbi Qcv QaE Qm4 Qau Qar QbQy QvH Qad.
  Lemma Y5U {F}(s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L -> (forall r,List.In r L ->Yau(YcK s parent)r) ->packet_live s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior& (rn&N&Cap&Dir&T&Rt&O&Ext&Cv) &Floor)Apart.
exists prior;split;[exists rn,L;exact(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj Ext Cv)))))))|].
split;[exact Floor|].
intros hp r H Ready Reg.
destruct(Cv _ Reg)as(q&I&E).
destruct Rt as(h&old&fresh&warm&Lay).
pose proof(proj1(YDQ s bs pl rows n bo arr tx log builder msg fence first L q Ext I h old fresh warm Lay))as Rq.
assert(q=r)by exact(Ya8 s h hp q r Rq Ready E);subst q;exact(Apart r I).
Qed.
Import Qbk Qde QaT QbA Qa0 QZ Qaa.
  Lemma Yg9y {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:YgV s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall row,List.In row(block_rows++[YaJ]) ->Yj t bs(record_offset row)=Yj s bs(record_offset row)) -> (forall a,YA tx 72 a ->memory t a=memory s a) -> (forall a,YA msg 176 a ->memory t a=memory s a) -> (forall r b len a,List.In r((old++fresh)++warm) ->YV r b len ->YA b len a ->memory t a=memory s a) ->YgV t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm.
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
apply(Yls s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
exact(Keep r b len a I Seg Word).
Qed.
Theorem Yg9z {F}(s t:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop:packet_live s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall row,List.In row(block_rows++[YaJ]) ->Yj t bs(record_offset row)=Yj s bs(record_offset row)) -> (forall a,YA tx 72 a \/YA msg 176 a \/YA log YP a ->memory t a=memory s a) -> (forall b len a,w2n bs+80<=w2n b ->w2n b+len<=w2n hp ->YA b len a -> (forall base size,YS bs pl rows n bo arr tx log builder fence first base size ->YU base size b len) ->memory t a=memory s a) -> (forall b len,YcK t parent b len ->YcK s parent b len \/w2n hp<=w2n b) ->packet_live t t parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Live H Pt At Span Before After Dom Byt Keys Fields Keep Segments Alloc.
destruct(YMC s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live)as(L&Rows&Apart).
pose proof Rows as(prior& (rn&_&_&_&_& (hq&old&fresh&warm&Lay) &_&Ext&_) &_).
change(YgV s bs pl rows n bo arr tx log builder msg fence first hq old fresh warm)in Lay.
pose proof(Yde s hp hq H(proj1 Lay))as E;subst hq.
pose proof Lay as(_&_&_&_&TX&FM&MF&FH&_).
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
assert(Row:forall r,List.In r(L++(old++fresh)++warm) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r I b len a Seg Cell.
pose proof(Yf27 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext I Seg).
destruct(proj1(proj1 Gr r I))as(B&W&Wide&Rep).
destruct(YcF s hp _ _ _ _ Rep B Wide b len Seg)as(_&_&End).
apply(Segments b len a);[assumption|exact End|exact Cell|].
intros base size Own;exact(proj2(proj1 Gr r I)_ _ _ _ Own Seg). }
assert(Layt:YgV t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(Yg9y s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt At Span(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byt Fields).
- intros a C;apply Keep;now left.
- intros a C;apply Keep;right;now left.
- intros r b len a I;exact(Row r(in_or_app _ _ _(or_intror I))b len a). }
apply(Y5U t parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L).
2:{ intros r I b len c k A Seg;destruct(Alloc b len A)as[Old|New];[exact(Apart r I b len c k Old Seg)|].
destruct(proj1(YDQ s bs pl rows n bo arr tx log builder msg fence first L r Ext I hp old fresh warm Lay))as(B&W&Wide&Rep).
destruct(YcF s hp _ _ _ _ Rep B Wide c k Seg)as(_&_&End);right;lia. }
apply(Yf1y s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L Rows Lay Layt(proj1 Span)After Dom Byt Keys).
- intros a Cell;apply Keep;now left.
- intros a Cell;apply Keep;right;now right.
- intros _;split.
2:{ intros r I;apply(Row r);apply in_app_or in I;apply in_or_app;destruct I as[I|I];[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:Ydc t stop(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(Yls s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;exact(Row r I b len x Seg Cell). }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Yde t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybj t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybj t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yy3 t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yy3 t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yy3 t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
Theorem packet_interval {F}(s t:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop:packet_live s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) -> (forall b len,YcK t parent b len ->YcK s parent b len \/w2n hp<=w2n b) ->packet_live t t parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Live H Pt At Span Before After Dom Byt Keys Keep Alloc.
pose proof Live as(prior& (rn&L&_&_&_&_& (hq&old&fresh&warm&Ptr&_&_&_&Tx&FM&MF&FH&_) &_) &_).
pose proof(Yde s hp hq H Ptr)as E;subst hq.
apply(Yg9z s t parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop Live H Pt At Span Before After Dom Byt Keys);[| | |exact Alloc].
- intros row I.
assert(R:record_offset row+8<=80)by(apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]).
unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros a C;apply Keep;unfold YA in C;lia.
- intros b len a Lo Hi C _;apply Keep;unfold YA in C;lia.
Qed.
End QbSK.
Module QbSL.
Import QT Qad QbRt.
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
Import Qb4n Qfb Q9v QZ6 QbEE Qay Qaz0 QyX QyM Qgb Qag Qbx Qa9 Qbk Qde QaT QZ Qao QkI Qd3 QrL QbZ QSb Qai Qa8.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydu Yz=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgA0 op:op=64 \/op=92 ->YTH(n2w op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Theorem YgA1 input ctxt s0 k sys lower bs log:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n(YD bs)+64<=w2n log.
Proof.
intros D start Sys Time U P Bs J.
destruct(YeVj input ctxt s0 k sys lower D Sys Time U P)as(key&log0&bo&Gap&Hi&Bo&G).
destruct(YId input ctxt s0 k sys D Sys)as(bs' &Bs' &K).
rewrite Bs in Bs';injection Bs' as<-.
destruct(G _ _(reached_root _ _))as(J0&_&S1);destruct(K _ _(reached_root _ _))as(_&S2).
rewrite J in J0;injection J0 as<-;rewrite S2 in S1;injection S1 as<-;exact Gap.
Qed.
  Theorem lookup_effects input ctxt s0 k(a out:state 64 HostMemory.HostMemory)ev rec op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a -> (op=64 \/op=92) ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Yg8Z a bs tx msg fence first ->evaluate(Yz,a)=(None,out) ->Yal bs tx/\ (forall k,List.In k Yi7 ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\ (forall row,List.In row(block_rows++[YaJ]) ->Yj out bs(record_offset row)=Yj a bs(record_offset row)) /\ (forall hp,Yn a hp ->forall addr,w2n bs+80<=w2n addr ->w2n addr+8<=w2n hp -> (w2n addr+8<=w2n(YD bs) \/w2n(YD bs)+64<=w2n addr) ->memory out addr=memory a addr).
Proof.
intros D start Site Cases Fetch M Fe Gap Sx(P&Rp&Pfx&Pk)Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YcS a ev rec Sx)as Low.
pose proof Rp as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&Ts&_).
change(w2n Yy)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
pose proof(YfN input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yy)with scratchStart;lia))as(Ok1&Ok2).
split;[exact(conj Ok1 Ok2)|].
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
destruct Cases as[->| ->].
- pose proof ancestor_byte_checked as Check.
destruct(YfLI start a out ev rec(n2w 64)bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_&Keys&Wint).
split;[exact Keys|split].
2:{ intros hp Hp addr A1 A2 _;unfold Yn in Hp,Hp0;rewrite Hp0 in Hp;injection Hp as<-;apply Wint;lia. }
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
intros row In;unfold Yj.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yi9 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yo;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(Cls:YmL ev rec x).
{ pose proof Fe as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf.
split;[left;lia|intros i I E;apply(f_equal(@w2n 64))in E;rewrite Yo in E by(cbn in I;change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I;intuition lia]. }
assert(Hd:Ye3 ev rec x).
{ pose proof Fe as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
split;[intros i I E;apply(f_equal(@w2n 64))in E;rewrite Yo in E by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I;intuition lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rm:w2n x<w2n bs+56 \/w2n bs+72<=w2n x)by lia.
assert(Bx:YuM a ev x)by(intros b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;left;lia).
exact(YfLF start a out ev rec x bs(n2w 64)Ms Site Check Fetch Fe Gap Cls Hd Bs Lb Rm(conj Sx(conj Bx eq_refl))Call).
- destruct(YLx input ctxt s0 k a D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u R;destruct(YkZ input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(YD bs)+52<=scratchStart)by lia.
destruct(Y8P input ctxt s0 k a out ev rec kb(YD bs)D Site Fetch Fe Low Gap(proj1 Sx)Kb Sk KF SF Call)as(_&Keys&Wint).
split;[exact Keys|split].
+intros row In;unfold Yj.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yi9 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yo;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(Kx:YUK kb(YD bs)x)by(split;[right|left];lia).
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x Kx X8).
+intros hp Hp addr A1 A2 A3.
unfold Yn in Hp,Hp0;rewrite Hp0 in Hp;injection Hp as<-.
assert(Kx:YUK kb(YD bs)addr)by(split;[right|];lia).
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr Kx X8).
Qed.
End QbSL.
Module QbSM.
Import Base Classical.
Import words.
Import Qb4n Q3U Q8R QLH.
Open Scope N_scope.
Lemma YgA2(b:N):List.In b YfWA ->YfHG(n2w b)=true/\Y1X(n2w b)=true/\YTH(n2w b)=true.
Proof. intros[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;repeat split;reflexivity. Qed.
End QbSM.
Module QbSN.
Import QcM QbRt Qcn QaE QbF QaG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaG QaI QJ QY Qa5 FrameIterationWork Qb8 Qap QaA QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qac QbU FrameIterationWork Qaj.
Import Parameters.
Import SourceSemantics.
Import QbRv QbR Q3U Qhv Qa3 Qah Qcs Qbr Qbd Qaa QaF QQ Qae.
Local Opaque evaluate Yi dispatcher guestAst.
Import QfI QbRu QnD Qb4n QwR Qfb QbRv QbZ Qru QbF Qb9 QfJ QuZ QU6 QUt QOr Qlk Qa5 QpS Qd5 Qgi Qnf QbRx QeK.
Theorem YgA3 {F}(s t:state 64 F)ev rec tail root stack(op:word 8)bs pl rows n bo arr tx log buf address msg fence first lo:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YeqW op ->YTH(w2w op)=true ->Yd9 s t ev rec ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->YaB s ev rec ->Yzu s tail ->evaluate(Yz,s)=(None,t) ->Y2C s tail bs pl rows n bo arr tx log buf address msg fence first lo ->Y2C t tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After Price Check Obs Fetch M N Exec Tl Run Sep p r I.
pose proof(Sep p r I)as Live.
pose proof Live as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Exec)as Low.
destruct(YGE s t ev rec hp op(or_introl Price)Fetch M Fr Low Gap(proj1 Exec)H Max Run)as(_&K&W).
destruct(Ymt _ _ _ _ _ N p r I)as(Above&Fp).
assert(Hi:YpO s t ev).
{ pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros x X;apply Obs;split;[right;exact X|].
intro Ex;subst x;rewrite Yo in X by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(YTN s t _ M Fetch Check Run)as J.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Yg8c bs pl rows n bo arr tx log buf address msg fence first lo s t p hp hp Live); [|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After|].
- constructor;[exact H|unfold Yn;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact D|exact B|exact W].
- intros b len U;left;exact(Y3U s t ev p r Hi Fp Above(Tl p r I)b len U).
Qed.
Definition YgA4 {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=YfY start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->Head(dec_clock x) ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->YfW9(dec_clock x)y j ->Head y).
Theorem YgA5 input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->YgA4 start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yg8q start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start Before After At Next x y j Past On Step Active Time Live Bx W Un.
destruct(classic(YbE(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W(or_introl Clean))|].
destruct Un as[Clean|(pc&b&Pc&Fetch&Bad)];[contradiction|].
destruct(classic(w2n b=53 \/w2n b=86 \/w2n b=87))as[Cases|Other].
2:{ apply(Next x y j Past On Step Active Time Live Bx W);right;exists pc,b;tauto. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Loop:reached QG.entry_call start Yb7 x)by exact(reached_trans _ _ _ _ _ _ At(Yck head x Past)).
destruct(Ye8 x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Yka _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct Live as(Rd&Witness&Sep).
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&_).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaI(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &_).
pose proof(CR ev rec tail Cs)as Cc.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YlL(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(YgI(dec_clock x)pc pc b byte Pc Pc Fetch B0)as Eq.
set(en:=Ybg(YaX(dec_clock x))pc)in*.
assert(Men:mapped en)by exact Mx.
assert(Xen:xinv ev rec tail l en)by exact(Ygw(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs).
assert(Cen:Ycx en bs tx msg fence first((ev,rec)::tail))by exact(Yi3(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Cc).
assert(Test:w2n byte=53 \/exists c,w2n byte=YGu c).
{ rewrite<-Eq;destruct Cases as[H|[H|H]];[now left|right;exists false;exact H|right;exists true;exact H]. }
assert(Price:YeqW byte)by(unfold YeqW;tauto).
assert(Key:YTH(w2w byte)=true).
{ change(YTH(n2w(w2n byte))=true);apply YerI;lia. }
assert(Post:Ycx u bs tx msg fence first((ev,rec)::tail) /\xinv ev rec tail l u/\Yd9 en u ev rec).
{ change(eval en Yar=Some(ValWord(n2w(w2n byte))))in B0.
destruct Test as[D53|(c&Bc)].
- rewrite D53 in B0.
exact(conj(YfKt input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site B0 Men Nest Xen Call Cen) (conj(YfKw input ctxt s0 k en u root stack ev rec tail l D Site B0 Men Nest Xen Call) (proj2(YfKN input ctxt s0 k en u ev rec D Site B0 Men Fr Gap(proj1 Xen)Call)))).
- rewrite Bc in B0.
exact(conj(YfKV c en u root stack ev rec tail l bs tx msg fence first B0 Men Nest Xen Call Cen) (conj(YfKZ c en u root stack ev rec tail l B0 Men Nest Xen Call) (proj2(YfJO c en u ev rec B0 Men Fr Gap(proj1 Xen)Call)))). }
destruct Post as(Cu&Xu&Ob).
assert(MG:Yx y=Yx u)by exact(f_equal(@Yx _)End).
assert(Cy:Ycx y bs tx msg fence first((ev,rec)::tail))by exact(Yi3 u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail l y)by exact(Ygw u y root stack ev rec tail l Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:Yd9(dec_clock x)y ev rec)by(intros a A;change(memory(Yl y)a=memory(dec_clock x)a);rewrite End;exact(Ob a A)).
split;[exact(YfW8 start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].
destruct(YWY start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp&_).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End(Yg8a en u bs tx msg fence first ev rec byte Price B0 Men Fr Gap L Call(owned_packet_frame(dec_clock x)en _ _ _ _ _ eq_refl Witness))). }
intros e r tail'(E&R&Ch).
pose proof(proj1(proj1 Xy))as(Et&Crt&_).
unfold YE in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(Ymq y ev rec _ Sp _ Ch)as Agree;injection Agree as<-.
apply(Yg8e u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
apply(YgA3 en u ev rec tail root stack byte bs pl rows n bo arr tx log buf address msg fence first lo Before After Price Key Ob B0 Men Nest(proj1 Xen)(proj1(proj2(proj1(proj2 Xen))))Call).
exact(Yg8e(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Sep ev rec tail Cs)).
Qed.
End QbSN.
Module QbSO.
Import QcM Qat QbRt Qcn QaE QbF QaG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaG QaI QJ QY Qa5 FrameIterationWork Qb8 Qap QaA QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qac QbU FrameIterationWork Qaj.
Import Parameters.
Import SourceSemantics.
Import QbRv QbR Q3U Qhv Qa3 Qah Qcs Qbr Qbd Qaa QaF QQ Qae.
Local Opaque evaluate Yi dispatcher guestAst.
Import QnD Qb4n Qfb QbRv Qru QbF QuZ Qlk Qa5 QpS Qd5 Qgi Qnf QeK QbSK QbSM QbSN QbED QyS QaQ QnA QlY.
Definition YgA6 {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=YfY start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->Head(dec_clock x) ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->YfWB(dec_clock x)y j ->Head y).
Theorem YgA7 input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->YgA6 start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->YgA4 start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start Before After At Next x y j Past On Step Active Time Live Bx W Un.
destruct Un as[Clean|(pc&b&Pc&Fetch&Bad&N86&N87&N53)];[exact(Next x y j Past On Step Active Time Live Bx W(or_introl Clean))|].
destruct(in_dec N.eq_dec(w2n b)YfWA)as[Ar|NAr]; [|exact(Next x y j Past On Step Active Time Live Bx W(or_intror(ex_intro _ pc(ex_intro _ b(conj Pc(conj Fetch(conj Bad(conj N86(conj N87(conj N53 NAr)))))))))) ].
destruct(classic(YbE(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W(or_introl Clean))|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Loop:reached QG.entry_call start Yb7 x)by exact(reached_trans _ _ _ _ _ _ At(Yck head x Past)).
destruct(Ye8 x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Yka _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct Live as(Rd&Witness&Sep).
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&_).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaI(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &_).
pose proof(CR ev rec tail Cs)as Cc.
destruct(YlL(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(YgI(dec_clock x)pc pc b byte Pc Pc Fetch B0)as Eq.
set(en:=Ybg(YaX(dec_clock x))pc)in*.
destruct(YgA2(w2n b)Ar)as(Ck&Pz&Check).
assert(Bn:eval en Yar=Some(ValWord(n2w(w2n b))))by(change(eval en Yar=Some(ValWord(n2w(w2n byte))))in B0;rewrite<-Eq in B0;exact B0).
assert(Men:mapped en)by exact Mx.
assert(Xen:xinv ev rec tail l en)by exact(Ygw(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs).
assert(Cen:Ycx en bs tx msg fence first((ev,rec)::tail))by exact(Yi3(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Cc).
destruct Witness as(Pw&Rp&Pfx&Pk).
assert(Rpe:YZ en bs tx msg fence first Pw)by exact(Yjg(dec_clock x)en bs tx msg fence first Pw Rp eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)).
pose proof(YfRz input ctxt s0 k en u root stack ev rec tail l(n2w(w2n b))bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Call(ex_intro _ Pw(conj Rpe Pfx))Cen)as Cu.
pose proof(YfRx input ctxt s0 k en u root stack ev rec tail l(n2w(w2n b))bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Cen Call)as Xu.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj2(YUT input ctxt s0 k en u ev rec(n2w(w2n b))D Site Pz Bn Men Fr Gap(proj1 Xen)Call))as Ob.
pose proof(YcS en ev rec(proj1 Xen))as Low.
destruct(Y7G input ctxt s0 k en D Site)as(bsg&ws&Bs&Ws&Fit).
pose proof Rpe as(hp&_&_&_&H&A&Max&_&_&_&_&_&Bslot&_).
rewrite Bslot in Bs;injection Bs as<-.
destruct(YfRw input ctxt s0 k en u ev rec _ ws D Site Ck Bn Fr Low Gap(proj1(proj1 Xen))Ws Call)as(_&Keys&Wint).
pose proof(YTN en u _ Men Bn Check Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
assert(Top:Yn u hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
assert(Clear:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory en a).
{ change(w2n hp<=scratchStart)in Max;intros a Lo Hi;apply Wint;lia. }
assert(Owned:Yg8Z u bs tx msg fence first).
{ exists Pw;split;[|exact(conj Pfx Pk)].
apply(YfRy en u bs tx msg fence first Pw Pw(w2n bs)Rpe Rpe Pfx(N.le_refl _)); [apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|].
intros h Hh;unfold Yn in Hh,H;rewrite H in Hh;injection Hh as<-;exact Clear. }
assert(MG:Yx y=Yx u)by exact(f_equal(@Yx _)End).
assert(Cy:Ycx y bs tx msg fence first((ev,rec)::tail))by exact(Yi3 u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail l y)by exact(Ygw u y root stack ev rec tail l Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:Yd9(dec_clock x)y ev rec)by(intros a Cond;change(memory(Yl y)a=memory(dec_clock x)a);rewrite End;exact(Ob a Cond)).
split;[exact(YfW8 start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].
destruct(YWY start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp&_).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End Owned). }
intros e r tail'(E&R&Ch).
pose proof(proj1(proj1 Xy))as(Et&Crt&_).
unfold YE in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(Ymq y ev rec _ Sp _ Ch)as Agree;injection Agree as<-.
apply(Yg8e u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
pose proof(Yg8e(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Sep ev rec tail Cs))as Earlier.
intros parent prev I.
destruct(Ymt _ _ _ _ _ Nest parent prev I)as(Above&Fp).
assert(Hi:YpO en u ev).
{ pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros a Xhi;apply Ob;split;[right;exact Xhi|].
intro Ex;subst a;rewrite Yo in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(packet_interval en u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp hp(Earlier parent prev I)H Top A(conj(N.le_refl _)Max)Before After Dom Be).
- intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[apply J;cbn;tauto|apply Keys;cbn;tauto].
- exact Clear.
- intros base len Alloc;left;exact(Y3U en u ev parent prev Hi Fp Above(proj1(proj2(proj1(proj2 Xen)))parent prev I)base len Alloc).
Qed.
End QbSO.
Module QbSP.
Import QcM QCO Qat Qcn QaE QbF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaI QJ Qa5 FrameIterationWork Qap QaA QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Q3U Qah Qbr Qbd QQ Qae.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qb4n QbF Qa5 Qd5 Qgi Qnf QeK QbSK QyS QbSL QbSI QbSO Q9v QZ6 QbEE QUS QLH Qay Qar QaC.
Theorem YgA8 input ctxt s0 k bs pl rows n bo arr tx log buf address msg fence first lo op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log -> (op=64 \/op=92) ->Yg9v start bs pl rows n bo arr tx log buf address msg fence first lo op.
Proof.
intros D start Before After Key Cases en u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness Call.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(lookup_effects input ctxt s0 k en u ev rec op bs tx msg fence first D Site Cases Bn Men Fr Gap(proj1 Xen)Witness Call)as(Order&Keys&Fields&Keep).
pose proof(YTN en u _ Men Bn(YgA0 op Cases)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Witness as(Pw&Rpe&Pfx&Pk).
assert(Ret:Ycx u bs tx msg fence first((ev,rec)::tail) /\xinv ev rec tail l u/\Yd9 en u ev rec).
{ destruct Cases as[->| ->].
- pose proof ancestor_byte_checked as Ck.
assert(Pz:Y1X(n2w 64)=true)by(vm_compute;reflexivity).
exact(conj(YfLL input ctxt s0 k en u root stack ev rec tail l(n2w 64)bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Call(ex_intro _ Pw(conj Rpe Pfx))Cen) (conj(YfLK input ctxt s0 k en u root stack ev rec tail l(n2w 64)bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Cen Call) (proj2(YUT input ctxt s0 k en u ev rec(n2w 64)D Site Pz Bn Men Fr Gap(proj1 Xen)Call)))).
- exact(conj(YfSH input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site Bn Men Nest Xen Call Witness Cen) (conj(YfSG input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site Bn Men Nest Xen Cen Call) (proj2(YfS0 input ctxt s0 k en u ev rec D Site Bn Men Fr Gap(proj1 Xen)Call)))). }
destruct Ret as(Cu&Xu&Ob).
refine(conj Cu(conj(ex_intro _ l Xu)(conj Ob(conj _ _)))).
- exists Pw;split;[|exact(conj Pfx Pk)].
apply(YfSF en u bs tx msg fence first Pw Pw Rpe Rpe Pfx Pk Order); [apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|exact Fields|exact Keep].
- intros parent prev I Back Live.
pose proof Rpe as(hp&_&_&_&H&A&Max&BT&TF&FM&MF&FH&_).
assert(Top:Yn u hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
apply(Yg9z en u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp hp Live H Top A(conj(N.le_refl _)Max)Before After Dom Be).
+intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[apply J;cbn;tauto|apply Keys;cbn;tauto].
+exact Fields.
+intros a Cell;apply(Keep hp H);unfold YA in Cell;lia.
+intros b len a Low Hi Cell Apart.
assert(Reg:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first(YD bs)64)by(left;left;right;right;right;left;left;left;split;reflexivity).
specialize(Apart _ _ Reg);apply(Keep hp H);unfold YA,YU in*;lia.
+intros b len Alloc;left;exact(Back b len Alloc).
Qed.
Definition YgA9 {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=YfY start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->Head(dec_clock x) ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->YfWC(dec_clock x)y j ->Head y).
Definition YgAA {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=YfY start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->Head(dec_clock x) ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->YfWC(dec_clock x)y j ->Head y/\ (YrS(dec_clock x)y j ->YbX start y)).
Theorem YgAB input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->reached QG.entry_call start driver head ->YgA9 start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->YgA6 start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start Before After Key At Next x y j Past On Step Active Time Live Bx W Un.
destruct(classic(YbE(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W(or_introl Clean))|].
destruct Un as[Clean|(pc&b&Pc&Fetch&Bad&N86&N87&N53&NAr)];[contradiction|].
destruct(classic(w2n b=64 \/w2n b=92))as[Cases|Other].
2:{ apply(Next x y j Past On Step Active Time Live Bx W);right;exists pc,b;tauto. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
exact(Yg9w start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch(YgA8 input ctxt s0 k bs pl rows n bo arr tx log buf address msg fence first lo _ D Before After Key Cases _)).
Qed.
End QbSP.
Module QbSQ.
Import QbF.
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
Import Qb4n QbF QbI Qas Qfb QmS QGg QkT Qd5 QeK Qgi QaF.
Import ListNotations.
Lemma YgAC wide:YTH(n2w(Y7W wide))=true.
Proof. destruct wide;vm_compute;reflexivity. Qed.
  Theorem YgAD wide(en u:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:eval en Yar=Some(ValWord(n2w(Y7W wide))) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->Ycx en bs tx msg fence first((ev,rec)::tail) ->Y7 en ->Yad en ev ->YL5(memory en)ev=true ->evaluate(Yz,en)=(None,u) ->Ycx u bs tx msg fence first((ev,rec)::tail) /\xinv ev rec tail l u/\Yd9 en u ev rec/\ (forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k) /\ forall a,w2n a+8<=scratchStart ->memory u a=memory en a.
Proof.
intros Bn Men Nest Xen Cen Arena Buf Check Call.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Ye25 en ev rec Fr(proj1(proj1 Xen))Buf Check)as(cur&gas&Lc&Gc&GM&Alc&Rfc).
pose proof(proj2(proj1(YfMJ wide en u ev rec cur gas Bn Men Fr Gap(proj1 Xen)Buf Arena Lc Gc GM Alc Rfc Call)))as Ob.
pose proof(YcS en ev rec(proj1 Xen))as Low.
destruct wide.
- exact(conj(YfMl en u root stack ev rec tail l bs tx msg fence first cur gas Bn Men Nest Xen Buf Arena Lc Gc GM Alc Rfc Call Cen) (conj(YfMk en u root stack ev rec tail l bs tx msg fence first cur gas Bn Men Nest Xen Cen Buf Arena Lc Gc GM Alc Rfc Call) (conj Ob(proj2(YfMj en u ev rec cur gas Bn Men Fr Low Gap(proj1 Xen)Buf Arena Lc Gc GM Alc Rfc Call))))).
- exact(conj(YfMb en u root stack ev rec tail l bs tx msg fence first cur gas Bn Men Nest Xen Buf Arena Lc Gc GM Alc Rfc Call Cen) (conj(YfMa en u root stack ev rec tail l bs tx msg fence first cur gas Bn Men Nest Xen Cen Buf Arena Lc Gc GM Alc Rfc Call) (conj Ob(proj2(YfMZ en u ev rec cur gas Bn Men Fr Low Gap(proj1 Xen)Buf Arena Lc Gc GM Alc Rfc Call))))).
Qed.
End QbSQ.
Module QbSR.
Import QbSK QbRt Qat QcM QCO Qcn QaE QbF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaI QJ Qa5 FrameIterationWork Qap QaA QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Q3U Qah Qbr Qbd QQ Qae.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qb4n QbF Qa5 Qnf QbSI QbSP QmL QWk QbI Qas Qcj Qai Qaw Qcs QbED QbRu Qfb QaG QY QbSQ QE5 QkT QGg Qd5 QeK Qgi QaF QbU.
Import ListNotations.
Lemma YgAE:YTH(n2w 81)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgAF {F}(en u:state 64 F)(bs hp:word 64) (P Q R S:Prop):w2n hp<=scratchStart -> (P/\Q/\R/\S/\forall a,w2n a+8<=scratchStart ->memory u a=memory en a) -> (P/\Q/\R/\S/\forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory en a).
Proof.
intros Max(A&B&C&D&Low);refine(conj A(conj B(conj C(conj D _)))).
intros a _ Ha;apply Low;lia.
Qed.
  Theorem YgAG(start:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo en code:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YTH(n2w code)=true -> (forall u root stack ev rec tail l,reached QG.entry_call start Yz en ->eval en Yar=Some(ValWord(n2w code)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->Ycx en bs tx msg fence first((ev,rec)::tail) ->Yg8Z en bs tx msg fence first ->forall hp,Yn en hp ->w2n hp<=scratchStart ->evaluate(Yz,en)=(None,u) ->Ycx u bs tx msg fence first((ev,rec)::tail) /\xinv ev rec tail l u/\Yd9 en u ev rec/\ (forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k) /\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory en a) ->Yg9u start bs pl rows n bo arr tx log buf address msg fence first lo code en.
Proof.
intros Before After Ck LocalStep u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness Call.
pose proof(YTN en u _ Men Bn Ck Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Witness as(Pw&Rpe&Pfx&Pk).
pose proof Rpe as(hp&_&_&_&H&A&Max&_).
destruct(LocalStep u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness hp H Max Call)as(Cu&Xu&Ob&Keys&Keep).
refine(conj Cu(conj(ex_intro _ l Xu)(conj Ob(conj _ _)))).
- exists Pw;split;[|exact(conj Pfx Pk)].
apply(YfRy en u bs tx msg fence first Pw Pw(w2n bs)Rpe Rpe Pfx(N.le_refl _)); [apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|].
intros h Hp a Lower Bound;unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-;exact(Keep a Lower Bound).
- intros parent prev I Back Live.
assert(Top:Yn u hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
apply(packet_interval en u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp hp Live H Top A(conj(N.le_refl _)Max)Before After Dom Be).
+intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[apply J;cbn;tauto|apply Keys;cbn;tauto].
+exact Keep.
+intros b len Alloc;left;exact(Back b len Alloc).
Qed.
Theorem YgAH start bs pl rows n bo arr tx log buf address msg fence first lo en code:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Y7 en ->(forall ev,YE en ev ->Yad en ev) -> (code=81 \/exists wide,code=Y7W wide/\ forall ev,YE en ev ->YL5(memory en)ev=true) ->Yg9u start bs pl rows n bo arr tx log buf address msg fence first lo code en.
Proof.
intros Before After Arena BufAt Kind.
apply(YgAG start bs pl rows n bo arr tx log buf address msg fence first lo en code Before After).
- destruct Kind as[->|(wide& -> &_)];[exact YgAE|apply YgAC].
- intros u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness hp H Max Call.
apply(YgAF en u bs hp _ _ _ _ Max).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(BufAt ev(proj1(proj1(proj1 Xen))))as Buf.
destruct Kind as[->|(wide& -> &Check)].
+exact(conj(YfLg en u root stack ev rec tail l bs tx msg fence first Bn Men Nest Xen Buf Arena Call Cen) (conj(YfLf en u root stack ev rec tail l bs tx msg fence first Bn Men Nest Xen Cen Buf Arena Call) (conj(proj2(YfLC en u ev rec Bn Men Fr Gap(proj1 Xen)Buf Arena Call)) (proj2(YfLc en u ev rec Bn Men Fr(YcS en ev rec(proj1 Xen))Gap(proj1(proj1 Xen))Buf Arena Call))))).
+exact(YgAD wide en u root stack ev rec tail l bs tx msg fence first Bn Men Nest Xen Cen Arena Buf(Check ev(proj1(proj1(proj1 Xen))))Call).
Qed.
Definition YgAI {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=YfY start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->Head(dec_clock x) ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->Q3U.after_mload_cases(dec_clock x)y j -> (YbE(dec_clock x)y j \/forall wide,~YfT8 wide(dec_clock x)) ->Head y/\ (YrS(dec_clock x)y j ->YbX start y)).
Theorem YgAJ input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->YgAI start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->YgAA start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start U P Before After At Next x y j Past On Step Active Time Live Bx W Un.
destruct(classic(YbE(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W(or_introl Clean)(or_introl Clean))|].
destruct Un as[Clean|(pc&b&Pc&Fetch&Bad&N86&N87&N53&NAr&N64&N92)];[contradiction|].
destruct(classic(w2n b=81))as[Byte|Other].
2:{ destruct(classic(exists wide,YfT8 wide(dec_clock x)))as[(wide&Ready)|NoneReady].
2:{ apply(Next x y j Past On Step Active Time Live Bx W).
- right;exists pc,b;tauto.
- right;intros wide Ready;apply NoneReady;now exists wide. }
split.
- destruct Ready as((p&Pp&Fb) &Fields);rewrite Pc in Pp;injection Pp as<-.
assert(Code:w2n b=Y7W wide).
{ unfold w2w in Fetch;rewrite Fb in Fetch;injection Fetch as Eq.
pose proof(w2n_lt b)as Small;change(dimword 8)with 256 in Small.
change(dimword 64)with 18446744073709551616 in Eq;destruct wide;cbn[Y7W]in Eq|-*;rewrite !N.mod_small in Eq by lia;lia. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(Yma start x Yb7 lower M(Yab guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
apply(Yg9w start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
apply(YgAH start bs pl rows n bo arr tx log buf address msg fence first lo(Ybg(YaX(dec_clock x))pc)(w2n b)Before After Arena).
+intros ev Act;exact(proj1(Fields ev Act)).
+right;exists wide;split;[exact Code|intros ev Act;exact(proj2(Fields ev Act))].
- intros(((_&B8) &B32) &_);destruct wide;[destruct B32|destruct B8];contradiction. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
split.
- apply(Yg9w start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
rewrite Byte.
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(Yma start x Yb7 lower M(Yab guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
apply(YgAH start bs pl rows n bo arr tx log buf address msg fence first lo(QbU.Ybg(YaX(dec_clock x))pc)81 Before After Arena);[|now left].
intros ev Act;change(YE x ev)in Act.
destruct Bx as(e&r&tail&root&stack&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;unfold YE in E,Act;rewrite E in Act;injection Act as<-;exact Buf.
- intros((((_& [Clean|NotLoad]) &_) &_) &_);[contradiction|].
exfalso;apply NotLoad;exists pc;split;[exact Pc|].
unfold w2w in Fetch;rewrite Byte in Fetch;exact Fetch.
Qed.
End QbSR.
Module QbSS.
Import Qae QbRt QcM QCO Qcn QaE QbF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaI QJ Qa5 FrameIterationWork Qap QaA QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Q3U Qah Qbr Qbd QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qb4n QbF Qa5 Qnf QbSI QbI Qas Qcj Qai Qaw Qcs Qfb QaG QY QE5 Qd5 QeK Qgi QaF QbU.
Import ListNotations.
Import QbSR QbSJ QgA Qir QbQs QlQ Qao QbZ Qam.
Lemma YgAK rev:YTH(n2w(YMA rev))=true.
Proof. destruct rev;vm_compute;reflexivity. Qed.
  Lemma YgAL input ctxt s0 k lower head x y j pc(b:word 8)bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=YfY start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->YbX start x ->source_work YF YR(dec_clock x)=Some j -> ~YbE(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->let en:=Ybg(YaX(dec_clock x))pc in eval en Yar=Some(ValWord(w2w b)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YTH(n2w(w2n b))=true -> (forall u,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->mapped en ->Y7 en ->forall ev rec,YaB en ev rec ->Yad en ev ->YH ev ->w2n rec+104<=w2n ev ->YdL en u ev rec/\Yad u ev) -> (forall u root stack ev rec tail l,reached QG.entry_call start Yz en ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->Ycx en bs tx msg fence first((ev,rec)::tail) ->Yg8Z en bs tx msg fence first ->forall hp,Yn en hp ->w2n hp<=scratchStart ->Yad en ev ->Y7 en ->evaluate(Yz,en)=(None,u) ->Ycx u bs tx msg fence first((ev,rec)::tail) /\xinv ev rec tail l u/\Yd9 en u ev rec/\ (forall key,List.In key[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)key=FLOOKUP(globals en)key) /\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory en a) ->Head y/\YbX start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Fetch Before After Check Bank Effects.
split;[|exact(Yg9x input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc Bank)].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(Yma start x Yb7 lower M(Yab guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
apply(Yg9w start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
apply(YgAG start bs pl rows n bo arr tx log buf address msg fence first lo en _ Before After Check).
intros u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness hp H Max Call.
apply(Effects u root stack ev rec tail l Site Men Nest Xen Cen Witness hp H Max);[|exact Arena|exact Call].
destruct Bx as(e&r&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1(proj1 Xen)))as Act;change(YE x ev)in Act.
pose proof(proj1(proj1 L))as E;unfold YE in E,Act;rewrite E in Act;injection Act as<-;exact Buf.
Qed.
Definition YgAM {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=YfY start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->Head(dec_clock x) ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->Q3U.after_mload_cases(dec_clock x)y j -> (YbE(dec_clock x)y j \/forall wide,~YfT8 wide(dec_clock x)) -> (YbE(dec_clock x)y j \/forall rev,~YfWD rev(dec_clock x)) ->Head y/\ (YrS(dec_clock x)y j ->YbX start y)).
Theorem YgAN input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->YgAM start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->YgAI start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start U P Before After At Next x y j Past On Step Active Time Live Bx W Un Store.
destruct(classic(YbE(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W Un Store(or_introl Clean))|].
destruct(classic(exists rev,YfWD rev(dec_clock x)))as[(rev&pc&Pc&Fetch)|No].
2:{ apply(Next x y j Past On Step Active Time Live Bx W Un Store);right;intros rev O;apply No;now exists rev. }
pose(b:=n2w(YMA rev):word 8).
assert(Byte:w2n b=YMA rev)by(destruct rev;reflexivity).
set(en:=Ybg(YaX(dec_clock x))pc)in*.
assert(Fb:eval en Yar=Some(ValWord(w2w b)))by(unfold w2w;now rewrite Byte).
assert(Check:YTH(n2w(w2n b))=true)by(rewrite Byte;apply YgAK).
refine(let R:=YgAL input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo D U P At Past On Step Time Live Bx W NC Pc Fb Before After Check _ _ in conj(proj1 R)(fun _=>proj2 R)).
- intros u Site Call Men Arena ev rec L Buf Fr Gap.
exact(Yg51 input ctxt s0 k en u rev ev rec D Site Fetch Men Fr Gap L Buf Arena Call).
- intros u root stack ev rec tail l Site Men Nest Xen Cen Witness hp H Max Buf Arena Call.
apply(YgAF en u bs hp _ _ _ _ Max).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
exact(conj(YfNB input ctxt s0 k en u rev root stack ev rec tail l bs tx msg fence first D Site Fetch Men Nest Xen Buf Arena Call Cen) (conj(YfNA input ctxt s0 k en u rev root stack ev rec tail l bs tx msg fence first D Site Fetch Men Nest Xen Cen Buf Arena Call) (conj(proj2(YfN9 input ctxt s0 k en u rev ev rec D Site Fetch Men Fr Gap(proj1 Xen)Buf Arena Call)) (proj2(YfN7 input ctxt s0 k en u rev ev rec D Site Fetch Men Fr(YcS en ev rec(proj1 Xen))Gap(proj1 Xen)Buf Arena Call))))).
Qed.
End QbSS.
Module QbST.
Import QcM QCO Qcn QaE QbF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaI QJ Qa5 FrameIterationWork Qap QaA QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Q3U Qah Qbr Qbd QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qb4n QbF Qa5 Qnf Qai Qaw Qfb QE5 QaF QbU.
Import ListNotations.
Import Qam.
Import QbSS BBCopy QmF Qoe QbQt QbQu Qm8 QbQv Qoc QbF1 Qan.
Lemma YgAO code:List.In code[55;57;62;94;32] ->YTH(n2w code)=true.
Proof. intros[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.
Definition YgAP {F}(s:state 64 F) (code:N):= (List.In code[55;57;62;94] /\Yem s) \/code=32.
Definition YgAQ {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=YfY start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->Head(dec_clock x) ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->Q3U.after_mload_cases(dec_clock x)y j -> (YbE(dec_clock x)y j \/forall wide,~YfT8 wide(dec_clock x)) -> (YbE(dec_clock x)y j \/forall rev,~YfWD rev(dec_clock x)) -> (YbE(dec_clock x)y j \/forall pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b)) -> ~YgAP(dec_clock x)(w2n b)) ->Head y/\ (YrS(dec_clock x)y j ->YbX start y)).
Theorem YgAR input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->YgAQ start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->YgAM start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start U P Floor Before After At Next x y j Past On Step Active Time Live Bx W Un Store Out.
destruct(classic(YbE(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W Un Store Out(or_introl Clean))|].
destruct(classic(exists pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b)) /\ YgAP(dec_clock x)(w2n b)))as[(pc&b&Pc&Fetch&Ready)|NoneReady].
2:{ apply(Next x y j Past On Step Active Time Live Bx W Un Store Out);right;intros pc b Pc Fetch R;apply NoneReady;exists pc,b;tauto. }
set(en:=Ybg(YaX(dec_clock x))pc)in*.
assert(Check:YTH(n2w(w2n b))=true)by(apply YgAO;unfold YgAP in Ready;cbn[List.In]in Ready|-*;intuition congruence).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab guestAst _ s0 D)as Base.
refine(let R:=YgAL input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo D U P At Past On Step Time Live Bx W NC Pc Fetch Before After Check _ _ in conj(proj1 R)(fun _=>proj2 R)).
- intros u Site Call Men Arena ev rec L Buf Fr Gap.
unfold w2w in Fetch;pose proof(YcS en ev rec L)as Low.
destruct Ready as[(Mem&Rdy)|Eq].
+destruct(Yvr en ev Buf Arena(Rdy ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Mem as[E|[E|[E|[E|[]]]]];rewrite<-E in Fetch.
*exact(Yg5B input ctxt s0 k en u true ev rec _ _ D Site Fetch Men Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Call).
*exact(Yg5B input ctxt s0 k en u false ev rec _ _ D Site Fetch Men Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Call).
*exact(Yg58 input ctxt s0 k en u ev rec _ _ D Site Fetch Men Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Call).
*exact(Yg5E input ctxt s0 k en u ev rec _ _ D Site Fetch Men Fr Gap Low L Buf Arena Lc Gc Gc2 Alc Rfc Call).
+rewrite Eq in Fetch;exact(Yg5H input ctxt s0 k en u ev rec D Site Fetch Men Fr Gap Low L Buf Arena(YT4 start en M Base Site)Call).
- intros u root stack ev rec tail l Site Men Nest Xen Cen Witness hp H Max Buf Arena Call.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS en ev rec(proj1 Xen))as Low.
unfold w2w in Fetch;destruct Ready as[(Mem&Rdy)|Eq].
+destruct(Yvr en ev Buf Arena(Rdy ev(proj1(proj1(proj1 Xen)))))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Mem as[E|[E|[E|[E|[]]]]];rewrite<-E in Fetch.
*pose proof(copy_reserved input ctxt s0 k en u true root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Buf Arena Lc Gc Gc2 Alc Rfc Call Cen)as Cu.
pose proof(YfNp input ctxt s0 k en u true root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Cen Buf Arena Lc Gc Gc2 Alc Rfc Call)as Xu.
pose proof(proj2(proj1(Yg5B input ctxt s0 k en u true ev rec _ _ D Site Fetch Men Fr Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call)))as Ob.
destruct(proj2(YfNn input ctxt s0 k en u true ev rec _ _ D Site Fetch Men Fr Low Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call))as(Keys&Keep).
refine(conj Cu(conj Xu(conj Ob(conj Keys _))));intros a _ End;apply Keep;lia.
*pose proof(copy_reserved input ctxt s0 k en u false root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Buf Arena Lc Gc Gc2 Alc Rfc Call Cen)as Cu.
pose proof(YfNp input ctxt s0 k en u false root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Cen Buf Arena Lc Gc Gc2 Alc Rfc Call)as Xu.
pose proof(proj2(proj1(Yg5B input ctxt s0 k en u false ev rec _ _ D Site Fetch Men Fr Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call)))as Ob.
destruct(proj2(YfNn input ctxt s0 k en u false ev rec _ _ D Site Fetch Men Fr Low Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call))as(Keys&Keep).
refine(conj Cu(conj Xu(conj Ob(conj Keys _))));intros a _ End;apply Keep;lia.
*pose proof(YfNY input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Buf Arena Lc Gc Gc2 Alc Rfc Call Cen)as Cu.
pose proof(YfNX input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Cen Buf Arena Lc Gc Gc2 Alc Rfc Call)as Xu.
pose proof(proj2(proj1(Yg58 input ctxt s0 k en u ev rec _ _ D Site Fetch Men Fr Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call)))as Ob.
destruct(proj2(YfNV input ctxt s0 k en u ev rec _ _ D Site Fetch Men Fr Low Gap(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call))as(Keys&Keep).
refine(conj Cu(conj Xu(conj Ob(conj Keys _))));intros a _ End;apply Keep;lia.
*pose proof(YfTa input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Buf Arena Lc Gc Gc2 Alc Rfc Call Cen)as Cu.
pose proof(YfTZ input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first _ _ D Site Fetch Men Nest Xen Cen Buf Arena Lc Gc Gc2 Alc Rfc Call)as Xu.
pose proof(proj2(proj1(Yg5E input ctxt s0 k en u ev rec _ _ D Site Fetch Men Fr Gap Low(proj1 Xen)Buf Arena Lc Gc Gc2 Alc Rfc Call)))as Ob.
destruct(proj2(YfTX input ctxt s0 k en u ev rec hp _ _ D Site Fetch Men Fr Low Gap(proj1 Xen)Buf Arena H Lc Gc Gc2 Alc Rfc Call))as(Keys&Keep).
refine(conj Cu(conj Xu(conj Ob(conj Keys _))));intros a _ End;apply Keep;lia.
+rewrite Eq in Fetch.
pose proof(YT4 start en M Base Site)as Rdy.
destruct Witness as(Pw&Rpe&Pfx&Pk).
pose proof(YfW5 input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site Fetch Men Nest Xen Buf Arena Call(ex_intro _ Pw(conj Rpe Pfx))Cen)as Cu.
pose proof(YfW4 input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site Fetch Men Nest Xen Cen Buf Arena Call)as Xu.
pose proof(proj2(YfW3 input ctxt s0 k en u ev rec D Site Fetch Men Fr Gap Low(proj1 Xen)Buf Arena Rdy Call))as Ob.
destruct(proj2(YfW2 input ctxt s0 k en u ev rec hp D Site Fetch Men Fr Low Gap(proj1 Xen)Buf Arena H Rdy Call))as(Keys&Keep).
refine(conj Cu(conj Xu(conj Ob(conj Keys _))));intros a Start End;apply Keep;lia.
Qed.
End QbST.
Module QbSU.
Import Qwk QaQ Qae QcM QCO Qcn QaE QbF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaI QJ Qa5 FrameIterationWork Qap QaA QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Q3U Qah Qbr Qbd QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import QbF Qa5 Qnf QbSI Qai Qfb QaG QE5 Qd5 QeK QaF QbU.
Import ListNotations.
Import QbSJ QlQ Qao Qam QOG QgD Q8S QUt Q9v QTM QfI QAk Qru QrL QaG QZ Qae QbRu QnA Qaa QQ Qd3 Qb9.
Lemma YgAS ev rec i:YH ev ->w2n rec+104<=w2n ev ->(i=8 \/i=88 \/i=136 \/i=232) ->YNz ev(ev+n2w i)%w/\Ye3 ev rec(ev+n2w i)%w.
Proof.
intros(_&Roof&_)Gap Choice;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split;split.
- intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia.
- rewrite Off by lia;lia.
- intros k In E;apply(f_equal w2n)in E;cbn in In;rewrite !Off in E by lia;lia.
- intro E;apply(f_equal w2n)in E;rewrite Off,Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YgAT start bs pl rows n bo arr tx log buf address msg fence first lo en(op:word 8):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (Ysw en op \/Ysj en op) ->Yg9u start bs pl rows n bo arr tx log buf address msg fence first lo(w2n op)en.
Proof.
intros Before After Short out root stack ev rec tail l Site Fetch M N Live C Witness Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof Ps as(Act&Tl&_).
pose proof(YcS en ev rec Sx)as Low.
destruct Witness as(Pw&Rt&Prefix).
pose proof Rt as(hp&_&_&_&Hp&Al&Hi&_).
change(w2n hp<=scratchStart)in Hi.
destruct(Yfdy en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(J&Cells).
assert(Foot:(forall k,List.In k Yi7 ->FLOOKUP(globals out)k=FLOOKUP(globals en)k) /\ forall a,w2n a+8<=scratchStart ->memory out a=memory en a).
{ destruct Short as[E|S].
- exact(proj2(YeqY en out ev rec op E Fetch M Fe Low Gap(proj1 Sx)Call)).
- exact(proj2(YeqR en out ev rec op S Fetch M Fe Low Gap(proj1 Sx)Call)). }
destruct Foot as(Keys&W).
assert(Fields:forall i,i=8 \/i=88 \/i=136 \/i=232 ->Yj out ev i=Yj en ev i).
{ intros i I;destruct(YgAS ev rec i Fe Gap I);now apply Cells. }
assert(Bank:YdL en out ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(Yfdw en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold YE in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as<-.
exact(Yg1p en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo&Obs).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
assert(Own:forall a,Yep en ev a ->memory out a=memory en a).
{ intros a A;destruct(Yzx en ev rec hp a(Yfg en ev rec Act)Fe Hp A)as[X|X].
- apply W;lia.
- destruct(YfLJ ev rec a Fe Low Gap X)as(_&Hd&_).
destruct X as[(_&Lt&_)|[->| ->]];[|apply Fields;auto|apply Fields;auto].
apply Cells;[split;[|lia]|exact Hd].
intro E;subst a;rewrite Yo in Lt by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(High:forall a,w2n ev+280<=w2n a ->memory out a=memory en a).
{ intros a X;apply Obs;split;[right;exact X|].
intro Ex;subst a;rewrite Yo in X by(pose proof(w2n_lt ev);lia);lia. }
assert(Khp:FLOOKUP(globals out)(strlit "heap_ptr")=FLOOKUP(globals en)(strlit "heap_ptr"))by(apply Keys;vm_compute;tauto).
assert(Banks:xinv ev rec tail l out).
{ split;[exact Wo|split].
- apply(YUg en out root stack ev rec tail hp N Ps Hp Dom);[|exact Own|exact High|].
+intros low(h&H&Bd);exists h;rewrite Khp;exact(conj H Bd).
+intros p r b len I Rs a Cell.
destruct(YH7 en p r b len a(Yfg en p r(Tl p r I))Rs Cell)as(h&H&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-;apply W;lia.
- split;[intros b c B Cap;rewrite Fields in B,Cap by auto;exact(Pl b c B Cap)|rewrite Fields by auto;exact L88]. }
assert(Tables:forall owns,YZ en bs tx msg fence first owns ->YZ out bs tx msg fence first owns).
{ intros owns R;exact(Yjg en out bs tx msg fence first owns R Dom Be Keys W). }
refine(conj _(conj(ex_intro _ l Banks)(conj Obs(conj(ex_intro _ Pw(conj(Tables Pw Rt)Prefix))_)))).
- destruct C as(owns&T&Res);exists owns;split;[exact(Tables owns T)|].
intros p r[E|I]b len Seg.
+injection E as E1 E2;subst p r;apply(Res ev rec(or_introl eq_refl)b len);exact(YfGQ en out ev rec b len Act Own Seg).
+destruct(Ymt _ _ _ _ _ N p r I)as(Above&Fr).
pose proof(Yfg en p r(Tl p r I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fr as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
apply(Res p r(or_intror I)b len);apply(YC2 en out p tab' b len Q136);[|intros i Ii|exact Seg].
*apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*apply High;rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
- intros parent prev I Back Packet.
apply(Yg8c bs pl rows n bo arr tx log buf address msg fence first lo en out parent hp hp Packet); [|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After|].
+constructor;[exact Hp|unfold Yn;rewrite Khp;exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be|intros a Bound;apply W;lia].
+intros b len Alloc;left;exact(Back b len Alloc).
Qed.
Import QbST.
Definition YgAU {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=YfY start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->Head(dec_clock x) ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->Q3U.after_mload_cases(dec_clock x)y j -> (YbE(dec_clock x)y j \/forall wide,~YfT8 wide(dec_clock x)) -> (YbE(dec_clock x)y j \/forall rev,~YfWD rev(dec_clock x)) -> (YbE(dec_clock x)y j \/forall pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b)) -> ~YgAP(dec_clock x)(w2n b)) -> (YbE(dec_clock x)y j \/forall pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b)) -> ~Ysw(dec_clock x)b/\ ~Ysj(dec_clock x)b) ->Head y/\ (YrS(dec_clock x)y j ->YbX start y)).
Theorem YgAV input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->YgAU start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->YgAQ start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start U P Before After At Next x y j Past On Step Active Time Live Bx W Un Store Out Copy.
destruct(classic(YbE(dec_clock x)y j))as[Clean|NC];[exact(Next x y j Past On Step Active Time Live Bx W Un Store Out Copy(or_introl Clean))|].
destruct(classic(exists pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b)) /\ (Ysw(dec_clock x)b \/Ysj(dec_clock x)b)))as[(pc&b&Pc&Fetch&Case)|No].
2:{ apply(Next x y j Past On Step Active Time Live Bx W Un Store Out Copy);right;intros pc b Pc Fetch.
split;intro E;apply No;exists pc,b;tauto. }
set(en:=Ybg(YaX(dec_clock x))pc)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
split.
- exact(Yg9w start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch(YgAT start bs pl rows n bo arr tx log buf address msg fence first lo en b Before After Case)).
- intros(_&Alt);destruct Case as[E|S].
+apply(Yg9x input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Arena ev rec L Buf Fr Gap.
exact(conj(Yfdw en u ev rec b E Fetch Men Fr Gap L Call)(Yfdx en u ev rec b E Fetch Men Fr Gap L Buf Call)).
+exfalso;destruct Alt as[Cl|Bad];[contradiction|apply Bad;exists pc,b;tauto].
Qed.
End QbSU.
Module Qe5.
Import QcM QCO Qcn QaE QbF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaI QJ Qa5 FrameIterationWork Qap QaA QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Q3U Qah Qbr Qbd QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import QbF Qa5 Qnf QbSI Qfb QaF QbU.
Import ListNotations.
Import QgD QQ Qb9 Qb4n QbSU QbSR QbFb QbFa QyS QlY QLQ QbU Qam.
Lemma YgAW op:List.In op YfZ3 ->YTH(n2w op)=true.
Proof. intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Theorem YgAX input ctxt s0 k head x y j pc(b:word 8)bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->let Head:=YfY start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->source_work YF YR(dec_clock x)=Some j -> ~YbE(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->let en:=Ybg(YaX(dec_clock x))pc in eval en Yar=Some(ValWord(w2w b)) ->List.In(w2n b)YfZ3 ->Head y/\(YrS(dec_clock x)y j ->YbX start y).
Proof.
intros D start Before After At Past On Step Head Live W NC Pc en Fetch Byte.
split.
2:{ intros(((([Cl|(_&NA)] &_) &_) &_) &_);[contradiction|].
exfalso;apply NA;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
destruct Byte as[<-|[<-|[]]];cbn;tauto. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
apply(Yg9w start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
apply(YgAG start bs pl rows n bo arr tx log buf address msg fence first lo en _ Before After(YgAW _ Byte)).
intros u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness hp H Max Call.
destruct(YfZ4 _ Byte)as(Ck&Pz).
destruct Witness as(Pw&Rpe&Pfx&Pk).
pose proof(YfZ2 input ctxt s0 k en u root stack ev rec tail l(n2w(w2n b))bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Call(ex_intro _ Pw(conj Rpe Pfx))Cen)as Cu.
pose proof(YfZ0 input ctxt s0 k en u root stack ev rec tail l(n2w(w2n b))bs tx msg fence first D Site Ck Pz Bn Men Nest Xen Cen Call)as Xu.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj2(YUT input ctxt s0 k en u ev rec(n2w(w2n b))D Site Pz Bn Men Fr Gap(proj1 Xen)Call))as Ob.
pose proof(YcS en ev rec(proj1 Xen))as Low.
destruct(Y7G input ctxt s0 k en D Site)as(bsg&ws&Bs&Ws&Fit).
pose proof Rpe as(_&_&_&_&_&_&_&_&_&_&_&_&Bslot&_).
rewrite Bslot in Bs;injection Bs as<-.
destruct(YfYz input ctxt s0 k en u ev rec _ ws D Site Ck Bn Fr Low Gap(proj1(proj1 Xen))Ws Call)as(_&Keys&Wint).
refine(conj Cu(conj Xu(conj Ob(conj _ _)))).
- intros key I;apply Keys;apply in_or_app;left;exact I.
- intros a Lo Hi;apply Wint;lia.
Qed.
Import QuE BBCopy QGg QkT.
  Definition YfP:list N:=[49;59;60;63;71;84;85;93;160;161;162;163;164;240;241;242;244;245;250;255].
Definition YgAY:list N:=[55;57;62;82;83;94].
Lemma YgAZ n:List.In n Yg40 ->List.In n YfP \/List.In n YgAY \/n=32 \/n=243 \/n=253.
Proof.
assert(Check:forallb(fun x=>existsb(N.eqb x)(YfP++YgAY++[32;243;253]))Yg40=true).
{ rewrite funded_residual_bytes_checked;vm_compute;reflexivity. }
intro I;pose proof(proj1(forallb_forall _ _)Check n I)as Found.
apply existsb_exists in Found as(v&In&Eq);apply N.eqb_eq in Eq;subst v.
apply in_app_iff in In as[W|R];[now left|right].
apply in_app_iff in R as[C|[E|[E|[E|[]]]]];[now left|right;now left|right;right;now left|right;right;now right].
Qed.
Import Qbv QaG.
  Definition YgAa {F}(s:state 64 F)code:=exists ev,YE s ev/\ (w2n(Y8(memory s)ev 32)mod 32<>0 \/ (List.In code[82;83] /\18446744073709551615<=w2n(Y8(memory s)ev 64)) \/ (List.In code[55;57;62;94] /\200000000<w2n(Y8(memory s)ev 64))).
Definition YgAb {F}(s t:state 64 F)j:=YbE s t j \/ (~YbE s t j/\exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w b)) /\ ~Ysw s b/\ ~Ysj s b/\ (List.In(w2n b)YfP \/List.In(w2n b)YgAY/\YgAa s(w2n b))).
Definition YgAc {F}(start head:state 64 F)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=YfY start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->Head(dec_clock x) ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->YgAb(dec_clock x)y j ->Head y/\YbX start y).
Theorem YgAd input ctxt s0 k lower head bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start driver head ->YgAc start head lower bs pl rows n bo arr tx log buf address msg fence first lo ->YgAU start head lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start Before After At Next x y j Past On Step Active Time Live Bx W Un Store Out Copy Short.
assert(Rest:YgAb(dec_clock x)y j ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo y/\ (YrS(dec_clock x)y j ->YbX start y)).
{ intro R;destruct(Next x y j Past On Step Active Time Live Bx W R);auto. }
destruct(classic(YbE(dec_clock x)y j))as[Clean|NC];[apply Rest;now left|].
destruct Un as[Cl|(pc&b&Pc&Fetch&Bad&N86&N87&N53&NAr&N64&N92&N81)];[contradiction|].
destruct(in_dec N.eq_dec(w2n b)YfZ3)as[Ar|NAr2].
{ exact(YgAX input ctxt s0 k head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo D Before After At Past On Step Live W NC Pc Fetch Ar). }
destruct Short as[Cl|Sh];[contradiction|];destruct(Sh pc b Pc Fetch)as(NE&NS).
destruct Copy as[Cl|Cp];[contradiction|];specialize(Cp pc b Pc Fetch).
destruct Out as[Cl|Out];[contradiction|];destruct Store as[Cl|Store];[contradiction|].
apply Rest;right;split;[exact NC|exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact NE|split;[exact NS|]]]]].
assert(In:List.In(w2n b)Yg40).
{ apply filter_In;split.
- apply in_map_iff;exists(N.to_nat(w2n b));split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;pose proof(w2n_lt b);change(dimword 8)with 256 in*;lia|].
now rewrite N2Nat.id,Bad.
- assert(A:existsb(N.eqb(w2n b))YfSI=false).
{ destruct(existsb _ _)eqn:E;[|reflexivity];exfalso;apply existsb_exists in E as(v&I&Eq);apply N.eqb_eq in Eq;subst v.
clear - I N92 N53 N64 NAr NAr2;unfold YfSI in I;unfold YfWA in NAr;unfold YfZ3 in NAr2;cbn[List.In]in I,NAr,NAr2;intuition congruence. }
apply N.eqb_neq in N86,N87,N81;unfold Yg3z;now rewrite N86,N87,A,N81. }
unfold w2w in Fetch.
destruct(YgAZ _ In)as[I|[R|[K|[Ret|Rev]]]].
- now left.
- right;split;[exact R|].
destruct Bx as(ev&rec&_&_&_&L0&_&_&_&_&Buf0&_).
assert(Ev:YE(dec_clock x)ev)by exact(proj1(proj1 L0)).
exists ev;split;[exact Ev|].
destruct(N.eq_dec(w2n(Y8(memory(dec_clock x))ev 32)mod 32)0)as[A|A];[right|now left].
assert(Prep:forall wide,w2n b=Y7W wide ->18446744073709551615<=w2n(Y8(memory(dec_clock x))ev 64)).
{ intros wide Code;apply N.nlt_ge;intro Low;apply(Store wide);split.
- exists pc;split;[exact Pc|now rewrite Code in Fetch].
- intros e Act;unfold YE in Act,Ev;rewrite Ev in Act;injection Act as<-.
split;[exact Buf0|unfold YL5;apply andb_true_iff;split;[now apply N.eqb_eq|now apply N.ltb_lt]]. }
destruct(N.eq_dec(w2n b)82)as[X|X];[left;split;[left;auto|exact(Prep true X)]|].
destruct(N.eq_dec(w2n b)83)as[Y|Y];[left;split;[right;left;auto|exact(Prep false Y)]|].
assert(CopyByte:List.In(w2n b)[55;57;62;94]).
{ clear - R X Y;unfold YgAY in R;cbn[List.In]in R|-*;intuition congruence. }
right;split;[exact CopyByte|apply N.nle_gt;intro G].
apply Cp;left;split;[exact CopyByte|].
intros e Act;unfold YE in Act,Ev;rewrite Ev in Act;injection Act as<-.
unfold Yzc;apply andb_true_iff;split;[now apply N.eqb_eq|now apply N.leb_le].
- exfalso;apply Cp;now right.
- exfalso;apply(Out false);exists pc;split;[exact Pc|rewrite Ret in Fetch;exact Fetch].
- exfalso;apply(Out true);exists pc;split;[exact Pc|rewrite Rev in Fetch;exact Fetch].
Qed.
End Qe5.
Module Qg6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Open Scope N_scope.
Import Qb9 Qe5 QbCD QbFb QS3 QlQ QvS QCk QuE.
Import ListNotations.
Definition Yk0(op:word 8):=List.In(w2n op)YfHK \/List.In(w2n op)YfZ3.
Definition YgAe:list N:=[53;64;86;87;92]++YfHK++YfZ3.
Definition YgAf:=List.filter(fun n=>negb(existsb(N.eqb n)YgAe))YfSX.
Import Qbd.
Lemma YgAg(op:word 8):List.In(N.to_nat(w2n op))YAJ.
Proof. apply List.in_seq;pose proof(w2n_lt op)as Small;change(dimword 8)with 256 in Small;lia. Qed.
Local Opaque YAJ.
Lemma YgAh:forall n,List.In n YgAf ->n=81 \/List.In n Yg40.
Proof.
assert(Check:forallb(fun x=>existsb(N.eqb x)(81::Yg40))YgAf=true).
{ unfold YgAf;rewrite remaining_bank_bytes_checked,funded_residual_bytes_checked;vm_compute;reflexivity. }
intros n I;pose proof(proj1(forallb_forall _ _)Check n I)as Found.
apply existsb_exists in Found as(v&In&Eq);apply N.eqb_eq in Eq;subst v.
destruct(List.in_inv In)as[H|H];[left;now symmetry|now right].
Qed.
Definition YH2(n:N):Prop:=List.In n YfP \/List.In n YgAY \/n=81 \/n=32 \/n=243 \/n=253.
Lemma YgAi {A} (f:A->bool)x xs:List.In x xs ->f x=true ->List.In x(List.filter f xs).
Proof. intros I E;apply filter_In;auto. Qed.
Lemma YgAj {A B} (f:A->B)x xs y:f y=x ->List.In y xs ->List.In x(List.map f xs).
Proof. intros<- I;now apply in_map. Qed.
Theorem YgAk {F}(s:state 64 F)(op:word 8): ~Yk0 op ->w2n op<>64 ->w2n op<>92 ->~Ye5 s op ->YH2(w2n op).
Proof.
intros No B T Price.
assert(Unpriced:~YeqW op)by(intro P;apply Price;now left).
assert(Bad:YqV(w2n op)=false).
{ destruct(YqV _)eqn:E;[|reflexivity].
exfalso;apply Unpriced;unfold YqV,YdBb,YdAr in E.
repeat rewrite orb_true_iff in E;repeat rewrite N.eqb_eq in E;repeat rewrite andb_true_iff in E;repeat rewrite N.leb_le in E.
destruct E as[[A|A]|[Sw|[Push|Static]]];unfold YeqW.
- right;right;right;right;right;exists false;exact A.
- right;right;right;right;right;exists true;exact A.
- right;right;now left.
- right;now left.
- now left. }
assert(In:List.In(w2n op)YgAf).
{ refine(YgAi(fun n=>negb(existsb(N.eqb n)YgAe)) (w2n op)YfSX _ _).
- unfold YfSX;refine(YgAj N.of_nat(w2n op) (List.filter(fun i=>negb(YqV(N.of_nat i)))YAJ) (N.to_nat(w2n op)) (N2Nat.id _)_).
refine(YgAi(fun i=>negb(YqV(N.of_nat i))) (N.to_nat(w2n op))YAJ _ _);[exact(YgAg op)|].
now rewrite N2Nat.id,Bad.
- apply Bool.negb_true_iff;destruct(existsb _ _)eqn:E;[|reflexivity].
apply existsb_exists in E as(v&Iv&Eq);apply N.eqb_eq in Eq;subst v;exfalso.
unfold YgAe in Iv;apply in_app_iff in Iv as[Bytes|Ar].
+destruct Bytes as[H|[H|[H|[H|[H|[]]]]]];try congruence;apply Unpriced;right;right;right.
*now left.
*right;left;exists false;now symmetry.
*right;left;exists true;now symmetry.
+apply No;now apply in_app_iff in Ar. }
destruct(YgAh _ In)as[H|H];[right;right;now left|].
destruct(YgAZ _ H)as[A|[A|A]];[now left|right;now left|right;right;now right].
Qed.
End Qg6.
Module QbSV.
Import QbSG QbSH QY Qa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QaG QaI QJ FrameIterationWork QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF FrameIterationWork.
Import Parameters.
Import Qhr QoG Qe8 QpW QaF Qb9.
Import Qjv QbED QbFa QbFb QbCD QlY QlE Qae QrL QbSF QbCM Q8R.
Import SourceSemantics.
Import Qg6.
Section Arithmetic.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qat.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@YmJ HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix:= (fun x:state 64 HostMemory.HostMemory=>YeT x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation RH:= (Yuv(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first).
Definition YgAl(head:state 64 HostMemory.HostMemory)lower:Prop:= (forall a b,reached driver head Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->lower<=clock b ->YZ0 head a b ->~Yeu3 a -> ~Ya b(strlit "go")(n2w 0) ->RH a ->RH b) /\ (forall a b(op:word 8),reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YZ0 head a b ->RH a -> (~Yk0 op ->w2n op<>64 ->w2n op<>92 ->~YdeO a op ->~Ye5 a op ->YH2(w2n op) -> (forall ev,YE a ev ->Ybk a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\ (Ix b ->~Yk0 op ->w2n op<>64 ->w2n op<>92 ->~Yf5p a op ->~Ye5 a op ->YH2(w2n op) ->W b)).
Lemma arithmetic_reads input ctxt s0 k s t op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Yk0 op ->eval s Yar=Some(ValWord(w2w op)) ->RH s ->evaluate(Yz,s)=(None,t) ->RH t.
Proof.
intros D start Site Check Fetch(I&Warm)Call.
split.
- destruct Warm as(ev&rec&a&b&Fr&Lo&Gap&St&Tables&_).
destruct(Y7G input ctxt s0 k s D Site)as(block&ws&B&Wk&Fit).
pose proof Tables as(hp&old&fresh&warm&H&Al&Max&_&_&_&_&_&Bs&_).
rewrite Bs in B;injection B as<-.
assert(Keep:(forall key,List.In key Yi7 ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall p,w2n ws+640<=w2n p ->w2n p+8<=scratchStart ->memory t p=memory s p).
{ destruct Check as[C|C].
+exact(proj2(YfRw input ctxt s0 k s t ev rec _ ws D Site(proj1(forallb_forall _ _)arithmetic_dispatch_bytes _ C)Fetch Fr Lo Gap St Wk Call)).
+exact(proj2(YfYz input ctxt s0 k s t ev rec _ ws D Site(proj1(YfZ4 _ C))Fetch Fr Lo Gap St Wk Call)). }
destruct Keep as(Keys&Mem).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
apply(YfYg s t bs pl rows n bo arr tx log builder msg fence first hp hp I H).
+unfold Yn;rewrite Keys by(cbn;auto);exact H.
+exact Al.
+exact(conj(N.le_refl _)Max).
+apply Keys;cbn;auto.
+apply Keys;cbn;auto.
+exact Dom.
+exact Byte.
+intros p A Z;apply Mem;change(w2n hp<=scratchStart)in Max;lia.
- destruct Check as[C|[C|[C|[]]]].
+exact(YfHM input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site C Fetch Warm Call).
+exact(QbSF.leaf8 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site(eq_sym C)Fetch Warm Call).
+exact(QbSF.leaf74 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site(eq_sym C)Fetch Warm Call).
Qed.
Theorem YgAm input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YgAl head lower ->Yg8x bs pl rows n bo arr tx log builder msg fence first head lower.
Proof.
intros D start Root(Finish&Other);split;[exact Finish|].
intros a b op At Fetch Run Time Origin Live.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(classic(Yk0 op))as[Ar|No].
- destruct(arithmetic_reads input ctxt s0 k a b op D Site Ar Fetch Live Run)as(I&A).
split;intros;assumption.
- destruct(Other a b op At Fetch Run Time Origin Live)as(Index&Next).
destruct(N.eq_dec(w2n op)64)as[H|N64].
+split.
*intros;refine(Yg9s input ctxt s0 k a b bs pl rows n bo arr tx log builder msg fence first D Site _(proj1 Live) (proj2 Live)Run).
unfold w2w in Fetch;now rewrite H in Fetch.
*intros;exact(QbSF.leaf64 input ctxt s0 k a b op bs pl rows n bo arr tx log builder msg fence first D Site H Fetch(proj2 Live)Run).
+destruct(N.eq_dec(w2n op)92)as[H|N92].
*split.
-- intros;refine(Yg9t input ctxt s0 k a b bs pl rows n bo arr tx log builder msg fence first D Site _(proj1 Live) (proj2 Live)Run).
unfold w2w in Fetch;now rewrite H in Fetch.
-- intros;exact(YfHi input ctxt s0 k a b op bs pl rows n bo arr tx log builder msg fence first D Site H Fetch(proj2 Live)Run).
*split.
-- intros NI NP;exact(Index No N64 N92 NI NP(YgAk a op No N64 N92 NP)).
-- intros Ib NW NP;exact(Next Ib No N64 N92 NW NP(YgAk a op No N64 N92 NP)).
Qed.
End Arithmetic.
End QbSV.
Module QeD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qe5 Qat Qa5 QaR QaI Qbr Qb8.
Open Scope N_scope.
Import Qg3 QfP Qa3 QFX QRz FrameIterationWork QaG Qcq Qet QZ Qbv BBCopy QkT Qab.
Local Opaque evaluate guestAst.
  Definition YDr {F}(s:state 64 F)base credit:Prop:=YeY s credit/\exists ev rec,YE s ev/\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ YdH s ev/\chain_aligned s base rec ev/\ Yj s base 16=panSem.Word(n2w 0).
Definition Yli {F}(s:state 64 F):Prop:=exists base credit,YDr s base credit/\credit<=30000002.
Lemma YgAn {F}(head:state 64 F): (exists n,YAa 1 head=Some n/\n<=30000002) -> (forall ev,YE head ev ->YdH head ev) ->Yli(Yc8 head).
Proof.
intros(n&Pot&Limit)Al.
destruct(YdXn head n Pot)as(ev&rec&E&C&Kind).
assert(G:YeY head n)by(apply YZ9;exists 1%nat;exact Pot).
exists rec,n;split;[split;[exact(YKV head(Yc8 head)n eq_refl eq_refl G)|]|exact Limit].
exists ev,rec;split;[exact E|split;[exact C|split;[exact(Al ev E)|split;[constructor|exact Kind]]]].
Qed.
Definition YgAo {F}(x y:state 64 F):Prop:=forall base credit,YDr x base credit ->credit<=30000002 ->exists next,YDr y base next/\next<=credit.
Definition meter_steps {F}(head:state 64 F)cut:Prop:=forall x y,driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut<clock y ->YgAo x y.
Lemma YgAp {F}(head:state 64 F)cut:Yli(Yc8 head) ->meter_steps head cut ->forall x,driver_prefix head x ->Yan Yaq x=true ->cut<clock x ->Yli x.
Proof.
intros Entry Next x Past;induction Past as[|x y Past IH On Step];[intros;exact Entry|].
intros Active Time.
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock y<=clock x-1)in Le.
destruct(IH On ltac:(lia))as(base&n&Live&Limit).
destruct(Next x y Past On Step Active Time base n Live Limit)as(m&P&Bound).
exists base,m;split;[exact P|lia].
Qed.
Lemma Yry {F}(x s:state 64 F):Yli x ->Yl s=Yl x ->Yem s/\(forall ev,YE s ev ->YL5(memory s)ev=true) /\ (forall op,~YgAa s op).
Proof.
intros(base&credit& (Gas&ev&rec&Act&C&Al&_) &Limit)Frame.
destruct(YayF x credit Gas)as(e&rc&tail&E&R&_&Weight).
unfold YE in Act;rewrite Act in E;injection E as<-.
assert(Cap:w2n(Y8(memory x)ev 64)<=30000002).
{ assert(L:Ybk x ev 64<=credit).
{ rewrite Weight;change(Ybk x ev 64<=Ybk x ev 64+Ybk x ev 192+1+Ygn x ev rc+YgY x tail);lia. }
unfold Ybk in L;rewrite Ybs in L;change(w2n(Y8(memory x)ev 64)<=credit)in L;lia. }
assert(Actual:forall v,YE s v ->v=ev).
{ intros v A;unfold YE in A;rewrite(f_equal(@globals 64 _)Frame:globals s=globals x),Act in A;now injection A. }
assert(Mem:memory s=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(Len:w2n(Y8(memory x)ev 32)mod 32=0).
{ destruct Al as(w&Word&Al);rewrite Ybs in Word;injection Word as<-;exact Al. }
split;[|split].
- intros v A;rewrite(Actual v A),Mem;unfold Yzc;apply andb_true_iff;split;[now apply N.eqb_eq|apply N.leb_le;lia].
- intros v A;rewrite(Actual v A),Mem;apply Ye23;[exact Al|lia].
- intros op(v&A&Bad);rewrite(Actual v A),Mem in Bad;intuition lia.
Qed.
End QeD.
Module Qmj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QaG QJ QeD Qa3 Qet QZ QPa QAi QaJw Qbn Qar3 QxS QxY Q9a QxG Qer FrameIterationWork Qa5 Qbr QaI Qcs QcM QQ QG QY Qas Qcj Qai Qab Qac QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YCa {F}(s:state 64 F)base:Prop:=exists ev rec,YE s ev/\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ YdH s ev/\chain_aligned s base rec ev/\Yj s base 16=panSem.Word(n2w 0).
  Definition YFK {F}(x y:state 64 F)credit:Prop:=forall e,YsQ(dec_clock x)y e ->YQt e ->YQH e=false ->YQl e=false ->exists next,YeY y next/\next<=credit.
Lemma YgAq {F}(start x y:state 64 F)credit:mapped x ->Y7 x ->YbX start x ->evaluate(YR,dec_clock x)=(None,y) ->YeY x credit ->YFK x y credit ->exists next,YeY y next/\next<=credit.
Proof.
intros M Arena(ev&rec&tail&root&stack&Stack&Nest&Ch&_)Run Gas Other.
assert(Head:Ydyn x)by(exists ev,rec,tail,root,stack;auto).
assert(Geo:YayZ x).
{ intros a b rest Current;destruct(YcBt _ _ _ _ Current)as(d&I).
apply YcBk;exact(proj1(Ydyo x d a b rest Head I)). }
assert(Operands:Ybt9 x).
{ intros a b rest Current;destruct(YcBt _ _ _ _ Current)as(d&I).
destruct Arena as(hp&fp&sp&Ptr&Order).
exact(YcBo x a b rest hp fp sp Ptr Order(proj2(proj2(Ydyo x d a b rest Head I)hp fp sp Ptr))). }
destruct(classical_dec(exists next,YeY y next/\next<=credit))as[Done|No];[exact Done|].
destruct(Ydym x y credit M(proj1(proj2(proj2(proj1 Stack))))Geo(fun _ _ _=>Operands) (fun _ _ _=>conj Operands Arena) (fun e E Need Push Imm _=>False_rect _(No(Other e E Need Push Imm)))Run Gas)as(m&P&Bound).
exists m;split;[exact P|lia].
Qed.
Definition YgAr {F}(start head:state 64 F)cut:Prop:=forall x y,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut<clock y ->YbX start x ->Y7 x ->forall base credit,YDr x base credit ->credit<=30000002 ->YCa y base/\YFK x y credit.
Theorem YgAs {F}(start head:state 64 F)lower cut:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=cut -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->cut<clock x ->YbX start x) ->YgAr start head cut ->meter_steps head cut.
Proof.
intros M B Root U P Le Earlier Steps x y Prefix On Run Next Time base credit Live Cap.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
pose proof(reached_trans _ _ _ _ _ _ Root(Yck head x Prefix))as At.
pose proof(Yma start x Yb7 lower M B U P eq_refl At ltac:(lia))as Ar.
pose proof(Earlier x Prefix On ltac:(lia))as Head.
destruct(Steps x y Prefix On Run Next Time Head Ar base credit Live Cap)as(Al&Other).
destruct(YgAq start x y credit(path_mapped _ _ _ _ M At)Ar Head Run(proj1 Live)Other)as(m&Gas&Bound).
exists m;exact(conj(conj Gas Al)Bound).
Qed.
End Qmj.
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
Import QqN Q1j QOi QBu QZ QT QmF Qqn QU QbZ QiP Qcq Qaa Qao QbI QzK Qbm QTB QQ QbCt Qoe QbES QbCu Qy6 Qbb QfH Qbd Qfd Qir Qac Qaq QJ QbD Qaj Qbv QY QN QG QdY QHV QFO QmS Qae Qak Qom Qas.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YgAt {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(ev rec:word 64)(P:state 64 F->Prop)o:Yjs mark(effect_function YXW 5)body=true ->panSem.code start=Yi ->reached QG.entry_call start body e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,(Yz7 f=true \/f=strlit "charge_gas") ->YN site f args ->YcQ body e P site f args) -> (forall u z amount rv,reached QG.entry_call start Ydb u ->mapped u ->P u ->YaB u ev rec ->Yad u ev ->Y7 u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydb,u)=(Some(panSem.Return rv),z) ->P z) -> (forall q,mark q=true ->forall x r z,reached body e q x ->Yjw e x ev rec ->evaluate(q,x)=(r,z) ->YaZ r ->globals z=globals x/\YdS x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32))) -> (forall x z,globals z=globals x ->YdS x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->Yad x ev ->YaB x ev rec ->YaB z ev rec ->P x ->P z) ->P e ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(body,e)=(o,y) ->YaZ o ->P y.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjw e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YDC e x z ev rec D Bx))).
refine(proj1(YBq body e Q T _(YpQ _ _ Q T YXW _ M 5)M mark _ body Check e o y(reached_root _ _) (conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YXW in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Pop|Chg]|Pca]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkR body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGf Look)as ->.
exact(Y50(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args(or_intror eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkR body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHx x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkR body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHx x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YOK Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YQX _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk2 _(YkB 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk2 _(YkB 4)Ydb ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px&Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G&W).
pose proof Bx as(Bk&Bf&Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:Yjw e z ev rec)by(apply(Y7B e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.
Lemma YgAu {F}(start e y:state 64 F)(ev rec hp0 cur gas:word 64)(P:state 64 F->Prop)o:panSem.code start=Yi ->reached QG.entry_call start Ywn e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,(Yz7 f=true \/f=strlit "charge_gas") ->YN site f args ->YcQ Ywn e P site f args) -> (forall u z amount rv,reached QG.entry_call start Ydb u ->mapped u ->P u ->YaB u ev rec ->Yad u ev ->Y7 u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydb,u)=(Some(panSem.Return rv),z) ->P z) -> (forall x z,globals z=globals x ->(forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a) ->YaB x ev rec ->YaB z ev rec ->P x ->P z) ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->Yn e hp0 ->w2n hp0<=scratchStart ->P e ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(Ywn,e)=(o,y) ->YaZ o ->P y.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT L G G2 Al Lim He High Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjw e x ev rec/\Yn x hp0).
assert(T2:forall x z,Yx z=Yx x ->Q x ->Q z).
{ intros x z D(Px&Bx&Hx);split;[exact(Same x z D Px)|split;[exact(YDC e x z ev rec D Bx)|unfold Yn in*;rewrite(f_equal snd D:globals z=globals x);exact Hx]]. }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine(proj1(YBq Ywn e Q T _(YpQ _ _ Q T YfTM _ M 5)M YfJE _ Ywn mcopy_rule_checked e o y(reached_root _ _) (conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))He))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfTM,YXW in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Cost].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkR Ywn e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGf Look)as ->.
exact(Y50(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
*unfold Yn in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args(or_intror eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkR Ywn e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHx x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
*unfold Yn in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkR Ywn e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHx x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
*unfold Yn in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YOK Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YQX _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk2 _(YkB 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yn in*;rewrite Kz by(vm_compute;tauto);exact Hx.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk2 _(YkB 4)Ydb ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSj(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Vx(Ybs _ _ _)Body)as(Mf&Gf).
apply(T2 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact(conj Px(conj(conj Bk(conj Bf Ba))Hx))].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysq x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
- intros q Check x r z At(Px&Bx&Hx)Body Fl;apply YfJF in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
pose proof(YfTL x z r Cx Body Fl)as ->.
destruct(YfTK x z hp0 Cx Hx Body)as(Hz&Ko).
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
pose proof(YOy _ _ _ _ _ _ Outside Closed RootS(proj1 M)(reached_trans _ _ _ _ _ _ At AtQ)Mark)as Lex.
exact(mcopy_record_word e x' q args ev rec _ cur _ gas _ hp0 a' tp M Fr(proj1(proj1 Se))(Ybs _ _ _)(Ybs _ _ _)L(Ybs _ _ _)G G2 Al Lim He High Lex Here'(proj2 Stack)(proj2(proj2(proj2(proj1 Stack))))Spx Tr Rlo Prot'). }
assert(Bz:Yjw e z ev rec)by(apply(Y7B e x z ev rec Fr Gap Gz);[intros a A;apply Keep;right;exact A|exact Bx]).
split;[exact(HT x z Gz Keep(proj1 Bk)(proj1(proj1 Bz))Px)|split;[exact Bz|exact Hz]].
Qed.
End QbSW.
Module QbSX.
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
Import Qy7 QbIA QbI9 QZ QT QU Qfr QfX QJt QbZ QaF Qao QbI QaU QwR Qbm QQ Qbd Qir QgA QaA Qbn QJ Qab QN QG Qap Qa3 QfS Qt8 Qc2 Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import ListNotations.
Lemma YgAv {F}(x z:state 64 F)ev rec err rv:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YaB x ev rec ->Ya x(strlit "err")err ->evaluate(Yh guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap((Ev&Cur& (empty&Empty) &_) &_)Arg Body.
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(Ycm _ _ _ M Fr);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yj x ev 64)as[reg]eqn:R;destruct(Yj x ev 192)as[spill]eqn:S;destruct(Yj x ev 184)as[spent]eqn:P.
pose proof(Ye1 x ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(Ye1 x ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,Ybk;rewrite R,S.
exact(Yaxu x z ev rec empty err reg spill spent rv(proj1 M)Ev Cur Empty Gap Room Arg Left Debt P(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.
Theorem YgAw {F}(s t:state 64 F)ev rec(op:word 64)f body: (exists cost,Yf6 op dispatcher=Some(cost,Some(Yki f))) ->FLOOKUP Yi f=Some([],(body,One)) -> (forall o y,evaluate(body,set_locals FEMPTY(dec_clock(YaY s op)))=(o,y) ->YaZ o ->YaB y ev rec/\spendable y ev<=spendable s ev) ->eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->evaluate(Yz,s)=(None,t) ->spendable t ev<=spendable s ev.
Proof.
intros Route Fn Keep Fetch M Fr Gap Call.
set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YaB z ev rec/\spendable z ev<=spendable s ev).
{ intros z r Run Good.
apply(YzH en z _ _ _(fun x=>YaB x ev rec/\spendable x ev<=spendable s ev)r Route(Yxk _ _ Fn)eq_refl M);[| |exact Run|exact Good].
- intros x y D(W&B);split;[exact(Yey x y ev rec D W)|].
unfold spendable,Ybk,Yj;rewrite(f_equal fst D:memory y=memory x);exact B.
- intros y o Body Flow;apply(Keep o y Body);destruct o;exact Flow||contradiction. }
destruct(YaD YF Yz s)as(kk&W).
destruct(YgS s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&B);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
change(spendable(Yl t)ev<=spendable s ev);rewrite End.
exact(N.le_trans _ _ _(YgAv entry u ev rec err v Mz Fr Gap Lz Arg Body)B).
Qed.
Theorem YgAx {F}(start s t:state 64 F)(rev:bool)ev rec:mapped start ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w(YMA rev))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->Yad s ev ->Y7 s ->evaluate(Yz,s)=(None,t) ->spendable t ev<=spendable s ev.
Proof.
intros Ms Root Fetch M Fr Gap Live Buf Arena Call.
pose proof(Yfem start s t _ _ _(output_nullary rev) (output_code rev)Root Fetch M Call)as Hit.
refine(YgAw s t ev rec _ _ _(output_nullary rev)(output_code rev)_ Fetch M Fr Gap Call).
intros o y Body Flow;split.
- exact(proj1(Yfel start _ y rev ev rec o Ms Hit M Fr Gap Buf Arena Live Body Flow)).
- exact(Yfep start _ y rev ev rec o Ms Hit M Fr Gap Buf Arena(proj1 Live)Body Flow).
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
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QeR QqN Q1j QOi QgT QBu QT Qa2 QmF QU QbZ QiP Qan Qaa Qao QbI QzK QDn Qbm QQ Qy6 Qbd Qfd Qir Qac Qaq QJ QbD Qaj QY QN QG QdY QHV QFO Qae Qak Qom Qas Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YgAy {F}(start e y:state 64 F)(ev rec hp0 st pad:word 64)(P:state 64 F->Prop)o:panSem.code start=Yi ->reached QG.entry_call start Ysg e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,(Yz7 f=true \/f=strlit "charge_gas") ->YN site f args ->YcQ Ysg e P site f args) -> (forall u z amount rv,reached QG.entry_call start Ydb u ->mapped u ->P u ->YaB u ev rec ->Yad u ev ->Y7 u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydb,u)=(Some(panSem.Return rv),z) ->P z) -> (forall x z,w2n hp0+32<=w2n Yy ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->YaB x ev rec ->YaB z ev rec ->P x ->P z) ->Yn e hp0 ->w2n YG<=w2n hp0 ->w2n hp0<=w2n Yy ->FLOOKUP(globals e)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals e)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YG ->P e ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(Ysg,e)=(o,y) ->YaZ o ->P y.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT He Hf Hlim Ste Pde As Ap Sp Pf Pe Se Be Ae Run Flow.
pose proof Fr as(Pf0&Roof&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjw e x ev rec/\Yn x hp0/\ FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad)).
assert(T2:forall x z,Yx z=Yx x ->Q x ->Q z).
{ intros x z D(Px&Bx&Hx&Sx&Dx);pose proof(f_equal snd D:globals z=globals x)as G.
split;[exact(Same x z D Px)|split;[exact(YDC e x z ev rec D Bx)|]].
unfold Yn in*;rewrite G;exact(conj Hx(conj Sx Dx)). }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine(proj1(YBq Ysg e Q T _(YpQ _ _ Q T YfMx _ M 5)M YfNr _ Ysg YfOF e o y(reached_root _ _) (conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))(conj He(conj Ste Pde))))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx&Sx&Dx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfMx in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfOG x z _ args p ls rt r(or_introl eq_refl)(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkR Ysg e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGf Look)as ->.
exact(Y50(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Chg;subst f.
pose proof(YfOG x z _ args p ls rt r(or_intror(or_introl eq_refl))(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args(or_intror eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkR Ysg e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YHx x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YOK Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YQX _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk2 _(YkB 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof(YfOH x z args Ydb ls rt r(proj1 Mx)Enter Body)as Ks.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yn in*;rewrite Kz by(vm_compute;tauto);rewrite !Ks by(cbn;tauto);exact(conj Hx(conj Sx Dx)).
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk2 _(YkB 4)Ydb ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Check x r z At(Px&Bx&Hx&Sx&Dx)Body Fl;apply YfNs in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
assert(HLv:w2n Yy=2952790016)by reflexivity.
change scratchStart with 2952790016 in Rlo.
assert(RB:forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->Q y').
{ intros y' L32 Gy Ky.
assert(Bz:Yjw e y' ev rec)by(apply(Y7B e x y' ev rec Fr Gap Gy);[intros a A;apply Ky;right;lia|exact Bx]).
split;[exact(HT x y' L32 Gy Ky(proj1(proj1 Bx))(proj1(proj1 Bz))Px)|split;[exact Bz|]].
unfold Yn in*;rewrite Gy;exact(conj Hx(conj Sx Dx)). }
assert(RPush:YSJ Ysg e Q(strlit "stack_push")).
{ unfold YSJ;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "stack_push")args)(strlit "stack_push")args)by exact(conj eq_refl eq_refl).
pose proof(HS _(strlit "stack_push")args(or_introl eq_refl)Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)as Pu.
pose proof(YkR Ysg e e ev rec _(strlit "stack_push")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0)as Bku.
pose proof(YfOJ y0 u args b ls sh o0(proj1 My)Enter Body0)as K.
assert(Kf:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals y0)(strlit "frame_mem_ptr")).
{ pose proof Enter as(vs&_&L&_);rewrite(proj1 My)in L.
assert(Kc:preserves_key(strlit "frame_mem_ptr")8(strlit "stack_push")=true)by(vm_compute;reflexivity).
exact(YbL(strlit "frame_mem_ptr")8(strlit "stack_push")Kc vs b ls sh L(set_locals ls(dec_clock y0))u o0(proj1 My)Body0). }
destruct(YEa y0 args b ls sh(proj1 My)Enter)as(-> &Width).
pose proof(proj1(proj1 Bk))as(Vy&_&_&Sty).
pose proof(Ydbc(set_locals ls(dec_clock y0))u ev o0 My Fr Vy Sty Width Body0 Fl0 Bf)as Bfu.
destruct o0 as[[| | | |rv|tag ex|evt]|];try contradiction Fl0.
- split;[exact Pu|split;[split;[exact Bku|split;[exact Bfu|exact(YfOI(set_locals ls(dec_clock y0))u rv My Ba Body0)]]|]].
unfold Yn in*;rewrite !K by(cbn;tauto);exact(conj Hy(conj Sy Dy)).
- change(tag=strlit "EvmErr")in Fl0;subst tag.
destruct Sty as(base&sp&cap&fp&top&B8&S16&C232&Le& (Pos&Le1024) &_).
destruct(YQ9(set_locals ls(dec_clock y0))u ev sp cap ex My Fr Vy S16 C232 Le Le1024 Body0)as(_&_&Eq).
exact(T2 y0 u Eq(conj Py(conj(conj Bk(conj Bf Ba))(conj Hy(conj Sy Dy))))). }
assert(RPc:YSJ Ysg e Q(strlit "pc_add")).
{ unfold YSJ;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "pc_add")args)(strlit "pc_add")args)by exact(conj eq_refl eq_refl).
pose proof(YfOG y0 u _ args b ls sh o0(or_intror(or_intror eq_refl))(proj1 My)Enter Body0)as K.
split;[exact(HS _(strlit "pc_add")args(or_introl eq_refl)Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)|split;[split;[|split]|]].
- exact(YkR Ysg e e ev rec _(strlit "pc_add")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0).
- apply(Yjm y0 u ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YHx y0 u(strlit "pc_add")args b ls sh ev o0 ltac:(vm_compute;reflexivity)My(proj1(proj1(proj1 Bk)))Enter Body0).
- destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(unfold kkeys;cbn;tauto);auto.
- unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hy(conj Sy Dy)). }
exact(YfOE x z r Q Ysg e hp0 st pad Cx Hx Hf Hlim Sx Dx As Ap Sp Pf RB T2 RPush RPc At Body Fl).
Qed.
End QbSY.
Module Qh0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ6 QbFb QbFa QbED QLH QyS Q8R Q9v QOr QUt QZ Qd3 QlQ QbZ QaF Qaa Qao QlY QU6 QwR QfJ QQ Qbd Qac QJ Q3U QN QG QkI QUS QbEE.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.
Import ListNotations.
Definition YgAz:list N:=[86;87;92;53;64;4;5;6;7;9;8;74].
Definition YgB0 {F}(s:state 64 F):=exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n bs+80<=scratchStart.
Lemma YgB1 input ctxt s0 k s t ev rec b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w b)) ->List.In b YgAz ->YgB0 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(Yz,s)=(None,t) ->YdL s t ev rec/\Yj t ev 32=Yj s ev 32.
Proof.
intros D start M0 At Fetch Byte(bs&Bs&Fit)Fr Gap Live Call.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Class:YmL ev rec(ev+n2w 32)%w).
{ split;[right;lia|intros i I E;apply(f_equal w2n)in E;rewrite O in E;cbn in I;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia]. }
assert(Apart:YuM s ev(ev+n2w 32)%w).
{ intros bank c B C;destruct(proj2(proj2(proj2(proj1 Live))))as(base&h&cap&fp&top&B' &_&C' &_&_&_&L&_).
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;right;lia. }
set(addr:=(ev+n2w 32)%w).
assert(High:scratchStart<=w2n addr)by(unfold addr;pose proof(proj1 Fr);lia).
assert(Hand:Ye3 ev rec addr).
{ unfold addr;split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq;rewrite O in Eq.
- cbn in I;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Cell:cellP s ev rec addr(memory s addr))by(exact(conj Live(conj Apart eq_refl))).
assert(Jump:forall c,b=YGu c ->YdL s t ev rec/\Yj t ev 32=Yj s ev 32).
{ intros c ->;split;[exact(YfJO c s t ev rec Fetch M Fr Gap Live Call)|].
exact(YfKU c s t ev rec addr Fetch M Fr Gap Class(proj2 Class 0(or_introl eq_refl))Hand Cell Call). }
destruct Byte as[<-|[<-|[<-|[<-|[<-|Ar]]]]].
- exact(Jump false eq_refl).
- exact(Jump true eq_refl).
- split;[exact(YfS0 input ctxt s0 k s t ev rec D At Fetch M Fr Gap Live Call)|].
exact(YfS4 input ctxt s0 k s t ev rec addr D At Fetch M Fr Gap Class Hand High Cell Call).
- split;[exact(YfKN input ctxt s0 k s t ev rec D At Fetch M Fr Gap Live Call)|].
destruct calldata_nullary_route as(R&Fn).
exact(YfKs input ctxt s0 k s t ev rec _ _ _ addr D R Fn(YfKr input ctxt s0 k ev rec addr(memory s addr)D Fr Gap Class High)At Fetch M Fr Gap Hand Cell Call).
- split.
+exact(YUT input ctxt s0 k s t ev rec(n2w 64)D At ltac:(vm_compute;reflexivity)Fetch M Fr Gap Live Call).
+exact(YfLF start s t ev rec addr bs _ M0 At ancestor_byte_checked Fetch Fr Gap Class Hand Bs Fit ltac:(right;lia)Cell Call).
- destruct(Y7G input ctxt s0 k s D At)as(q&ws&B&W&Digits).
rewrite Bs in B;injection B as<-.
change(List.In b(YfWA++YfZ3))in Ar.
apply in_app_iff in Ar as[A|A].
+assert(C:YfHG(n2w b)=true/\Y1X(n2w b)=true).
{ destruct A as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;split;reflexivity. }
split;[exact(YUT input ctxt s0 k s t ev rec _ D At(proj2 C)Fetch M Fr Gap Live Call)|].
exact(YfRs input ctxt s0 k s t ev rec addr ws _ D At(proj1 C)Fetch Fr Gap Class Hand W ltac:(lia)Cell Call).
+destruct(YfZ4 b A)as(C&Pr).
split;[exact(YUT input ctxt s0 k s t ev rec _ D At Pr Fetch M Fr Gap Live Call)|].
exact(YfYv input ctxt s0 k s t ev rec addr ws _ D At C Fetch Fr Gap Class Hand W ltac:(lia)Cell Call).
Qed.
End Qh0.
Module QbSZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qmj QeD Qet QaG Qao Qn5 QDv QDK QtQ Qhv Qgi QZ Qaa.
Open Scope N_scope.
  Lemma YgB2 {F}(s:state 64 F)base rec ev:chain_aligned s base rec ev ->YcMU ev rec base.
Proof.
intro Ch;induction Ch as[ev|rec ev parent prev Gap Fr High Room Fp P V Al Ch IH].
- now left.
- right;destruct IH as[->|[H R]];pose proof(w2n_lt parent);lia.
Qed.
Lemma YgB3 ev rec a:w2n rec+104<=w2n ev ->YLD rec ev a ->YOo ev rec a.
Proof.
intros Gap[[Small|High]|Large].
- replace a with(rec+n2w(w2n a-w2n rec))%w.
+apply Y6W;[exact Gap|now left|lia|lia].
+apply w2n_11;rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
- split;[now right|];intro E;subst a;rewrite Yo in High by(pose proof(w2n_lt ev);lia);lia.
- replace a with(rec+n2w(w2n a-w2n rec))%w.
+apply Y6W;[exact Gap|now left|lia|lia].
+apply w2n_11;rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma YgB4 {F}(s t:state 64 F)base ev rec:w2n rec+104<=w2n ev ->chain_aligned s base rec ev ->Yj s base 16=panSem.Word(n2w 0) ->Yd9 s t ev rec ->chain_aligned t base rec ev/\Yj t base 16=panSem.Word(n2w 0).
Proof.
intros Gap Ch Kind Keep;split.
- apply(YdGP s t base rec ev Ch);intros a M;exact(Keep a(YgB3 ev rec a Gap M)).
- unfold Yj;rewrite Keep;[exact Kind|].
apply Y6W;[exact Gap|exact(YgB2 s base rec ev Ch)|lia|lia].
Qed.
Theorem YgB5 {F}(s t:state 64 F)base credit ev rec:YDr s base credit ->YE s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->Yd9 s t ev rec ->YE t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) -> (Yj t ev 32=Yj s ev 32 \/YdH t ev) ->YCa t base.
Proof.
intros(_&e&r&A&C&Al&Ch&Kind)E R Gap Keep At Rt Len.
unfold YE in A,E;rewrite E in A;injection A as<-;rewrite R in C;injection C as<-.
exists ev,rec;split;[exact At|split;[exact Rt|split]].
- destruct Len as[Same|L];[exact(YsB s t ev Al Same)|exact L].
- exact(YgB4 s t base ev rec Gap Ch Kind Keep).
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
Import QeR Qet QaI QJ Qab QZ QfX Qgi QbZ Qwf QaF Qaa FrameIterationWork Qa5 Qao QaU Qbm Qbr QaR QQ QbF Qbd Qfd QaA QN Qap QkI Qf0.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YgB6 {F}(s t:state 64 F)ev rec op fuel:Yxl YcP fuel op=true ->eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(Yz,s)=(None,t) ->Yj t ev 32=Yj s ev 32.
Proof.
intros Check Fetch M Fr Gap Live Call;set(en:=YaY s op).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Class:YmL ev rec(ev+n2w 32)%w).
{ split;[right;lia|intros i I E;apply(f_equal w2n)in E;rewrite O in E;cbn in I;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia]. }
assert(Apart:YuM s ev(ev+n2w 32)%w).
{ intros b c B C;destruct(proj2(proj2(proj2(proj1 Live))))as(base&h&cap&fp&top&B' &_&C' &_&_&_&L&_).
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;right;lia. }
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YaB z ev rec/\Yj z ev 32=Yj s ev 32).
{ intros z r Run Good;unfold Yxl in Check;destruct(Yf6 op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(Yly _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
assert(Flow:YaZ r)by(destruct r;exact Good||contradiction).
split;[exact(Y09 leaf en z ev rec fuel r Check M Fr(proj1 Live) (proj1(proj2 Live)) (proj2(proj2 Live))Run Flow)|].
exact(Yf8X leaf en z ev rec fuel r _ Check M Fr Gap Live Apart Class Run Flow). }
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&Before);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(proj1 Lz)as(E&C&Empty&_).
destruct(Qf0.exception_table_frame entry u ev rec err v Mz Empty E C Fr Gap Arg Body)as(_&Keep).
rewrite<-Before;unfold Yj;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
apply Keep;split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq;rewrite O in Eq.
+cbn in I;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
+rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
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
Import QeR QbSa QbI8 QfK QZ QT QU QlQ Qfb QbZ Qwf QRx QEy QvN QaF Qaa Qao QaU QwR Qbm QQ Qbd Qfd Qaj QlN QN QSa QLw Qad.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.
Lemma YgB7 {F}(s t:state 64 F)ev rec i j sp rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YaB s ev rec ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->Yj t ev 32=Yj s ev 32.
Proof.
intros M Fr Gap I J Height Li Lj((Ev&R&Empty&Placed) &Bank&Record)Run.
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fp&Lo&Order&End).
rewrite Height in H;injection H as<-.
destruct(Ye08 s t ev i j sp b c rv M Fr Ev I J Height B Fit Size Li Lj Run)as(G&Keep).
unfold Yj;apply Keep;right;rewrite Yo by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition length_state {F}(origin x:state 64 F)ev rec:=YaB x ev rec/\Yj x ev 32=Yj origin ev 32.
Lemma YgB8 {F}(origin x y:state 64 F)ev rec:Yx y=Yx x ->length_state origin x ev rec ->length_state origin y ev rec.
Proof.
intros D(S&K);split;[exact(Yey x y ev rec D S)|].
unfold Yj;rewrite(f_equal fst D:memory y=memory x);exact K.
Qed.
Lemma YgB9 {F}(origin x y:state 64 F)ev rec stmt fuel rr:w2n rec+104<=w2n ev ->Yel(effect_function YcP fuel)stmt=true ->mapped x ->YH ev ->length_state origin x ev rec ->evaluate(stmt,x)=(rr,y) ->YaZ rr ->length_state origin y ev rec.
Proof.
intros Gap Check M Fr((St&Bk&R) &W)E Flow;split.
- exact(Y09 stmt x y ev rec fuel rr Check M Fr St Bk R E Flow).
- exact(eq_trans(YfeX stmt x y ev rec fuel rr Check M Fr Gap(conj St(conj Bk R))E Flow)W).
Qed.
Lemma YgBA {F} b(s t:state 64 F)ev rec r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->length_state s t ev rec.
Proof.
intros Range O M Fr Gap Live Run Flow.
refine(Ye0B ev rec(fun x=>length_state s x ev rec)_ _ _ _ b s t r Range O M Fr _ Run Flow).
- exact(fun x y=>YgB8 s x y ev rec).
- intros x(S&_);exact(proj1 S).
- exact(fun stmt x y fuel rr=>YgB9 s x y ev rec stmt fuel rr Gap).
- intros x y i j sp rv Mx Fx I J H Li Lj(S&W)E.
split;[exact(proj1(Ye0C x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E))|].
exact(eq_trans(YgB7 x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E)W).
- exact(conj Live eq_refl).
Qed.
Lemma YgBB {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:w2n rec+104<=w2n ev ->mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->length_state origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaZ r ->length_state origin t ev rec.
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
apply(YgB8 origin u(set_locals(locals s)u)ev rec eq_refl).
destruct Live as(L&W).
destruct(Ye0C en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)as(N&K).
exact(conj N(eq_trans(YgB7 en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)W)).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YA0(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YgBC {F} exchange(s t:state 64 F)ev rec:eval s Yar=Some(ValWord(n2w(YMk exchange))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(Yz,s)=(None,t) ->Yj t ev 32=Yj s ev 32.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=YaY s(n2w(YMk exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->length_state s z ev rec).
{ intros z r Run Good;destruct(Ye1R exchange)as(Route&Look).
apply(YzH en z _ _ _(fun x=>length_state s x ev rec)r Route Look eq_refl M(fun x y=>YgB8 s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(S:length_state s entry ev rec)by(exact(conj Live eq_refl)).
destruct exchange; [refine(Ye16 ev rec(fun x=>length_state s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)|refine(Ye15 ev rec(fun x=>length_state s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)];first[exact(fun x(w:length_state s x ev rec)=>proj1(proj1 w)) |exact(fun x y=>YgB8 s x y ev rec) |exact(fun x y a b i j sp r=>YgBB s x y ev rec a b i j sp r Gap)|idtac].
all:exact(fun stmt x y fuel rr=>YgB9 s x y ev rec stmt fuel rr Gap). }
exact(YfeY s t ev rec _ Fetch M Fr Gap Action Call).
Qed.
Theorem YgBD {F}(s t:state 64 F)ev rec hp b:YqV b=true ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YaB s ev rec ->evaluate(Yz,s)=(None,t) ->Yj t ev 32=Yj s ev 32.
Proof.
intros Check Fetch M Fr Low Gap Hp Hi Live Run;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+exact(YgBC false s t ev rec Fetch M Fr Gap Live Run).
+exact(YgBC true s t ev rec Fetch M Fr Gap Live Run).
- apply orb_true_iff in Old as[Swap|Other].
+apply andb_true_iff in Swap as(L&H);apply N.leb_le in L,H.
refine(YfeY s t ev rec _ Fetch M Fr Gap _ Run).
intros z r E Flow;exact(YgBA b(YaY s(n2w b))z ev rec r(conj L H)eq_refl M Fr Gap Live E Flow).
+apply orb_true_iff in Other as[Push|Static].
*apply andb_true_iff in Push as(L&H);apply N.leb_le in L,H.
refine(YfeY s t ev rec _ Fetch M Fr Gap _ Run).
intros z r E Flow;set(en:=YaY s(n2w b))in*.
split;[exact(proj1(Ydz3 b en z ev rec hp r(conj L H)eq_refl M Fr Low Gap Hp Hi Live E Flow))|].
exact(Yfeb b en z ev rec hp r(conj L H)eq_refl M Fr Low Gap Hp Hi Live E Flow).
*exact(YgB6 s t ev rec _ 3 Static Fetch M Fr Gap Live Run).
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
Import QbQl QbSZ Qmj QeD Qg6 QbSb QcM QZ QlQ Qfb QbZ Qet QaF Qcn FrameIterationWork Qa5 QbU Qam Qcs Qbr QaR QQ QaI QbF Qbd Qac QaA QJ Qab Qaj QFX QS3 QY QN QG Qap Qas.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAJ.
Lemma YgBE(op:word 8):YqV(w2n op)=false ->List.In(w2n op)YfSX.
Proof.
intros Bad;unfold YfSX;refine(YgAj N.of_nat(w2n op) (List.filter(fun i=>negb(YqV(N.of_nat i)))YAJ) (N.to_nat(w2n op)) (N2Nat.id _)_).
refine(YgAi(fun i=>negb(YqV(N.of_nat i))) (N.to_nat(w2n op))YAJ _ _);[exact(YgAg op)|].
now rewrite N2Nat.id,Bad.
Qed.
Definition YgBF {F}(s t:state 64 F)j:Prop:=YbE s t j \/exists pc(b:word 8)u,eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w b)) /\ evaluate(Yz,Ybg(YaX s)pc)=(None,u) /\ Yl t=Yl u/\List.In(w2n b)YfSX.
Theorem YgBG {F}(start s t:state 64 F)j base credit:mapped s ->YbX start s ->Y7 s ->YDr s base credit ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some j -> (YgBF s t j ->YCa t base) ->YCa t base.
Proof.
intros M(ev&rec&tail&root&stack&Live&Nest&_) (hp&fp&sp& (Hp&_) &_&Hi&_)Meter Run Work Rest.
destruct(YlL s t j(proj1 M)Run Work)as[Finish|(pc&u&b&cost&Pc&Fetch&Call&Grade&End&Cost)].
- exact(Rest(or_introl Finish)).
- destruct(YqV(w2n b))eqn:Check.
2:{ apply Rest;right;exists pc,b,u;exact(conj Pc(conj Fetch(conj Call(conj End(YgBE b Check))))). }
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Live)as Low.
set(en:=Ybg(YaX s)pc)in*.
destruct(Ye1V en u ev rec hp(w2n b)Check Fetch M Fr Low Gap Hp Hi Live Call)as(Next&Keep).
destruct(proj1(Yey u t ev rec(f_equal(@Yx _)End)Next))as(Et&Rt&_).
destruct(proj1 Live)as(E&R&_).
refine(YgB5 s t base credit ev rec Meter E R Gap _ Et Rt _).
+intros a W;rewrite(f_equal(@memory 64 F)End:memory t=memory u);exact(Keep a W).
+left;unfold Yj;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(YgBD en u ev rec hp(w2n b)Check Fetch M Fr Low Gap Hp Hi Live Call).
Qed.
Definition YgBH {F}(start head:state 64 F)cut:Prop:=forall x y,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut<clock y ->YbX start x ->Y7 x ->forall base credit,YDr x base credit ->credit<=30000002 -> (forall j,source_work YF YR(dec_clock x)=Some j ->YgBF(dec_clock x)y j ->YCa y base) /\YFK x y credit.
Theorem YgBI {F}(start head:state 64 F)cut:mapped start ->reached QG.entry_call start driver head ->YgBH start head cut ->YgAr start head cut.
Proof.
intros M Root Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap.
destruct(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap)as(Other&Gas).
split;[|exact Gas].
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root(Yck head x Prefix)))as Mx.
assert(Tick:YDr(dec_clock x)base credit).
{ destruct Meter as(G&ev&rec&E&C&Al&Ch&Kind).
split;[exact(YKV x(dec_clock x)credit eq_refl eq_refl G)|].
exists ev,rec;split;[exact E|split;[exact C|split;[exact Al|split;[|exact Kind]]]].
exact(YdGP x(dec_clock x)base rec ev Ch(fun _ _=>eq_refl)). }
destruct(YaD YF YR(dec_clock x))as(j&W).
exact(YgBG start(dec_clock x)y j base credit Mx(Yg4L start x Bank)Arena Tick Run W(Other j W)).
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
Import Qk8 QIV QbD6 QLQ Qkx QuZ Q2d Qmj QcM QOr QbEJ QTQ QAi QxG QlQ QyI Qer Qh7 Qcn FrameIterationWork Qa5 QbL QbU QbK QxS QxY QbEN QbEH QaR QQ QbF Qb8 Qbd QaA QJ Qg3 QbEM QbEI Q4Q QVO QN QG Qap Qa3 QbEG QUS Qas.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.
  Theorem YgBJ input ctxt s0 k s t e d n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YbX start s ->Y7 s ->reached QG.entry_call start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->YsQ(dec_clock s)t e ->YQt e ->YQH e=false ->YQl e=false ->YAa d s=Some n ->source_work YF YR(dec_clock s)=Some j -> ~YfSK(dec_clock s)t j ->exists depth,YcBu depth t n=true.
Proof.
intros D start Bank Arena At M On Tick Run Event Need Push Immediate Input Work Outside.
assert(NC:~YbE(dec_clock s)t j)by(intro C;apply Outside;now left).
destruct(YfDj _ _(Yfyi start s Bank))as(ev&rec&tail&origin&stack&Live&Nest&Spill&_).
pose proof Live as((Es&Rs&_) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Iter:reached QG.entry_call start YR(dec_clock s)).
{ destruct On as(w&Guard&Pos);exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard Pos Tick)). }
assert(Obs:YdL(dec_clock s)t ev rec).
{ destruct(classic(YfSJ(dec_clock s)))as[Fetch|Off].
{ destruct(YfSL input ctxt s0 k _ t ev rec j D Iter M Fr Gap Live Run Work Fetch)as[C|B];[contradiction|exact B]. }
assert(NoJumpRest:~YfJP(dec_clock s)t j)by(intro J;apply Outside;right;auto).
destruct(classic(YfDZ(dec_clock s)t j))as[U0|U0].
- destruct(YfJQ(dec_clock s)t ev rec j M Fr Gap Live Run Work U0);congruence.
- destruct(YfDa(dec_clock s)t ev rec j M Fr Gap Live Arena Run Work)as[Bad|Placed];[contradiction|exact Placed]. }
destruct Obs as(Next&Watch).
destruct Next as((Et&Rt&_) &_).
destruct(YC6(dec_clock s)t j Run Work)as[Finish|Ready];[contradiction|].
assert(Em:empty_word s)by exact(YeQ input ctxt s0 k _ _ s(strlit "evm_empty")D At ltac:(cbn;auto)).
assert(Pay:Y3h(dec_clock s)t ev rec e=true).
{ destruct e as[q|b q|b q h].
- exfalso;apply NC;exact(YCe(dec_clock s)t j q(proj1 M)Run Work Event).
- destruct(classic(In(w2n b)YfSI))as[Member|No].
{ unfold Y3h;apply orb_true_iff;left;apply N.ltb_lt;destruct Member as[Byte|[Byte|Member]].
- pose proof(YfS1 input ctxt s0 k b q _ t j ev rec D Iter Run Work NC(eq_sym Byte)Fr(proj1 Live)Event);lia.
- pose proof(YfKO input ctxt s0 k b q _ t j ev rec D Iter Run Work NC(eq_sym Byte)Fr(proj1 Live)Event);lia.
- pose proof(YfKK input ctxt s0 k b q _ t j ev rec D Iter Run Work NC Member Fr(proj1 Live)Event);lia. }
assert(NoJumpRest:~YfJP(dec_clock s)t j).
{ intro J;apply Outside;right;split;[exact J|];intros(p&byte&P0&B0&Yes);apply No.
destruct Event as(pc&z&rv&Pc&B&_);rewrite(YgI(dec_clock s)pc p b byte Pc P0 B B0);exact Yes. }
destruct(classic(YfDZ(dec_clock s)t j))as[Unplaced|H].
{ destruct(YfT1 _ _ _ _ _ Event Unplaced NoJumpRest)as[B|B];unfold Y3h;apply orb_true_iff;left;apply N.ltb_lt;first[pose proof(YfSv false(dec_clock s)t b q ev rec B M Fr(proj1 Live)Event)as PayJump;lia|pose proof(YfSv true(dec_clock s)t b q ev rec B M Fr(proj1 Live)Event)as PayJump;lia]. }
destruct(classic(144<=w2n b<=159))as[Range|OtherByte].
+pose proof(YfSW(dec_clock s)t b q ev Range M Fr Es(proj2(proj2(proj2(proj1 Live))))Event)as Debit.
unfold Y3h;apply orb_true_iff;left;apply N.ltb_lt;lia.
+pose proof(YfSc(dec_clock s)t b q j Event Need Push Immediate H)as Member.
pose proof(YfSe _ Member OtherByte)as Unpaid.
destruct(YfSf(w2n b))eqn:Test.
*assert(InList:In(w2n b)YfSg)by(apply filter_In;split;[exact Unpaid|exact Test]).
unfold Y3h;apply orb_true_iff;left;apply N.ltb_lt;exact(YfSp(dec_clock s)t b q ev rec InList M Fr(proj1 Live)Event).
*unfold YfSf in Test;rewrite n2w_w2n in Test;destruct(YfJc 2 b)as[fee|]eqn:Q;[|discriminate Test].
apply N.eqb_neq in Test;pose proof(YfJh 2 b q fee(dec_clock s)t ev rec Q M Fr(proj1 Live)Event)as Debit.
unfold Y3h;apply orb_true_iff;left;apply N.ltb_lt;lia.
- destruct(YfSR(dec_clock s)t(opcode_failed b q h)j ev rec M Em Fr Gap Et Rt Run Work Event NC)as[Keep|Burn].
+exfalso;destruct Event as(pc&z&ex&Pc&Fetch&_);destruct Keep as(p&u&P0&Raise).
rewrite Pc in P0;injection P0 as<-;pose proof(YfSU(Ybg(YaX(dec_clock s))pc)_ b(proj1 M)Raise)as Revert.
apply Outside;right;split.
*right;exists pc,b;split;[exact Pc|split;[exact Fetch|]];rewrite Revert;repeat split;discriminate||reflexivity.
*intros(p&byte&Pc0&B0&Yes);rewrite<-(YgI(dec_clock s)pc p b byte Pc Pc0 Fetch B0),Revert in Yes;cbn in Yes;intuition discriminate.
+unfold Y3h;apply orb_true_iff;right;apply andb_true_iff;split;[apply N.leb_le;rewrite Burn;lia|reflexivity]. }
pose proof(YfT0(dec_clock s)t ev rec e(Ready ev rec Es Rs)Rt Event Pay)as Drop.
exact(YfSy(dec_clock s)t ev rec tail origin stack d n Nest(conj Es(conj Rs Spill))Et Rt Watch Drop Input).
Qed.
Theorem YgBK input ctxt s0 k s t n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YbX start s ->Y7 s ->reached QG.entry_call start Yb7 s ->mapped s ->Yan Yaq s=true ->evaluate(YR,dec_clock s)=(None,t) ->YeY s n ->source_work YF YR(dec_clock s)=Some j -> ~YfSK(dec_clock s)t j ->YFK s t n.
Proof.
intros D start Bank Arena At M On Run Pot Work Outside e Event Need Push Imm.
destruct(Ye8 s On)as(w&G&Pos&Tick).
destruct(proj1(YZ9 _ _)Pot)as(d&Read).
destruct(YgBJ input ctxt s0 k s t e d n j D Bank Arena At M(ex_intro _ w(conj G Pos))Tick Run Event Need Push Imm Read Work Outside)as(depth&Check).
unfold YcBu in Check;destruct(YAa depth t)as[m|]eqn:R;[|discriminate].
exists m;split;[apply YZ9;exists depth;exact R|apply N.ltb_lt in Check;lia].
Qed.
End QbSd.
Module QbSe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk8 Qkx QuZ Q2d Qmj QcM QbQE QAi QlQ QbZ QyI QaF Qer Qcn FrameIterationWork Qa5 QbL Qao QbU Qam QbK QaR QQ QRn QGg QbF Qbd QaA QEr QE5 QJ Qg3 Q4Q QVO QN QG Qap Qa3 QfS QkT Qas.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.
Theorem YgBL input ctxt s0 k(byte:word 8) (ready:state 64 HostMemory.HostMemory->Prop)s t n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n byte<>253 -> (forall s,ready s ->exists pc,eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w byte))) -> (forall s t ev rec j,mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some j -> ~YbE s t j ->Y7 s ->ready s ->YdL s t ev rec) -> (forall s t(b:word 8)price ev rec,w2n b=w2n byte ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Y7 s ->ready s ->YsQ s t(opcode_returned b price) ->spendable t ev<spendable s ev) ->YbX start s ->Y7 s ->reached QG.entry_call start Yb7 s ->mapped s ->Yan Yaq s=true ->evaluate(YR,dec_clock s)=(None,t) ->YeY s n ->source_work YF YR(dec_clock s)=Some j -> ~YbE(dec_clock s)t j ->ready(dec_clock s) ->YFK s t n.
Proof.
intros D start NotRevert FetchHead Observe Charge Bank Arena At M On Run Pot Work NC Mem e Event Need Push Imm.
destruct(proj1(YZ9 _ _)Pot)as(d&Input).
destruct(YfDj _ _(Yfyi start s Bank))as(ev&rec&tail&origin&stack&Live&Nest&Spill&_).
pose proof Live as((Es&Rs&_) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Observe(dec_clock s)t ev rec j M Fr Gap Live Run Work NC Arena Mem)as(Next&Watch).
destruct Next as((Et&Rt&_) &_).
destruct(YC6(dec_clock s)t j Run Work)as[Finish|Ready];[contradiction|].
destruct(FetchHead _ Mem)as(addr&Pc0&B0).
assert(Em:empty_word s)by exact(YeQ input ctxt s0 k _ _ s(strlit "evm_empty")D At ltac:(cbn;auto)).
assert(Pay:Y3h(dec_clock s)t ev rec e=true).
{ destruct e as[q|b q|b q h].
- exfalso;apply NC;exact(YCe(dec_clock s)t j q(proj1 M)Run Work Event).
- pose proof Event as(pc&z&rv&Pc&Fetch&_).
assert(Byte:w2n b=w2n byte)by exact(YgI(dec_clock s)pc addr b byte Pc Pc0 Fetch B0).
pose proof(Charge(dec_clock s)t b q ev rec Byte M Fr Gap Live Arena Mem Event)as Debit.
unfold Y3h;apply orb_true_iff;left;apply N.ltb_lt;lia.
- destruct(YfSR(dec_clock s)t(opcode_failed b q h)j ev rec M Em Fr Gap Et Rt Run Work Event NC)as[Keep|Burn].
+exfalso;destruct Event as(pc&z&ex&Pc&Fetch&_);destruct Keep as(p&u&P0&Raise).
rewrite Pc in P0;injection P0 as<-;pose proof(YfSU(Ybg(YaX(dec_clock s))pc)_ b(proj1 M)Raise)as Revert.
pose proof(YgI(dec_clock s)pc addr b byte Pc Pc0 Fetch B0)as Byte;lia.
+unfold Y3h;apply orb_true_iff;right;apply andb_true_iff;split;[apply N.leb_le;rewrite Burn;lia|reflexivity]. }
pose proof(YfT0(dec_clock s)t ev rec e(Ready ev rec Es Rs)Rt Event Pay)as Drop.
destruct(YfSy(dec_clock s)t ev rec tail origin stack d n Nest(conj Es(conj Rs Spill))Et Rt Watch Drop Input)as(depth&Check).
unfold YcBu in Check;destruct(YAa depth t)as[m|]eqn:R;[|discriminate].
exists m;split;[apply YZ9;exists depth;exact R|apply N.ltb_lt in Check;lia].
Qed.
Lemma YgBM input ctxt s0 k s t n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YbX start s ->Y7 s ->reached QG.entry_call start Yb7 s ->mapped s ->Yan Yaq s=true ->evaluate(YR,dec_clock s)=(None,t) ->YeY s n ->source_work YF YR(dec_clock s)=Some j -> ~YbE(dec_clock s)t j ->YfSN(dec_clock s) ->YFK s t n.
Proof.
intros D start;apply(YgBL input ctxt s0 k(n2w 81)YfSN s t n j D ltac:(discriminate) (fun s Ready=>proj1 Ready) (@YfSO HostMemory.HostMemory)).
intros a z b price ev rec Byte M Fr Gap Live Arena Ready Event.
destruct Ready as(_&Buf);pose proof(YfKq a z b price ev rec Byte M Fr(proj1 Live)(Buf ev(proj1(proj1 Live)))Arena Event);lia.
Qed.
Lemma YgBN wide input ctxt s0 k s t n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YbX start s ->Y7 s ->reached QG.entry_call start Yb7 s ->mapped s ->Yan Yaq s=true ->evaluate(YR,dec_clock s)=(None,t) ->YeY s n ->source_work YF YR(dec_clock s)=Some j -> ~YbE(dec_clock s)t j ->YfT8 wide(dec_clock s) ->YFK s t n.
Proof.
intros D start;apply(YgBL input ctxt s0 k(n2w(Y7W wide)) (YfT8 wide)s t n j D ltac:(destruct wide;discriminate) (fun s Ready=>ltac:(destruct wide;exact(proj1 Ready))) (@YfTD HostMemory.HostMemory wide)).
intros a z b price ev rec Byte M Fr Gap Live Arena(_&Ready)Event.
destruct(Ready ev(proj1(proj1 Live)))as(Buf&Check).
destruct(Ye25 a ev rec Fr(proj1 Live)Buf Check)as(cur&gas&Len&Gas&Cap&Align&Roof).
assert(ByteEq:w2n b=Y7W wide)by(destruct wide;exact Byte).
pose proof(Yg20 wide a z b price ev rec cur gas ByteEq M Fr Gap(conj(conj Live(fun _ _=>eq_refl))(conj Buf Arena))Len Gas Cap Align Roof Event);lia.
Qed.
End QbSe.
Module QbSf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QLQ QbSc Qmj QbSd QbSe QeD QcM QaF Qcn FrameIterationWork Qa5 QbU QuE Qam QaG QbI Qcs Qbr QaR QQ QaI QGg Qbd Qac QaA QEr QJ QY QN QG Qap Qas.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAJ.
Import SourceSemantics.
Import ListNotations.
Definition YgBO:=List.filter(fun v=>negb((v=?82)||(v=?83)))Yg40.
Lemma YgBP:YgBO= [32;49;55;57;59;60;62;63;71;84;85;93;94;160;161;162;163;164;240;241;242;243;244;245;250;253;255].
Proof. unfold YgBO;rewrite funded_residual_bytes_checked;reflexivity. Qed.
Definition YgBQ {F}(s t:state 64 F)j:Prop:=YbE s t j \/exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w b)) /\ List.In(w2n b)YgBO.
Lemma YgBR input ctxt s0 k s t base n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YbX start s ->Y7 s ->reached QG.entry_call start Yb7 s ->mapped s ->Yan Yaq s=true ->evaluate(YR,dec_clock s)=(None,t) ->YDr s base n ->n<=30000002 ->source_work YF YR(dec_clock s)=Some j -> (YgBQ(dec_clock s)t j ->YFK s t n) ->YFK s t n.
Proof.
intros D start Bank Arena At M On Run Live Limit Work Rest.
destruct(classical_dec(YbE(dec_clock s)t j))as[Done|NC];[exact(Rest(or_introl Done))|].
destruct(classical_dec(YfSK(dec_clock s)t j))as[Other|Known].
2:{ exact(YgBK input ctxt s0 k s t n j D Bank Arena At M On Run(proj1 Live)Work Known). }
assert(Buf:forall ev,YE(dec_clock s)ev ->Yad(dec_clock s)ev).
{ intros ev E;destruct Bank as(e&rec&tail&root&stack& ((A&_) &_) &_&_&_&_&B&_).
change(YE s ev)in E;unfold YE in E,A;rewrite A in E;injection E as<-;exact B. }
destruct(classical_dec(YfSM(dec_clock s)))as[ReadyLoad|No].
{ exact(YgBM input ctxt s0 k s t n j D Bank Arena At M On Run(proj1 Live)Work NC(conj ReadyLoad Buf)). }
destruct(Yg43(dec_clock s)t j(conj Other(or_intror No)))as[Done|(pc&b&Pc&Fetch&Member)];[contradiction|].
assert(Store:forall wide,w2n b=Y7W wide ->YFK s t n).
{ intros wide Eq;refine(YgBN wide input ctxt s0 k s t n j D Bank Arena At M On Run(proj1 Live)Work NC _).
split;[exists pc;split;[exact Pc|rewrite<-Eq;exact Fetch]|].
intros ev E;split;[exact(Buf ev E)|].
exact(proj1(proj2(Yry s(dec_clock s) (ex_intro _ base(ex_intro _ n(conj Live Limit)))eq_refl))ev E). }
destruct(w2n b=?82)eqn:Wide;[apply N.eqb_eq in Wide;exact(Store true Wide)|].
destruct(w2n b=?83)eqn:Byte;[apply N.eqb_eq in Byte;exact(Store false Byte)|].
apply Rest;right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
apply List.filter_In;split;[exact Member|now rewrite Wide,Byte].
Qed.
Definition YgBS {F}(start head:state 64 F)cut:Prop:=forall x y,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut<clock y ->YbX start x ->Y7 x ->forall base credit,YDr x base credit ->credit<=30000002 -> (forall j,source_work YF YR(dec_clock x)=Some j ->YgBF(dec_clock x)y j ->YCa y base) /\ (forall j,source_work YF YR(dec_clock x)=Some j ->YgBQ(dec_clock x)y j ->YFK x y credit).
Theorem YgBT input ctxt s0 k head cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head ->YgBS start head cut ->YgAr start head cut.
Proof.
intros D start M Root Steps;apply(YgBI start head cut M Root).
intros x y Prefix On Run Next Time Bank Arena base credit Meter Cap.
destruct(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap)as(Al&Gas).
split;[exact Al|].
pose proof(reached_trans _ _ _ _ _ _ Root(Yck head x Prefix))as At.
destruct(YaD YF YR(dec_clock x))as(j&W).
exact(YgBR input ctxt s0 k x y base credit j D Bank Arena At(path_mapped _ _ _ _ M At)On Run Meter Cap W(Gas j W)).
Qed.
End QbSf.
Module QqK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ Qab Qaj QbSc Qmj QeD QcM QaF Qcn FrameIterationWork Qa5 QbU Qam Qcs Qbr QaR QQ QaI Qbd Qac QaA QJ QY QN QG Qap Qas.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAJ.
Import SourceSemantics.
Import ListNotations.
Import Qh0 QbSf QbRt QbZ Qlk QbU Qb8 QbSZ QbF QS3 Qad.
Definition YgBU:=List.filter(fun v=>negb(existsb(N.eqb v)YgAz))YfSX.
Lemma YgBV:YgBU= [32;49;55;57;59;60;62;63;71;81;82;83;84;85;93;94;160;161;162;163;164;240;241;242;243;244;245;250;253;255].
Proof. unfold YgBU;rewrite remaining_bank_bytes_checked;reflexivity. Qed.
Definition YgBW {F}(s t:state 64 F)j:Prop:=YbE s t j \/exists pc(b:word 8)u,eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w b)) /\ evaluate(Yz,Ybg(YaX s)pc)=(None,u) /\ Yl t=Yl u/\List.In(w2n b)YgBU.
Lemma YgBX {F}(s:state 64 F)bs tx msg fence first:Yg8Z s bs tx msg fence first ->YgB0 s.
Proof.
intros(P& (hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_) &_).
exists bs;split;[exact Bs|change(w2n Yy)with scratchStart in Hi;lia].
Qed.
Lemma YgBY input ctxt s0 k s t base n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YbX start s ->YgB0 s ->reached QG.entry_call start Yb7 s ->Yan Yaq s=true ->evaluate(YR,dec_clock s)=(None,t) ->YDr s base n ->source_work YF YR(dec_clock s)=Some j -> (YgBW(dec_clock s)t j ->YCa t base) ->YgBF(dec_clock s)t j ->YCa t base.
Proof.
intros D start M Bank Block At On Run Meter Work Rest Pending.
destruct(classical_dec(YbE(dec_clock s)t j))as[Done|NC];[exact(Rest(or_introl Done))|].
destruct Pending as[Done|(pc&b&u&Pc&Fetch&Call&End&Byte)];[contradiction|].
destruct(existsb(N.eqb(w2n b))YgAz)eqn:Test.
2:{ apply Rest;right;exists pc,b,u;split;[exact Pc|split;[exact Fetch|split;[exact Call|split;[exact End|]]]].
apply filter_In;split;[exact Byte|now rewrite Test]. }
apply existsb_exists in Test as(v&In&Eq);apply N.eqb_eq in Eq;subst v.
destruct(Ye8 s On)as(w&G&Pos&Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YR(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(Yka _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct Bank as(ev&rec&tail&root&stack&Live&Nest&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
set(en:=Ybg(YaX(dec_clock s))pc)in*.
destruct(YgB1 input ctxt s0 k en u ev rec(w2n b)D M Caller Fetch In Block Fr Gap Live Call)as((Next&Keep) &Len).
destruct(proj1(Yey u t ev rec(f_equal(@Yx _)End)Next))as(Et&Rt&_).
destruct(proj1 Live)as(E&R&_).
refine(YgB5 s t base n ev rec Meter E R Gap _ Et Rt _).
- intros a W;rewrite(f_equal(@memory 64 _)End:memory t=memory u);exact(Keep a W).
- left;unfold Yj;rewrite(f_equal(@memory 64 _)End:memory t=memory u);exact Len.
Qed.
Definition YgBZ {F}(start head:state 64 F)cut:Prop:=forall x y,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut<clock y ->YbX start x ->Y7 x ->forall base credit,YDr x base credit ->credit<=30000002 -> (forall j,source_work YF YR(dec_clock x)=Some j ->YgBW(dec_clock x)y j ->YCa y base) /\ (forall j,source_work YF YR(dec_clock x)=Some j ->YgBQ(dec_clock x)y j ->YFK x y credit).
Theorem YgBa input ctxt s0 k head cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->cut<clock x ->YgB0 x) ->YgBZ start head cut ->YgAr start head cut.
Proof.
intros D start M Root Block Steps;apply(YgBT input ctxt s0 k head cut D M Root).
intros x y Prefix On Run Next Time Bank Arena base credit Meter Cap.
destruct(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap)as(Al&Gas).
split;[|exact Gas].
pose proof(reached_trans _ _ _ _ _ _ Root(Yck head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
intros j W;exact(YgBY input ctxt s0 k x y base credit j D M Bank(Block x Prefix On ltac:(lia))At On Run Meter W(Al j W)).
Qed.
End QqK.
Module QbSg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qaj Qmj QeD QcM QaF FrameIterationWork Qa5 QbU QaG QbI Qcs Qbr QaR QQ QaI QGg Qbd Qac QaA QJ QY QN QG Qap Qas.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAJ.
Import SourceSemantics.
Import ListNotations.
Import Qh0 QbSf QbZ QbU QbSZ QbF QlQ QaG QqK Qy7 QWk QGg QkT Qet Qgi Qao.
Lemma YgBb v:List.In v YgBU ->v=81 \/v=82 \/v=83 \/List.In v YgBO.
Proof.
rewrite YgBV,YgBP.
intros I;repeat destruct I as[<-|I];try contradiction;cbn[List.In];repeat(first[left;reflexivity|right]).
Qed.
Lemma YgBc {F}(s t:state 64 F)ev rec b:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->Yad s ev ->Y7 s ->YL5(memory s)ev=true ->eval s Yar=Some(ValWord(n2w b)) ->(b=81 \/b=82 \/b=83) ->evaluate(Yz,s)=(None,t) ->YdL s t ev rec/\YdH t ev.
Proof.
intros M Fr Gap(Live&L)Buf Arena Check Fetch Byte Run.
destruct(Ye25 s ev rec Fr(proj1 Live)Buf Check)as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct Byte as[->|[->| ->]].
- split;[exact(YfLC s t ev rec Fetch M Fr Gap Live Buf Arena Run)|].
exact(proj2(Yfef s t ev rec Fetch M Fr Gap Buf Arena(conj Live L)Run)).
- split;[exact(proj1(YfMJ true s t ev rec cur gas Fetch M Fr Gap Live Buf Arena Len Gas Cap Align Roof Run))|].
exact(proj2(Yfej s t ev rec cur gas Fetch M Fr Gap Buf Arena Len Gas Cap Align Roof(conj Live L)Run)).
- split;[exact(proj1(YfMJ false s t ev rec cur gas Fetch M Fr Gap Live Buf Arena Len Gas Cap Align Roof Run))|].
exact(proj2(Yfeh s t ev rec cur gas Fetch M Fr Gap Buf Arena Len Gas Cap Align Roof(conj Live L)Run)).
Qed.
Local Opaque YgBO YgBU.
Lemma YgBd {F}(start s t:state 64 F)base credit j:mapped s ->YbX start s ->Y7 s ->YDr s base credit ->credit<=30000002 -> (YgBQ(dec_clock s)t j ->YCa t base) ->YgBW(dec_clock s)t j ->YCa t base.
Proof.
intros M(ev&rec&tail&root&stack&Live&Nest&_&_&_&Buf&_)Arena Meter Limit Rest[Done|(pc&b&u&Pc&Fetch&Call&End&Byte)];[exact(Rest(or_introl Done))|].
assert(Memory:w2n b=81 \/w2n b=82 \/w2n b=83 \/List.In(w2n b)YgBO)by exact(YgBb _ Byte).
destruct(classical_dec(List.In(w2n b)YgBO))as[In|Off].
{ apply Rest;right;exists pc,b;exact(conj Pc(conj Fetch In)). }
assert(Three:w2n b=81 \/w2n b=82 \/w2n b=83)by(destruct Memory as[A|[A|[A|A]]];[left;exact A|right;left;exact A|right;right;exact A|exfalso;exact(Off A)]).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:YdH s ev).
{ destruct Meter as(_&e&r&A&_&L&_);unfold YE in E,A;rewrite E in A;injection A as<-;exact L. }
pose proof(proj1(proj2(Yry s s(ex_intro _ base(ex_intro _ credit(conj Meter Limit)))eq_refl))ev E)as Check.
set(en:=Ybg(YaX(dec_clock s))pc)in*.
destruct(YgBc en u ev rec(w2n b)M Fr Gap(conj Live Aligned)Buf Arena Check Fetch Three Call)as((Next&Keep) &Len).
destruct(proj1(Yey u t ev rec(f_equal(@Yx _)End)Next))as(Et&Rt&_).
refine(YgB5 s t base credit ev rec Meter E R Gap _ Et Rt _).
- intros a W;rewrite(f_equal(@memory 64 _)End:memory t=memory u);exact(Keep a W).
- right;exact(YsB u t ev Len(f_equal(fun st:state 64 F=>memory st(ev+n2w 32)%w)End)).
Qed.
Definition YgBe {F}(start head:state 64 F)cut:Prop:=forall x y,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut<clock y ->YbX start x ->Y7 x ->forall base credit,YDr x base credit ->credit<=30000002 ->forall j,source_work YF YR(dec_clock x)=Some j ->YgBQ(dec_clock x)y j ->YCa y base/\YFK x y credit.
Theorem YgBf input ctxt s0 k head cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->cut<clock x ->YgB0 x) ->YgBe start head cut ->YgAr start head cut.
Proof.
intros D start M Root Block Steps;apply(YgBa input ctxt s0 k head cut D M Root Block).
intros x y Prefix On Run Next Time Bank Arena base credit Meter Cap.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap)as Both.
pose proof(reached_trans _ _ _ _ _ _ Root(Yck head x Prefix))as At.
split.
- intros j W;exact(YgBd start x y base credit j(path_mapped _ _ _ _ M At)Bank Arena Meter Cap(fun P=>proj1(Both j W P))).
- intros j W P;exact(proj2(Both j W P)).
Qed.
End QbSg.
