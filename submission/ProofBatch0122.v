From Candidate Require Import ProofBatch0097 ProofBatch0000 ProofBatch0121 ProofBatch0084 ProofBatch0096 ProofBatch0098 ProofBatch0086 ProofBatch0009 ProofBatch0005 ProofBatch0035 ProofBatch0016 ProofBatch0033 ProofBatch0089 ProofBatch0055 ProofBatch0042 ProofBatch0014 ProofBatch0036 ProofBatch0015 ProofBatch0037 ProofBatch0026 ProofBatch0018 ProofBatch0030 ProofBatch0023 ProofBatch0092 ProofBatch0022 ProofBatch0019 ProofBatch0007 ProofBatch0099 ProofBatch0075 ProofBatch0024 ProofBatch0083 ProofBatch0080 ProofBatch0073 ProofBatch0004 ProofBatch0054 ProofBatch0062 ProofBatch0063 ProofBatch0043 ProofBatch0028 ProofBatch0001 ProofBatch0047 ProofBatch0052 ProofBatch0076 ProofBatch0013 ProofBatch0058 ProofBatch0045 ProofBatch0057 ProofBatch0053 ProofBatch0091 ProofBatch0094 ProofBatch0011 ProofBatch0046 ProofBatch0056 ProofBatch0049 ProofBatch0120 ProofBatch0059 ProofBatch0051 ProofBatch0072 ProofBatch0074 ProofBatch0088 ProofBatch0027 ProofBatch0041 ProofBatch0066 ProofBatch0067 ProofBatch0077 ProofBatch0044 ProofBatch0082 ProofBatch0090 ProofBatch0008 ProofBatch0069 ProofBatch0065 ProofBatch0081 ProofBatch0116 ProofBatch0119 ProofBatch0117 ProofBatch0118 ProofBatch0003 ProofBatch0006 ProofBatch0101 ProofBatch0095 ProofBatch0079 ProofBatch0100 ProofBatch0107 ProofBatch0070 ProofBatch0110 ProofBatch0105 ProofBatch0085 ProofBatch0012 ProofBatch0038 ProofBatch0039 ProofBatch0034 ProofBatch0078 ProofBatch0061 ProofBatch0106 ProofBatch0108 ProofBatch0093 ProofBatch0102.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require Relations ZArith List Arith.Wf_nat.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module QbKK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QLy QT QaRj Qke Qb4y QU QhC Qaxv Qcwc QkW QakI QY Qac Qamg QbY4 QbTU Qbbd QaKl Qan QaK Qap QbY QUu QpV QQ Qa6 QXQ Qai QJ Qbv Qag Qaa QN QG Qv7.
Import Qa5R.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Yexg input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->w2n YF<=w2n bs ->Yah bs tx ->
YbY e Yc3 Yc2 YF ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
YdX(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\
forall en,reached(Ye1 d)e Yby en ->YdWi en /\
(Yj e ev 168=Yj e msg 152 ->Y3S en ev bs tx msg fence first) /\
YbAZ e en msg /\
exists ca,Ya en(strlit "contract_address")ca /\Yb4 en bs tx msg fence first ca.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
split.
- refine(YePM start e ev rec d C Root M Fr Gap Scratch _).
intros -> site args Here.
refine(Ya7U input ctxt s0 k lower a u e e ev rec YiY(Yh guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt At Enter.
destruct Seed as(I & (Idx & Target) & _).
exact(Yaje start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap I Idx Target At Here Enter).
- intros en At.
destruct(YVX d e en(proj1 M)At)as(pre & Run & Frame).
assert(Scan:forall early prior,evaluate(creation_cut early d,e)=(None,prior) ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder prior).
{ intros early prior RunCut.
refine(Ye6h e ev rec bs pl rows n bo arr tx log msg fence first builder start d early
C Root M Floor Fr Gap Scratch _ e None prior(reached_root _ _)Seed RunCut Logic.I).
intros -> site args Here.
exact(Yek6 input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder
site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here). }
pose proof(Scan false pre Run)as Post.
destruct Post as(I & Live & Slot & Msg & Links).
pose proof(rjbL_data e pre en ev rec(f_equal(@Yx HostMemory.HostMemory)Frame)I)as J.
destruct(proj1(proj1(proj1 J)))as(Ev & _ & Emp & _).
pose proof(Yc8T ev bs pl rows n bo arr tx log msg fence first builder pre en Frame Live)as Final.
split.
+ exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;exact(conj Fr(conj Ev(conj Emp Final))).
+ split.
2:{ split;[exact(fun H=>Y2w pre en msg Frame(Links H))|]. refine(Yeah e en d bs pl rows n bo arr tx log builder msg fence first M Scratch At Floor _).
intros early prior Exec;exact(proj1(proj1(proj1(proj2(Scan early prior Exec))))). }
intros Link.
destruct(YeK en ev rec(proj1(proj1 J)))as(sp & Sp & LoSp & Hi).
exists pl,rows,n,bo,arr,log,builder,sp.
refine(conj Fr(conj Ev(conj Emp(conj(proj1 Final)(conj(proj2 Final)(conj Floor(conj Order(conj Sp(conj LoSp(conj _ _))))))))));[lia|].
change(Yj(Yl en)ev 168=Yj(Yl en)msg 152);rewrite Frame.
exact(eq_trans Slot(eq_trans Link(eq_sym Msg))).
Qed.
End QbKK.

Module QbY5.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM Qbz QbB Qax QN QT Q0w Qbi.
Import words.
Import QaMl Qbu Qci Qact QbV Qaa Qa8 Qgx QkZ Qbp Qag.
Local Opaque evaluate Yi guestAst.
Import Qke.
Section Cut.
Variables(stop target:prog 64->bool) (allowed:funname->bool).
 
Fixpoint enclosing_cut(p:prog 64):option(prog 64):=
if stop p then Some p else if target p then None else
match p with
|Seq a b=>if excludes_site target allowed a then enclosing_cut b else None
|Dec _ _ _ b=>enclosing_cut b
|DecCall _ _ f _ b=>if allowed f then enclosing_cut b else None
|_=>None end.
Hypothesis closed:forallb(YaE target allowed)(functions guestAst)=true.
Lemma YeqB {F} p:forall cut,enclosing_cut p=Some cut ->forall(s t:state 64 F)goal,
code s=Yi ->reached p s goal t ->target goal=true ->
exists u,reached p s cut u /\reached cut u goal t.
Proof.
induction p;intros cut Q st last goal C Reach Mark;
cbn[enclosing_cut]in Q;destruct(stop _)eqn:Off in Q.
all: try solve[injection Q as <-;exists st;exact(conj(reached_root _ _)Reach)].
all: destruct(target _)eqn:No in Q;try discriminate Q.
all: destruct(Ya5 _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];[congruence|];
pose proof(Ye5 _ _ _ _ C Edge)as Cu.
- inversion Edge;subst.
destruct(IHp _ Q _ _ _ Cu Tail Mark)as(v & R & T).
exists v;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|exact T].
- destruct(excludes_site _ _ _)eqn:L in Q;[|discriminate Q].
inversion Edge;subst.
+ pose proof(YaT target allowed closed _ _ _ _ Cu L Tail);congruence.
+ destruct(IHp2 _ Q _ _ _ Cu Tail Mark)as(v & R & T).
exists v;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|exact T].
- destruct(allowed _)eqn:A in Q;[|discriminate Q].
inversion Edge;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh target allowed closed _ _ _ _ _ _ C E A)as Bad end.
pose proof(YaT target allowed closed _ _ _ _ Cu Bad Tail);congruence.
+ destruct(IHp _ Q _ _ _ Cu Tail Mark)as(v & R & T).
exists v;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|exact T].
Qed.
End Cut.

Import string.
Import ListNotations.
Definition YaIH(p:prog 64):bool:=
match p with
|Seq(panLang.Call _ f _)(Seq(panLang.Store _ _)_)=>bool_decide(f=strlit "increment_nonce")
|Dec k One _ _=>bool_decide(k=strlit "reservoir")
|_=>false end.
Definition YjNz:=Eval vm_compute in grow_bad YaIH[]20.
Definition Ya6D f:=negb(Ydv YjNz f).
Example nonce_safe_closed:forallb(YaE YaIH Ya6D)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example nonce_common_cut:enclosing_cut gc_m2 YaIH Ya6D Yby=Some gc_t2.
Proof. vm_compute;reflexivity. Qed.

Lemma YjNF {F}(en u:state 64 F)branch:
code en=Yi ->reached Yby en branch u ->
(branch=gc_col \/branch=YcN) ->
exists v,reached Yby en gc_t2 v /\reached gc_t2 v branch u.
Proof.
intros C At Arms.
refine(YeqB gc_m2 YaIH Ya6D nonce_safe_closed _ _ nonce_common_cut en u branch C At _).
destruct Arms as[->| ->];reflexivity.
Qed.

Import QFO QbG Qaf.
Local Definition YgrM(p:prog 64):=
match p with
|Seq a b=>excludes_site YaIH Ya6D a &&excludes_site YaIH Ya6D b
|Dec _ _ _ b=>excludes_site YaIH Ya6D b
|panLang.Skip=>true
|_=>false end.
Local Lemma YeLH {F}(s t:state 64 F)p q:
YgrM p=true ->code s=Yi ->reached p s q t ->YaIH q=true ->t=s.
Proof.
intros Check C At Mark.
destruct(Ya5 _ _ _ _ At)as[[_ E]|(a & u & Edge & Within)];[symmetry;exact E|].
pose proof(Ye5 _ _ _ _ C Edge)as Cu.
destruct p;try discriminate Check;cbn[YgrM]in Check;inversion Edge;subst;
try apply andb_true_iff in Check as[H1 H2];exfalso;
match goal with H:excludes_site _ _ ?p=true,R:reached ?p _ _ _ |- _ =>
pose proof(YaT YaIH Ya6D nonce_safe_closed _ _ _ _ Cu H R);congruence end.
Qed.

Local Lemma YjNJ {F} g a b(s y:state 64 F)p:
child_run(If g a b)s p y ->y=s /\(p=a \/p=b).
Proof.
intro Edge;inversion Edge;subst;split;[reflexivity|].
match goal with |- (if ?cond then _ else _)=_ \/_=>destruct cond;auto end.
Qed.
Lemma YjNB(en u:state 64 HostMemory.HostMemory)branch:
code en=Yi ->reached Yby en branch u ->
(branch=gc_col \/branch=YcN) ->reached Yby en gc_t2 u.
Proof.
intros C At Arms.
destruct(YjNF en u branch C At Arms)as(v & R & Tail).
assert(Mark:YaIH branch=true)by(destruct Arms as[->| ->];reflexivity).
pose proof(YN _ _ C _ _ R)as Cv.
enough(u=v)by(now subst u).
rewrite(proj2 gc_cut2)in Tail.
destruct(Ya5 _ _ _ _ Tail)as[[_ Eq]|(q & x & Edge & Within)];[symmetry;exact Eq|].
pose proof(Ye5 _ _ _ _ Cv Edge)as Cx.
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & Run)].
- destruct(Ya5 _ _ _ _ Within)as[[_ Eq]|(p & y & Choose & More)];[symmetry;exact Eq|].
destruct(YjNJ _ _ _ _ _ _ Choose)as(-> & [->| ->]).
+ exact(YeLH _ _ gc_col _ eq_refl Cv More Mark).
+ exact(YeLH _ _ panLang.Skip _ eq_refl Cv More Mark).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval v gc_c2)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run;[exact(False_rect _(YfFv v x Run))|].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-.
exact(YeLH _ _ YcN _ eq_refl Cv Within Mark).
Qed.

Import QbPy QbzG.
Definition Yh6c:=Eval vm_compute in grow_bad gc_m2[]20.
Definition YcLL f:=negb(Ydv Yh6c f).
Example collision_safe_closed:forallb(YaE gc_m2 YcLL)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example before_collision:enclosing_cut Yazk gc_m2 YcLL Yby=Some Ygs.
Proof. vm_compute;reflexivity. Qed.
Example collision_spine:checked_sequence_spine gc_m2 YcLL Ygs=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yb4o(en u:state 64 HostMemory.HostMemory)branch:
code en=Yi ->reached Yby en branch u ->
(branch=gc_col \/branch=YcN) ->
exists w,reached Yby en Ygs w /\caller_path gc_m2 gc_t2 u Ygs w.
Proof.
intros C At Arms.
pose proof(YjNB en u branch C At Arms)as Hit.
destruct(YeqB Yazk gc_m2 YcLL collision_safe_closed _ _ before_collision
en u gc_t2 C Hit eq_refl)as(w & Enter & Path).
exists w;exact(conj Enter(sequence_spine_path gc_m2 YcLL collision_safe_closed _ collision_spine
w u gc_t2(YN _ _ C _ _ Enter)Path eq_refl)).
Qed.
End QbY5.

Module Qbp0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLy QVK Qadi Qke Qax QbV Qbu Qch Qbp Qao QJ Qac QN Qv7 Qact.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.

Import Qamg QbY5 Q0F QCD QUu Qam Qaf Qaa Qbz Qbi.

Example handler_nonce_cut d:
enclosing_cut YaOd YaIH Ya6D(Ye1 d)=Some(YBE d).
Proof. destruct d;vm_compute;reflexivity. Qed.

Example after_start_clear:excludes_site YaIH Ya6D QCD.after_started=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YaVP d(e t:S):
code e=Yi ->reached(Ye1 d)e YcN t ->
exists en,reached(Ye1 d)e Yby en /\reached Yby en YcN t.
Proof.
intros C At.
destruct(YeqB YaOd YaIH Ya6D nonce_safe_closed _ _(handler_nonce_cut d)
e t YcN C At eq_refl)as(x & Enter & Path).
pose proof(YN _ _ C _ _ Enter)as Cx.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(b & y & Edge & Within)];[discriminate Bad|].
pose proof(Ye5 _ _ _ _ Cx Edge)as Cy.
pose proof(reached_child _ _ _ _ _ _ Enter Edge)as R.
unfold YBE in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _ =>
destruct H as(vs & _ & Lookup & _);
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx YbWT Lookup)as Body;subst b end.
eexists;exact(conj R Within).
- exfalso;pose proof(YaT YaIH Ya6D nonce_safe_closed _ _ _ _ Cy after_start_clear Within)as Bad.
discriminate Bad.
Qed.
End Qbp0.

Module QbKL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPl QeD Qb9 QY Qclc Qqa Qan QZ Qap QaE Qhk QaVX QvG Qnq QdL QFb Q8P Qac QN Qaq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Import Qbdu.
Lemma Yd5i(x z:S)bs pl rows n bo arr tx log builder msg fence first hp stop rec:
window_output x z hp stop bs rec ->
YdG x bs pl rows n bo arr tx log builder msg fence first ->
YdG z bs pl rows n bo arr tx log builder msg fence first /\
Yb1 x z bs tx msg fence first.
Proof.
intros Out(RM & Cache & Idx).
destruct RM as(h & old & fresh & warm & L).
pose proof(Yc7 x hp h(window_old _ _ _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(window_low _ _ _ _ _ _ Out a
(YHe x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)
(Ysq x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
destruct Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(unfold YcdO;cbn[List.map List.In];tauto))as BG.
pose proof(G(strlit "ts")ltac:(unfold YcdO;cbn[List.map List.In];tauto))as TG.
split.
- split.
+ exists stop,old,fresh,warm;exact(Yqk x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep).
+ exact(YdDc x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L H P(proj1 Span)Cache Idx D B Keep).
- pose proof(YXT x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep)as Pass.
exact Pass.
Qed.
End QbKL.

Module Qc6o.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import QbP Qcaw Qbdu QcA QT Qa2 Qau QTI Qan QdK Qaj Qdw QfE QQ Qcs Qab Qai QhJ Qaf Qao QJ Qcm QNg QN QG QakR Qad Qae.

Import QbjN QbuC Qbdv Qa07 Qaqv Qaia Ql2 QaG QaiY QFC Qsb Qj9 QkW Qaa Qac Qap QsK QU QbZ QfY Qbv QPq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).

Import QbKL Qhk QbwL QbjM Qb9 QeD QaR QaA QvG Qnu QaE Qkh QFb.

Import QavO Qbdu QY QZ Qaq.
Theorem Yh0L input ctxt s0 k(s t:S)ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deploy_checks s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YD s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YF<=w2n bs ->Ya s(strlit "addr")key ->YeR s bs 72 20 key ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
Yj t msg 32=Yj s msg 32 /\
YD t ev /\YdG t bs pl rows n bo arr tx log builder msg fence first /\
YeG s t bs tx msg fence first.
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YamE _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)
as[Eq|(x & y & a & b & r & q & Rx & Ex & Kx & Mark & Ra & Ea & Read & Et)].
{ split;[exact(f_equal(fun z=>Yj z msg 32)Eq)|].
split;[unfold YD;rewrite(f_equal globals Eq:globals t=globals s);exact Act|].
split;[exact(Yfh s t _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)|].
intros X R;exists X;exact(conj(Ya1 s t _ _ _ _ _ Eq X R)(fun _ _ H=>H)). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycd s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(YaiP x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G & hp & H & Fit).
pose proof(Ynf s x bs 72 20 key Ex Bk)as Bx.
pose proof(YbFw x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark
(Yfh s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(YbpR input ctxt s0 k a D Root)as(owner & nib & Bs & Nib & Nlo).
pose proof R as(h & old & fresh & warm & Ptr & Al & Lim & Room & Tx & Fm & Mf & End & BG & _).
assert(Ka:forall name,List.In name Ywm ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as <-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold Ywm;cbn[List.map List.In];tauto]. }
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya4 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2 & os & fs & ws & HH & Align & Hi & BT & TF & FM & MF & Fh & _).
unfold Yo in H,HH;rewrite H in HH;injection HH as <-.
destruct(Ya8T input ctxt s0 k a b lower bs hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)
Sponge Nib Nlo Read Floor(N.le_refl _)Spa)as(stop & Out).
destruct(Yd5i a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Out
(Yfh y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Iy))as(Ib & Pass).
split.
{ assert(E:Yj y msg 32=Yj x msg 32).
{ unfold Yj;refine(YdjT x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark
fence(w2n first-w2n fence)_(or_intror(conj eq_refl eq_refl))_).
unfold YA;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
unfold Yj in *;rewrite(f_equal memory Et:memory t=memory b),
(window_low _ _ _ _ _ _ Out(msg+n2w 32)%w),
(f_equal memory Ea:memory a=memory y),E,(f_equal memory Ex:memory x=memory s);[reflexivity| |];
rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split.
- unfold YD;rewrite(f_equal globals Et:globals t=globals b).
rewrite(window_globals _ _ _ _ _ _ Out _(or_introl eq_refl)),Ka by(unfold Ywm;cbn[List.map List.In];tauto).
rewrite(f_equal globals Ex:globals x=globals s);exact Act.
- split;[exact(Yfh b t _ _ _ _ _ _ _ _ _ _ _ _ Et Ib)|].
intros X Old.
set(O:=YR bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/X b len).
pose proof(YhY x bs tx msg fence first O X R
(Ya1 s x _ _ _ _ _ Ex X Old))as Joined.
assert(Y:YZ y bs tx msg fence first Both).
{ refine(proj1(Ya3I x y key r bs pl rows n bo arr tx log builder msg fence first
Mx R Bx Kx Mark Both Joined _ _ _)).
- left;left;left;left;split;reflexivity.
- left;left;right;split;reflexivity.
- left;right;split;reflexivity. }
exists Both;split;[|intros;now right].
exact(Ya1 b t _ _ _ _ _ Et Both
(Pass Both(Ya1 y a _ _ _ _ _ Ea Both Y))).
Qed.
End Qc6o.

Module Qbr5.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qi7 QdV QbL QaB QT QU Qm7 Qap QTN Qap0 QFC Qbu Qaj QaiY QZh Qsb QpV QQ QbZ Qbp Q8H QKg Qc2 Qab Qai Qaf Qao QL2 QJ QfY Qac Qbs Qgh Qnu Qaa QaG QN QkW QoD Ql2 QG QaO Qam QacX Qach.

Import QbuB QXQ QsK QaaD Qj9 QaK Qa3 Qis QaV Qbv.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QaQI Qcv8 Qcb5 Qa07 QeV Qe4 QbZ QfY Qaa Qnu Qan QaG QU Qsb.
Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.


Import Qc6o QaY6 Qhk QhC QeD QaV9 Qkh Qb9 QTN QaE QvG Qa6.

Import QY.
Theorem YfN4 input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_account_deployable)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YD en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YF<=w2n bs ->Yah bs tx ->Ya en(strlit "addr")target ->
Yb4 en bs tx msg fence first target ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
Yj z msg 32=Yj en msg 32 /\
YD z ev /\YdG z bs pl rows n bo arr tx log builder msg fence first /\
YeG en z bs tx msg fence first.
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.

pose proof(Ya4 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Yb2 en e bs tx msg fence first target
(Ya1 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(YafC input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P(Yfh en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass & Im & Cells & _).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(Yfh mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yb2 e mid bs tx msg fence first target Pass CeKey)as(Al & _ & Owned).
pose proof(proj2(YST mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
assert(Ax:YD x ev).
{ change(YD mid ev);unfold YD;rewrite(Ysn e mid _ Ce Get _(or_introl eq_refl));exact Act. }
pose proof(YJO e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya4 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
destruct(Yh0L input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Ax Sx Floor Sponge Key
(Ynf mid x _ _ _ _ eq_refl Bk)Ixx)as(MsgKeep & ActL & IL & Move).
split.
{ unfold Yj;rewrite(f_equal memory Frame:memory z=memory last).
exact(eq_trans MsgKeep(Cells 32 ltac:(lia))). }
split;[unfold YD;rewrite(f_equal globals Frame:globals z=globals last);exact ActL|].
split;[exact(Yfh last z _ _ _ _ _ _ _ _ _ _ _ _ Frame IL)|].
intros X R.
pose proof(Pass X(Ya1 en e _ _ _ _ _ eq_refl X R))as Rm.
destruct(Move X(Ya1 mid x _ _ _ _ _ eq_refl X Rm))as(Y & Ry & Keep).
exists Y;exact(conj(Ya1 last z _ _ _ _ _ Frame Y Ry)Keep).
Qed.

Theorem Yck1 input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_account_deployable)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YD en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YF<=w2n bs ->Yah bs tx ->Ya en(strlit "addr")target ->
Yb4 en bs tx msg fence first target ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
YD z ev /\YdG z bs pl rows n bo arr tx log builder msg fence first /\
YeG en z bs tx msg fence first.
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
exact(proj2(YfN4 input ctxt s0 k en z ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix)).
Qed.
End Qbr5.

Module Qas0.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QaKI QUL QT QcLd Qke QaRi QbeX QaQI Qbxo QajZ QacO QaK Qbu QQ QbZ Qab Qai QjK QJ Qi8 Qaa QN Qa3 QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Import QFO QZi QPY QRK QaE QAZ Qao Qd9 QU Qac.

Definition YaCC(hit:bool):=if hit then gc_col else before_mark YrQ YcN.

 
Lemma YaPG(s x:S)ev hit q args:
mapped s ->YD s ev ->
lreach(YaCC hit)s q x ->YJ q(strlit "increment_nonce")args ->
gas_step s x ev /\YXG s x /\args=sender_args.
Proof.
intros M A R Here.
assert(Head:forall tail u,lreach(Seq YX6 tail)u q x ->
hasc(strlit "increment_nonce")tail=false ->u=x /\args=sender_args).
{ intros tail u Path Clear.
destruct(Yew _ _ _ _ _ Path)as[[-> _]|[N|(z & _ & Z)]].
- contradiction.
- destruct(YGB _ _ _ _ _ _ N)as(-> & ->);exact(conj eq_refl(eq_sym(proj2 Here))).
- exfalso;exact(Yg5 _ _ _ _ _ _ Z Here Clear). }
destruct hit.
- change(lreach(Seq YX6(nonce_tail true))s q x)in R.
pose proof(Head _ _ R ltac:(vm_compute;reflexivity))as(-> & ->);repeat split;intros;reflexivity.
- set(slot:=match YcN with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match YcN with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
set(tail:=before_mark YrQ(nonce_tail false)).
change(lreach(Dec(strlit "reservoir")One slot(Seq store(Seq YX6 tail)))s q x)in R.
destruct(Yl1 _ _ _ _ _ _ _ R)as[[-> _]|(v & _ & _ & Path)];[contradiction|].
destruct(Yew _ _ _ _ _ Path)as[[-> _]|[N|(u & Write & Z)]].
+ contradiction.
+ exfalso;exact(Yg5 _ _ _ _ _ _ N Here ltac:(vm_compute;reflexivity)).
+ pose proof(Head _ _ Z ltac:(vm_compute;reflexivity))as(-> & ->).
assert(G:Yam3 ev store)by(apply Ybr5;vm_compute;reflexivity).
destruct(G(set_var(strlit "reservoir")v s)x None M A(or_introl eq_refl)Write)as(Step & Loc).
split;[exact Step|split;[|reflexivity]].
intros k I;rewrite(Loc eq_refl k I);unfold set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity.
Qed.
End Qas0.

Module QbDK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QbL QZi QaE6 QeD Qb9 Qkg QY QT Qke QaY6 Qbcr QbPy QacO Qan QaK QZ QbF Qap QaE Qhk QvG QQ QbZ Qa6 Qab QFb Q3P QXQ Q8P Qai QJ Qac Qaa QN QG Qa7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Import QU QTN Qiu QbzG Qa5R QhC QajZ QmD.
Import Qas0 Qa3 QsK QPY QRK Qa9V QaQI Qao Qis QaG QbXM QaD Qaz.

Definition Yb4r(s:S):=exists bs pl rows n bo arr tx log builder msg fence first addr ev,
YG ev /\YD s ev /\
YdG s bs pl rows n bo arr tx log builder msg fence first /\
Ya s(strlit "sender_address")addr /\Ycv bs tx msg fence first s addr.

Lemma nonce_read(s:S)hit:
mapped s ->Yb4r s ->
YRN(YaCC hit)s(strlit "increment_nonce")YdHP ->
YRN(YaCC hit)s(strlit "increment_nonce")YawY.
Proof.
intros M(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & addr & ev & Fr & Act & Ix & Sender & Key0)
Edits site args x p ls rt Here Route Enter.
destruct(YaPG s x ev hit site args M Act Route Here)as((G & D & B & W) & Names & ->).
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Edits site _ x p ls rt Here Route Enter)as Edit.
destruct Enter as(vs & Args & Lookup & _).
rewrite(proj1 Mx)in Lookup.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->).
assert(KeyAt:Ya x(strlit "sender_address")addr)by(unfold Ya;rewrite Names by(right;reflexivity);exact Sender).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
destruct Edit as[Edit|Indexed];[left|now right].
split;[|exact Edit].
assert(Outer:Y57 s x ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YAN s x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_ & Pass).
pose proof(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first s x
(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A))))as Read.
pose proof(Yk7 bs tx msg fence first s x addr Pass Key0)as Key.
assert(Phase:YFw true x tx addr).
{ destruct(YvE bs tx msg fence first x addr Key(proj2(proj2 Read)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfL x bs tx addr(proj2(proj2 Read))(YazL x bs pl rows n bo arr tx log builder msg fence first addr Read Low))).
- left;left;exact(conj(proj1(proj2(proj2 Read)))High).
- right;exact Res. }


set(c:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
exact(conj(proj1(Yfh x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Read))
(conj(readable_frame true x c tx addr eq_refl Phase)Addr)).
Qed.
End QbDK.

Module Qclg.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qa8H QbL QPY QUL QhC QRK Qb9 QT QU QbnS QajZ QZ QaE QvG QQ QFb Q8P Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Import Qbr5 QbDK QeD Qa6 Qan Qhk Qap.

Definition YbXE(s:S):=exists bs pl rows n bo arr tx log builder msg fence first ca sender ev sp,
w2n YF<=w2n bs /\YdG s bs pl rows n bo arr tx log builder msg fence first /\
Yb4 s bs tx msg fence first ca /\Ya s(strlit "contract_address")ca /\
Yah bs tx /\YG ev /\YD s ev /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\
Ya s(strlit "sender_address")sender /\Ycv bs tx msg fence first s sender.

Lemma Yiqv input ctxt s0 k lower(s z:S)b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->YbXE s ->
QJ.entry_call s(strlit "account_deployable")QUL.Ynr b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
Yb4r(set_var(strlit "deployable")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & ev & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key) (vs & Args & Look & _)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
pose proof(Ya1 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yck1 input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yb2 s en bs tx msg fence first ca Enter Created)
(Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az & Post & Move).
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ev.
refine(conj Fr(conj Az(conj(Yfh z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)(conj _ _)))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Yk7 bs tx msg fence first s q sender _ Key).
intros X R;destruct(Move X(Enter X R))as(Y & Ry & Keep).
exists Y;exact(conj(Ya1 z q _ _ _ _ _ eq_refl Y Ry)Keep).
Qed.

Lemma YiVd(s t:S)ev:
YbXE s ->YD s ev ->gas_step s t ev ->YXG s t ->YbXE t.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & child & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key)Act(G & D & B & W)Names.
unfold YD in Act,Ev;rewrite Act in Ev;injection Ev as <-.
assert(Outer:Y57 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YAN s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_ & Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj _(conj(YQl s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first s t
(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
- refine(conj Fr(conj _(conj _(conj Low(conj _ _))))).
+ unfold YD;rewrite G;exact Act.
+ rewrite G;exact Sp.
+ unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
+ exact(Yk7 bs tx msg fence first s t sender Pass Key).
Qed.
End Qclg.

Module Qc6p.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qa8H QbL QPY QUL QhC QRK Qb9 QT QU QbnS QajZ QZ QaE QvG QQ QFb Q8P Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Import Qclg QeD Qa6 Qan Qhk Qap.
Lemma YhAe input ctxt s0 k lower(s z:S)b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->YbXE s ->
QJ.entry_call s(strlit "is_account_alive")QUL.Ynr b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
YbXE(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & ev & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key) (vs & Args & Look & _)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
destruct(YbEK input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yb2 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created)Addr)
as(Post & Pass & Scratch).
pose proof(Yb2 en z bs tx msg fence first ca Pass
(Yb2 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj(Yfh z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)
(conj(Yb2 z q bs tx msg fence first ca(Ya1 z q _ _ _ _ _ eq_refl)Cz)
(conj _(conj Order(conj Fr(conj _(conj(Scratch sp Sp)(conj Low(conj _ _)))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- change(YD z ev);unfold YD.
rewrite(Y3F en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Yk7 bs tx msg fence first s q sender _ Key).
intros X R;exists X;split;[|auto].
exact(Ya1 z q _ _ _ _ _ eq_refl X(Pass X(Ya1 s en _ _ _ _ _ eq_refl X R))).
Qed.
End Qc6p.

Module QbAf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPY QUL QRK QajZ QaE QQ Qbp QjK Qao Qi8 QN Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import ListNotations.

Import QaKI QbY5 Qke QJ Qaa Qbu Q44 Qarq Qkg QaM.
Definition YcnS ev(p:prog 64):=forall(s u:S),
mapped s ->YD s ev ->caller_path gc_m2 gc_t2 u p s ->
exists x,reached p s YFg x /\gas_step s x ev /\YXG s x /\
caller_path gc_m2 gc_t2 u YFg x.

Lemma nonce_decl ev k sh e q:~Yam2 k ->YcnS ev q ->YcnS ev(Dec k sh e q).
Proof.
intros Ne Q s u M Act Route.
destruct(YaMJ _ _ _ _ _ _ _ _ Route eq_refl)as(v & E & Shape & Rest).
destruct(Q(set_var k v s)u M Act Rest)as(x & At & G & L & A).
exists x;split.
- eapply Yn;[eapply reached_child;[apply reached_root|apply dec_run;[exact E|exact Shape]]|exact At].
- split;[exact G|split;[|exact A]].
intros name I;rewrite L by exact I;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|reflexivity].
Qed.

Lemma Ygr5 ev p q:Yam3 ev p ->gc_m2(Seq p q)=false ->
YcnS ev q ->YcnS ev(Seq p q).
Proof.
intros Gas Off Q s u M Act Route.
destruct(Qarq.path_seq _ _ _ _ _ _ Route Off)as(z & Run & Rest).
destruct(Gas s z None M Act(or_introl eq_refl)Run)as(G & Loc).
assert(Az:YD z ev)by(unfold YD;rewrite(proj1 G);exact Act).
destruct(Q z u(YP _ _ _ _ Run M)Az Rest)as(x & At & H & L & A).
exists x;split.
- exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Run))At).
- exact(conj(YcnQ _ _ _ ev G H)(conj(fun k I=>eq_trans(L k I)(Loc eq_refl k I))A)).
Qed.

Theorem Yctm ev:YcnS ev YRv.
Proof.
apply nonce_decl;[unfold Yam2;intros[H|H];discriminate H|].
apply Ygr5.
- apply gas_if,Ydxn;[apply Ydxk;unfold Yam2;intros[H|H];discriminate H|apply Ydxl].
- reflexivity.
- apply nonce_decl;[unfold Yam2;intros[H|H];discriminate H|].
apply nonce_decl;[unfold Yam2;intros[H|H];discriminate H|].
apply Ygr5;[apply Ybr5;vm_compute;reflexivity|reflexivity|].
change(YcnS ev YFg).
intros s u M A R;exists s;split;[apply reached_root|split;[repeat split;intros;reflexivity|]].
split;[unfold YXG;intros;reflexivity|exact R].
Qed.

Import Qc6p QbDK Qclg QaK QG QbZ Qai Qab.
Lemma Yan5(s w:S)k sh f args b:
caller_path gc_m2 gc_t2 w(DecCall k sh f args b)s ->
exists pc ls rt v mid,QJ.entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
shape_of v=sh /\shape_of v=rt /\
caller_path gc_m2 gc_t2 w b(set_var k v(set_locals(locals s)mid)).
Proof.
intros Path;inversion Path;subst;do 5 eexists;repeat split;first[eassumption|reflexivity].
Qed.

Theorem YdHW input ctxt s0 k lower(a u en t:S)branch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped en ->reached Yby en branch t ->(branch=gc_col \/branch=YcN) ->
(forall w s,reached Yby en Ygs w ->evaluate(Ys4,w)=(None,s) ->YbXE s) ->
Yb4r t.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yb4o en t branch(proj1 M)At Arms)as(w & Enter & Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite Y9y,Yae2 in E,Path.
destruct(Qarq.path_seq _ _ _ _ _ _ Path eq_refl)as(s & Warm & Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YP _ _ _ _ Warm Mw)as Ms.
destruct(Yan5 _ _ _ _ _ _ _ Tail)as(b & ls & rt & v & z & Call & Body & Sh & Ty & Rest).
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(YhAe input ctxt s0 k lower s z b ls rt v D U P
(Yn _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in *.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YP _ _ _ _ Body Ms).
pose proof Post as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & ev & sp &
_ & _ & _ & _ & _ & _ & Active & _).
destruct(Yctm ev q t Mq Active Rest)as(x & Reach & Gas & Names & PathX).
pose proof(YiVd q x ev Post Active Gas Names)as X.
unfold YFg in PathX,Reach.
destruct(Yan5 _ _ _ _ _ _ _ PathX)as(p & l & ty & val & last & Inp & Check & _ & _ & End).
pose proof(Qarq.YTA _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
exact(Yiqv input ctxt s0 k lower x last p l ty val D U P
(Yn _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)).
Qed.
End QbAf.

Module QbTZ.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QbL QUL QhC Qb9 QY QT QU Qke QbeX QaQI QaiJ QacO QmD Qan QcK Qap Qbu QaE Qhk QvG QsK QQ Qab QXQ Qbq QjK QJ Qac QbA Qi8 QN Qa3 Qaz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Import Qa6 QeD.
Import QajZ Qclg QFC.
Lemma Yd4N(s t:S)ev:mapped s ->YaAw s ev ->
evaluate(Ys4,s)=(None,t) ->YbXE t.
Proof.
intros M(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca &
Fr & Ev & Link & Tr & K & Key & I & Floor & Order & sp & sender & Sp & Low & Name & Read)Run.
destruct(Y5h s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)
as(Names & KeyT & It & Move).
destruct(Y92 s t ev(Y8(memory s)ev 168)ca M K Ev
(conj(Yca s ev 168 M Fr ltac:(lia)eq_refl)(Ybo s ev 168))Run)
as(en & fin & rv & Entry & Exit & _ & _ & _ & _ & Call).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj It(conj KeyT(conj _(conj Order(conj Fr(conj _(conj _(conj Low(conj _
(Yk7 bs tx msg fence first s t sender Move Read))))))))))).
- unfold Ya;rewrite Names;exact K.
- unfold YD;rewrite(f_equal globals Exit:globals t=globals fin),
(YUD en fin _(proj1 Me)Call _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
- rewrite(f_equal globals Exit:globals t=globals fin),
(YUD en fin _(proj1 Me)Call(strlit "scratch_ptr")ltac:(unfold frame_keys;cbn[List.map List.In];tauto)),
(f_equal globals Entry:globals en=globals s);exact Sp.
- unfold Ya;rewrite Names;exact Name.
Qed.
End QbTZ.

Module Qc6q.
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
Import SourceSemantics.

Import Base.
Import SourceSemantics Parameters.
Import QLy Qci QoH QjN QT QU Q7p Qke QWA QAZ Qb8 Qap QbQ QCD QQu QUu Qj9 Qsb QpV QaM QQ Qbp Qab QJ Qbv Qac Qaa QN QG QRJ Qaw.
Import QaaD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Theorem YfIX {F}(start e t:state 64 F)ev rec ret:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
YdX(creation_prefix false)e(rjbL e ev rec)(creation_prefix false) ->
(forall en,reached(Yh guestFn_op_create)e Yby en ->YbFL e ev rec en) ->
Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(Yh guestFn_op_create,e)=(Some(panSem.Return ret),t) ->
qbb e ev rec t \/
(exists u2 last2,reached(Yh guestFn_op_create)e YcN u2 /\qbb e ev rec u2 /\
evaluate(YcN,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yl t=Yl last2).
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YgP _ _ _ _ Yau3 _ _ _ _ _(reached_root _ e)Run)as(u & last & Path & Site & _ & Bind).
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z0 & v & w' & En & Body & Sh1 & Sh2 & TailRun & SFw).
pose proof(Ydo8 u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(YoF e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(Ydsb en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2 & last2 & At2 & Iu2 & Rest & SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in *.
assert(Ip:qbb e ev rec post)by exact(YgC e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp & Pp).
pose proof(YLp post w' e ev rec QCD.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(Yr8 QCD.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(YgC e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(YbHq u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))
by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(QCD.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(Yn _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.

Theorem YfI0 {F}(start e t:state 64 F)ev rec ex:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
YdX(creation_prefix false)e(rjbL e ev rec)(creation_prefix false) ->
(forall en,reached(Yh guestFn_op_create)e Yby en ->YbFL e ev rec en) ->
Yaw e ev rec ->Yab e ev ->Y7 e ->
(forall u2 last2 exn,reached(Yh guestFn_op_create)e YcN u2 ->qbb e ev rec u2 ->
evaluate(YcN,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->
evaluate(Yh guestFn_op_create,e)=(Some(Exception(strlit "EvmErr")ex),t) ->
qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YCt _ _ _ Yau3 _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u & last & Path & Site & Bind)].
{ destruct(Prefix e _ t(reached_root _ _)Ie Early eq_refl)as(Bt & Pt & _);exact(conj Bt Pt). }
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(Ya3w _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z0 & En & Cases).
pose proof(Ydo8 u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(YoF e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body & SFw)|(v & w' & Body & Sh1 & Sh2 & TailRun & SFw)].
- assert(SFt:Yl t=Yl z0)by(rewrite Exit;exact SFw).
destruct(YfP6 en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2 & last2 & At2 & Iu2 & Rest & SF2)].
+ exact(YgC e z0 t ev rec SFt Iz).
+ assert(SF3:Yl t=Yl last2)by(rewrite SFt;exact SF2).
exact(YgC e last2 t ev rec SF3(CX u2 last2 ex(Yn _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(Ydsb en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2 & last2 & At2 & Iu2 & Rest & SF2)].
+ set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in *.
assert(Ip:qbb e ev rec post)by exact(YgC e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp & Pp).
pose proof(YLp post w' e ev rec QCD.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(Yr8 QCD.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(YgC e w' t ev rec SFt(conj Bw(proj2 Pw))).
+ pose proof(YbHq u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))
by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y0r _ _ _ Hs TailRun)as(v' & Bad);discriminate Bad.
Qed.

Theorem YfIQ {F}(start e t:state 64 F)ev rec ret:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create2)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
YdX(creation_prefix true)e(rjbL e ev rec)(creation_prefix true) ->
(forall en,reached(Yh guestFn_op_create2)e Yby en ->YbFL e ev rec en) ->
Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(Yh guestFn_op_create2,e)=(Some(panSem.Return ret),t) ->
qbb e ev rec t \/
(exists u2 last2,reached(Yh guestFn_op_create2)e YcN u2 /\qbb e ev rec u2 /\
evaluate(YcN,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yl t=Yl last2).
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YgP _ _ _ _ create2_cut _ _ _ _ _(reached_root _ e)Run)as(u & last & Path & Site & _ & Bind).
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z0 & v & w' & En & Body & Sh1 & Sh2 & TailRun & SFw).
pose proof(Ydo5 u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(YoF e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(Ydsb en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2 & last2 & At2 & Iu2 & Rest & SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in *.
assert(Ip:qbb e ev rec post)by exact(YgC e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp & Pp).
pose proof(YLp post w' e ev rec QCD.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(Yr8 QCD.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(YgC e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(YbHq u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))
by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(QCD.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(Yn _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.

Theorem YfIS {F}(start e t:state 64 F)ev rec ex:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create2)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
YdX(creation_prefix true)e(rjbL e ev rec)(creation_prefix true) ->
(forall en,reached(Yh guestFn_op_create2)e Yby en ->YbFL e ev rec en) ->
Yaw e ev rec ->Yab e ev ->Y7 e ->
(forall u2 last2 exn,reached(Yh guestFn_op_create2)e YcN u2 ->qbb e ev rec u2 ->
evaluate(YcN,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->
evaluate(Yh guestFn_op_create2,e)=(Some(Exception(strlit "EvmErr")ex),t) ->
qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YCt _ _ _ create2_cut _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u & last & Path & Site & Bind)].
{ destruct(Prefix e _ t(reached_root _ _)Ie Early eq_refl)as(Bt & Pt & _);exact(conj Bt Pt). }
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(Ya3w _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z0 & En & Cases).
pose proof(Ydo5 u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(YoF e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body & SFw)|(v & w' & Body & Sh1 & Sh2 & TailRun & SFw)].
- assert(SFt:Yl t=Yl z0)by(rewrite Exit;exact SFw).
destruct(YfP6 en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2 & last2 & At2 & Iu2 & Rest & SF2)].
+ exact(YgC e z0 t ev rec SFt Iz).
+ assert(SF3:Yl t=Yl last2)by(rewrite SFt;exact SF2).
exact(YgC e last2 t ev rec SF3(CX u2 last2 ex(Yn _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(Ydsb en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2 & last2 & At2 & Iu2 & Rest & SF2)].
+ set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in *.
assert(Ip:qbb e ev rec post)by exact(YgC e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp & Pp).
pose proof(YLp post w' e ev rec QCD.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(Yr8 QCD.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(YgC e w' t ev rec SFt(conj Bw(proj2 Pw))).
+ pose proof(YbHq u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))
by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y0r _ _ _ Hs TailRun)as(v' & Bad);discriminate Bad.
Qed.
End Qc6q.

Module QbuF.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.



Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.

Import SourceAllocation.

Import BBCall QvT QsN QLy QoH QT QU Qke QabB Qc6q QaTM Qjf Qb8 QaK Qap Qgx QbQ Qaj Qj9 Qsb QpV QQ Qbp Qab QJ Qbv Qac Qag QiU Qaa QN QG Qet Qv7 Qaw.
Import QaaD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Definition pair_ready(d:bool) {F}(e:state 64 F)ev rec:=
YdX(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\
(forall en,reached(Ye1 d)e Yby en ->YbFL e ev rec en) /\
(forall u2 last2 exn,reached(Ye1 d)e YcN u2 ->qbb e ev rec u2 ->
evaluate(YcN,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).

Theorem Yj43 {F}(start s t:state 64 F)ev rec:
panSem.code start=Yi ->reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 240)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yab s ev ->Y7 s ->
(forall e,reached Yz s(Yh guestFn_op_create)e ->reached QG.entry_call start(Yh guestFn_op_create)e ->Yl e=Yl(YaY s(n2w 240)) ->
pair_ready false e ev rec) ->
evaluate(Yz,s)=(None,t) ->
(Ydo s t ev rec /\Yab t ev) \/(exists z,Y3J s z 240 /\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yis Yz s s t(n2w 240)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 240))(strlit "op")(n2w 240)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 240))=Yi)by exact(proj1 M).
assert(Op:240=240 \/240=245)by(left;reflexivity).
apply(YavM s t ev rec(n2w 240)(fun z=>Y3J s z 240)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaY s(n2w 240)) ->
Yx h=Yx s /\mapped h /\Yaw h ev rec /\Yab h ev /\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yei s h ev rec MGh Sx)|split;[exact(Yej s h ev MGh Bf)|]]]].
unfold Y7,YaL in *;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yl z=Yl t' ->qbb h ev rec t' ->
Ydo s z ev rec /\Yik z ev rec).
{ intros h t' MGh HEnd(Bw & Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(Yei t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yej t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(Yajb _ s _ z 240 rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
change(Yaz 240)with guestFn_op_create in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(WW h AtH AtG En)as(Prefix & WG & CX).
destruct(YfIX start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2 & last2 & At2 & _ & Rest & SF2)].
+ left;exact(Done h t' MGh HEnd Q).
+ right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[exact Rest|exact SF2]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(Yaja _ s _ z 240 exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
change(Yaz 240)with guestFn_op_create in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(WW h AtH AtG En)as(Prefix & WG & CX).
left;exact(Done h t' MGh HEnd(YfI0 start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.

Theorem Yj44 {F}(start s t:state 64 F)ev rec:
panSem.code start=Yi ->reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 245)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yab s ev ->Y7 s ->
(forall e,reached Yz s(Yh guestFn_op_create2)e ->reached QG.entry_call start(Yh guestFn_op_create2)e ->Yl e=Yl(YaY s(n2w 245)) ->
pair_ready true e ev rec) ->
evaluate(Yz,s)=(None,t) ->
(Ydo s t ev rec /\Yab t ev) \/(exists z,Y3J s z 245 /\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yis Yz s s t(n2w 245)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 245))(strlit "op")(n2w 245)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 245))=Yi)by exact(proj1 M).
assert(Op:245=240 \/245=245)by(right;reflexivity).
apply(YavM s t ev rec(n2w 245)(fun z=>Y3J s z 245)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaY s(n2w 245)) ->
Yx h=Yx s /\mapped h /\Yaw h ev rec /\Yab h ev /\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yei s h ev rec MGh Sx)|split;[exact(Yej s h ev MGh Bf)|]]]].
unfold Y7,YaL in *;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yl z=Yl t' ->qbb h ev rec t' ->
Ydo s z ev rec /\Yik z ev rec).
{ intros h t' MGh HEnd(Bw & Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(Yei t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yej t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(Yajb _ s _ z 245 rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
change(Yaz 245)with guestFn_op_create2 in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(WW h AtH AtG En)as(Prefix & WG & CX).
destruct(YfIQ start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2 & last2 & At2 & _ & Rest & SF2)].
+ left;exact(Done h t' MGh HEnd Q).
+ right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[exact Rest|exact SF2]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(Yaja _ s _ z 245 exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
change(Yaz 245)with guestFn_op_create2 in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(WW h AtH AtG En)as(Prefix & WG & CX).
left;exact(Done h t' MGh HEnd(YfIS start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.

 






 
End QbuF.

Module QdFE.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdV QaA QaB QY QT QU QaI QQ Qat Qa9 Qac Qag QJ Qk2 Qmy Qcv QaG Qaq Qar QaO Qad Qbm QaT.

Import QN.

Import QxQ QFC QhJ QdK Qa2 QeV QbXM QaaD Qks.
Import Parameters.
Open Scope N_scope.

Local Abbreviation mark_created:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=YdR 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).

Local Example created_mark_shape:mark_created=Seq created_mark marked_return.
Proof. reflexivity. Qed.
End QdFE.

Module Qbxq.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QdY Qci QjN QT Qke QaaD QaQI QbHo QKT Qa9V QAZ QaK Qap Qbu Qaj QBF Qj9 Qsb QsK QQ QeV Qab Qai Qao QJ Qis Qaa QN Qa3 QG QRJ Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QU QdFE Qcb4 Qks QbXM QaG Qaz QaD QbL QaiY QkW QFC QhJ Qa2.
End Qbxq.

Module QcLi.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qfm QaRa Qkm Qhq QvT QaRT Qku Qa5Q Qb2 QwD QU Qkq Qb7 Qdh QaN Qej QeP QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qx5 QG QwP QnM Qms Qam Qbnl.
Import QFJ Qbxp QbV Qao QT Qac QtF QaV7 QsN QZh QpV Qbv QaK QKi QaHw Qaj QjR QkZ QQ Qab QvZ Qayz QaB0 QaCP QZr QYT.
Import QaaD.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QuH Qaup QNK Qgf QiD Qte QaG Qcj Qjh QaQ QbE Qa5 Qbj Qa1 QdA QaH Qay Qca Qy9 Qdi BBCopy Qak QiT Qb8 Qap.
Import ListNotations.


Import QpW Qadb QSQ QapH Qc6 Qpd.

Import Qask.

Import QaLk BBCall Qbu Qxq QxO Q5G Q2s.
Import QxA QaB4.
Import QsK Qbr4 QR9.
Import QbTW QbAe.
Import QbTY Qadc QyJ Qgx QaE Qhk.
Import QXQ Q3P Qaf6 QeD QY QfY.
Import QaeA QblV Qkh.

Import QlB.
 

Import Qv4 QbnU Qke QahJ Q7p QUu Qb8 Qj9 Qsb QQ.

Import Qv7 QLy QbY4 QbuF QawO Qjr Qah Qau QbY Qan.
End QcLi.

Module Qcb7.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qfm QaRa Qkm Qhq QvT QaRT Qku Qa5Q Qb2 QwD QU Qkq Qb7 Qdh QaN Qej QeP QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qx5 QG QwP QnM Qms Qam Qbnl.
Import QFJ Qbxp QbV Qao QT Qac QtF QaV7 QsN QZh QpV Qbv QaK QKi QaHw Qaj QjR QkZ QQ Qab QvZ Qayz QaB0 QaCP QZr QYT.
Import QaaD.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QuH Qaup QNK Qgf QiD Qte QaG Qcj Qjh QaQ QbE Qa5 Qbj Qa1 QdA QaH Qay Qca Qy9 Qdi BBCopy Qak QiT Qb8 Qap.
Import ListNotations.


Import QpW Qadb QSQ QapH Qc6 Qpd.

Import Qask.

Import QaLk BBCall Qbu Qxq QxO Q5G Q2s.
Import QxA QaB4.
Import QsK Qbr4 QR9.
Import QbTW QbAe.
Import QbTY Qadc QyJ Qgx QaE Qhk.
Import QXQ Q3P Qaf6 QY QfY.
Import QaeA QblV Qkh.

Import QlB.
 

Import Qv4 QbnU Qke QahJ Q7p QUu Qb8 Qj9 Qsb QQ.

Import Qv7 QLy QbY4 QbuF QawO Qjr Qah Qau QbY Qan.

Import QcLi Qag QaRj Qet QvG Qaw QbQ Qdi QsN QeD.



Definition YiVx(d:bool) {F}(e:state 64 F)ev rec:=
(forall en,reached(Ye1 d)e Yby en ->YbFL e ev rec en) /\
(forall u2 last2 exn,reached(Ye1 d)e YcN u2 ->qbb e ev rec u2 ->
evaluate(YcN,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
End Qcb7.

Module QdFF.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qfm QaRa Qkm Qhq QvT QaRT Qku Qa5Q Qb2 QwD QU Qkq Qb7 Qdh QaN Qej QeP QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qx5 QG QwP QnM Qms Qam Qbnl.
Import QFJ Qbxp QbV Qao QT Qac QtF QaV7 QsN QZh QpV Qbv QaK QKi QaHw Qaj QjR QkZ QQ Qab QvZ Qayz QaB0 QaCP QZr QYT.
Import QaaD.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QuH Qaup QNK Qgf QiD Qte QaG Qcj Qjh QaQ QbE Qa5 Qbj Qa1 QdA QaH Qay Qca Qy9 Qdi BBCopy Qak QiT Qb8 Qap.
Import ListNotations.


Import QpW Qadb QSQ QapH Qc6 Qpd.

Import Qask.

Import QaLk BBCall Qbu Qxq QxO Q5G Q2s.
Import QxA QaB4.
Import QsK Qbr4 QR9.
Import QbTW QbAe.
Import QbTY Qadc QyJ Qgx QaE Qhk.
Import QXQ Q3P Qaf6 QY QfY.
Import QaeA QblV Qkh.

Import QlB.
 

Import Qv4 QbnU Qke QahJ Q7p QUu Qb8 Qj9 Qsb QQ.

Import Qv7 QLy QbY4 QbuF QawO Qjr Qah Qau QbY Qan.

Import QcLi Qag QaRj Qet QvG Qaw QbQ Qdi QsN QeD.

Import Qcb7 Qaa QaQI Qis QbuB.
Import QaRi QbeX Qa9V Qamf.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QdFF.

Module Qcwd.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QaL0 Qamf.
Import Qfm QaRa Qkm Qhq QvT QaRT Qku Qa5Q Qb2 QwD QU Qkq Qb7 Qdh QaN Qej QeP QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qx5 QG QwP QnM Qms Qam Qbnl.
Import QFJ Qbxp QbV Qao QT Qac QtF QaV7 QsN QZh QpV Qbv QaK QKi QaHw Qaj QjR QkZ QQ Qab QvZ Qayz QaB0 QaCP QZr QYT.
Import QaaD.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QuH Qaup QNK Qgf QiD Qte QaG Qcj Qjh QaQ QbE Qa5 Qbj Qa1 QdA QaH Qay Qca Qy9 Qdi BBCopy Qak QiT Qb8 Qap.
Import ListNotations.


Import QpW Qadb QSQ QapH Qc6 Qpd.

Import Qask.

Import QaLk BBCall Qbu Qxq QxO Q5G Q2s.
Import QxA QaB4.
Import QsK Qbr4 QR9.
Import QbTW QbAe.
Import QbTY Qadc QyJ Qgx QaE Qhk.
Import QXQ Q3P Qaf6 QY QfY.
Import QaeA QblV Qkh.

Import QlB.
 

Import Qv4 QbnU Qke QahJ Q7p QUu Qb8 Qj9 Qsb QQ.

Import Qv7 QLy QbY4 QbuF QawO Qjr Qah Qau QbY Qan.

Import QcLi Qag QaRj Qet QvG Qaw QbQ Qdi QsN QeD.

Import Qcb7 Qaa QaQI Qis QbuB.
Import QaRi QbeX Qa9V Qamf.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QdFF Qbxq QAZ Qks.
End Qcwd.

Module Qbp1.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QaL0.
Import Qfm BBCall Qhq BBCopy QvT QsN Qku QeD Qa5Q Qb2 QdA QwD Qke QaRi QaaD QbeX QaQI QbKK Qa9V QbuF Qbxq Qbbd Qamf QacO Qkq Qau Qb8 Qan QaK Qdi Qa1 Qbj Qap Qca Qak Qbu Qaj QaN Qhk QaB0 QZr QawO QbY QeP QvG QpV QbE QcB Qa5 QQ QaQ Qa6 QiT QkF Qab QXQ Qai QaH Qkx Qe6 Qfg Qeo QJ Qac Qag Qxd Qi1 QcY Qaa QN QYT Qxj QaCP Qx5 Qy9 QG Qay QwP QnM Qms QFJ QxO QxA Qv4 Qv7 Qcb7 Qcwd Qayz.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Definition YelO ev(en:RunState):=
YRN(before_mark gc_m1 Yby)en(strlit "get_account")Y4d /\
(forall s,reached Yby en gc_col s ->YRN gc_col s(strlit "increment_nonce")YawY) /\
(forall s,reached Yby en Ygs s ->let root:=before_mark gc_m2 Ygs in
YamA s ev /\
YRN root s(strlit "is_account_alive")Y4d /\
YRN root s(strlit "account_deployable")deploy_seed).

Definition inputs92(d:bool) (e:RunState)ev rec:=
(forall en,reached(Ye1 d)e Yby en ->YelO ev en) /\
(forall u2,reached(Ye1 d)e YcN u2 ->tail_sites e ev rec u2).

Lemma Yewa input ctxt s0 k lower(a u e:RunState)ev rec d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->reached Yz a(Ye1 d)e ->
inputs92 d e ev rec ->YiVx d e ev rec.
Proof.
intros D start U P Site Body Low Fr Gap Rd(G & T).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
split.
2:{ intros u2 last2 exn At I Run.
exact(Ylwo input ctxt s0 k lower a u u2 last2 e ev rec exn
D U P Site(Yn _ _ _ _ _ _ Rd At)Body Low Fr Gap(T u2 At)I Run). }
intros en At.
destruct(G en At)as(Get & Inc & Others).
pose proof(Yn _ _ _ _ _ _ Rd At)as R.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site R))as Me.
split;[|split].
- intros site f args Name Here;unfold YXj in Name;apply bool_decide_spec in Name;subst f.
exact(Ydr8 input ctxt s0 k lower a u en e ev rec gc_m1 Yby site args
D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here;unfold YNR in Name;apply bool_decide_spec in Name;subst f.
exact(YfP0 input ctxt s0 k lower a u s e ev rec gc_col site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low(path_mapped _ _ _ _ Me Rs)Fr Gap Here(Inc s Rs)).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm & Alive & Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold YL5 in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+ apply bool_decide_spec in W;subst f.
exact(YdpZ s e ev rec site args Ms Fr Gap Warm Here).
+ apply bool_decide_spec in A;subst f.
exact(YeoE input ctxt s0 k lower a u s e ev rec gc_m2 Ygs site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Alive).
+ apply bool_decide_spec in B;subst f.
exact(YeoD input ctxt s0 k lower a u s e ev rec gc_m2 Ygs site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Deploy).
Qed.
End Qbp1.

Module Qc6r.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QaL0.
Import Qfm BBCall Qhq BBCopy QvT QsN Qku QeD Qa5Q Qb2 QdA QwD Qke QaRi QaaD QbeX QaQI QbKK Qa9V QbuF Qbxq Qbbd Qamf QacO Qkq Qau Qb8 Qan QaK Qdi Qa1 Qbj Qap Qca Qak Qbu Qaj QaN Qhk QaB0 QZr QawO QbY QeP QvG QpV QbE QcB Qa5 QQ QaQ Qa6 QiT QkF Qab QXQ Qai QaH Qkx Qe6 Qfg Qeo QJ Qac Qag Qxd Qi1 QcY Qaa QN QYT Qxj QaCP Qx5 Qy9 QG Qay QwP QnM Qms QFJ QxO QxA Qv4 Qv7 Qcb7 Qcwd Qayz.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import Qbp1 QakI QY.
Import Qa5R QajZ QbnT QmD QhC QU.
End Qc6r.

Module Qa15.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QaL0.
Import Qfm BBCall Qhq BBCopy QvT QsN Qku QeD Qa5Q Qb2 QdA QwD Qke QaRi QaaD QbeX QaQI QbKK Qa9V QbuF Qbxq Qbbd Qamf QacO Qkq Qau Qb8 Qan QaK Qdi Qa1 Qbj Qap Qca Qak Qbu Qaj QaN Qhk QaB0 QZr QawO QbY QeP QvG QpV QbE QcB Qa5 QQ QaQ Qa6 QiT QkF Qab QXQ Qai QaH Qkx Qe6 Qfg Qeo QJ Qac Qag Qxd Qi1 QcY Qaa QN QYT Qxj QaCP Qx5 Qy9 QG Qay QwP QnM Qms QFJ QxO QxA Qv4 Qv7 Qcb7 Qcwd Qayz.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import Qbp1 QakI QY.
Import Qa5R QajZ QbnT QmD QhC QU.

Import Qc6r QiD QapH Qc6 QbrF QcK Qcj QaE Qkm.

 
Lemma YaUl(s:RunState)ev rec msg bs pl rows n bo arr tx log builder other fence first:
YlD bs pl rows n bo arr tx log builder other fence first s ->
Yaw s ev rec ->Yj s ev 168=Yj s msg 152 ->
Yjr s msg 152.
Proof.
intros(e & r & a & b & Fr & Lo & Gap & Stack & Mem)Ex L.
pose proof(proj1 Stack)as E;pose proof(proj1(proj1 Ex))as E2;unfold YD in E,E2;rewrite E2 in E;injection E as <-.
destruct(YbgI s bs pl rows n bo arr tx log builder other fence first ev a b Mem)as(_ & _ & A & _).
destruct Mem as(_ & _ & Link & _).
intros hp P;destruct(A hp P)as(q & H & R).
exists q;split;[|exact R].
rewrite <-L,<-H,!Ybo,Link;reflexivity.
Qed.
End Qa15.

Module Qb4A.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QaL0.
Import Qfm BBCall Qhq BBCopy QvT QsN Qku QeD Qa5Q Qb2 QdA QwD Qke QaRi QaaD QbeX QaQI QbKK Qa9V QbuF Qbxq Qbbd Qamf QacO Qkq Qau Qb8 Qan QaK Qdi Qa1 Qbj Qap Qca Qak Qbu Qaj QaN Qhk QaB0 QZr QawO QbY QeP QvG QpV QbE QcB Qa5 QQ QaQ Qa6 QiT QkF Qab QXQ Qai QaH Qkx Qe6 Qfg Qeo QJ Qac Qag Qxd Qi1 QcY Qaa QN QYT Qxj QaCP Qx5 Qy9 QG Qay QwP QnM Qms QFJ QxO QxA Qv4 Qv7 Qcb7 Qcwd Qayz.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import Qbp1 QakI QY.
Import Qa5R QajZ QbnT QmD QhC QU.

Import Qc6r QiD QapH Qc6 QbrF QcK Qcj QaE Qkm.

Import Qa15 Qas0 QbDK QbAf Qbp0 QbTZ QAZ Qks.
Definition Yf5B(d:bool)(e:RunState):=
(forall en,reached(Ye1 d)e Yby en ->
forall s,reached Yby en gc_col s ->YRN gc_col s(strlit "increment_nonce")YdHP) /\
(forall u2,reached(Ye1 d)e YcN u2 ->
YRN(before_mark YrQ YcN)u2(strlit "increment_nonce")YdHP /\
forall w last ex,tail_active u2 ->reached YcN u2 Yhr w ->evaluate(Yhr,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yawb w).
End Qb4A.

Module Qcwe.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qci QjN QT Qke QaaD QaQI QbHo QKT Qa9V QAZ QaK Qap Qbu Qaj QBF Qj9 Qsb QsK QQ QeV Qab Qai Qao QJ Qis Qaa QN Qa3 QG QRJ Qam.
Import QaM Qac QaB Qamf Qgh.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark YrQ YcN).
Lemma Yhg1 input ctxt s0 k lower(a u h last o:S)ev rec v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a YcN h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YRN prefix h(strlit "increment_nonce")YawY ->qbb o ev rec h ->
evaluate(YcN,h)=(Some(panSem.Return v),last) ->
exists w mid,reached YcN h Yhr w /\qbb o ev rec w /\
evaluate(Yhr,w)=(None,mid) /\Yl last=Yl mid.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap Seed I Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as M.
assert(W:Ybqw o ev rec prefix h YRf).
{ intros site f args Name Here;unfold YRf,YNR in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(YfdC input ctxt s0 k lower a u h o ev rec site args D U P Root Rd DRun Cut M Fe Gap Here Seed).
- exact(YcOu input ctxt s0 k lower a u h o ev rec YrQ YcN site args D U P Root Rd DRun Cut Fe Gap Here). }
destruct(YgP _ _ _ _ sc_cut _ _ _ _ _(reached_root YcN h)Run)as(w & lst & Path & Site & _ & Bind).
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(YaHz h pre o ev rec _ None YRf tail_covered M Fe Gap W I Exec Logic.I)as Ipre.
pose proof(YoF o pre w ev rec(eq_sym Data)Ipre)as Iw.
destruct(YaB Yhr _ _ _ _ eq_refl Bind)as(m & Sc & Ret).
exists w,m;exact(conj(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))(conj Iw(conj Sc(eq_trans Exit(Yjk _ _ _ _ Ret))))).
Qed.
End Qcwe.

Module Qyw.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QaL0 Qamf.
Import QiD QapH Qfm Qkm BBCall Qhq BBCopy QvT QsN Qku QeD Qa5Q Qb2 QdA QwD QY Qke QbnT QbKK Qa5R Qbp0 QbAf QbDK QbTZ QbuF Qbxq Qbbd QajZ QakI QacO Qkq Qau Qb8 Qan QaK Qdi Qa1 Qbj Qap Qca Qak Qaj QaN Qc6 QuH Qhk QaB0 QZr QawO Qaup QbY QeP QvG QpV QbE QcB Qa5 QQ QaQ QiT QkF Qab Qai QaH Qkx Qe6 Qfg Qeo QJ Qac Qag Qxd Qi1 QcY Qaa QN QYT Qxj QaCP Qx5 Qy9 QG Qay QwP QnM Qms QFJ QxO QxA Qv4 Qv7 Qbp1 Qa15 Qb4A Qayz.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Definition Ye5N(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
~(exists z,Y3J a z(w2n op) /\u=set_locals(locals a)z) ->
forall ev rec,Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
YdG a bs pl rows n bo arr tx log builder msg fence first /\
Ycx bs tx msg fence first x ev /\
Yj a ev 168=Yj a msg 152 /\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached Yz a(Ye1 d)e ->
Yl e=Yl a ->Yf5B d e.

Import QxO.
Theorem YfKP input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->Ye5N start lower ->
YdRe start lower(fun v=>v=240 \/v=245) (Y3J).
Proof.
intros D start U P AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Eop NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.

assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.

destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Sites).
pose proof(proj1 Ix)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(YPj input ctxt s0 k a D Site)as(block & B & Floor).
fold a in Bs;rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaH _ _ _ _(Ycf head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & RootWarm & Fin & Oth & _).
pose proof(YIg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(YaUl a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(Yqp bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
assert(Ready:forall d e,w2n op=(if d:bool then 245 else 240) ->
reached Yz a(Ye1 d)e ->
reached QG.entry_call start(Ye1 d)e ->
Yl e=Yl a ->pair_ready d e ev rec).
{ intros d e Op Handler Root Ea.
assert(ScratchE:YbY e Yc3 Yc2 YF).
{ unfold YbY;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
destruct(Yexg input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfh a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfS bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))))as(Prefix & Sender).
split;[exact Prefix|].
destruct(Sites d e Op Handler Ea)as(G & T).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Reads:forall en w,reached(Ye1 d)e Yby en ->reached Yby en Ygs w ->
YamA w ev /\YaAw w ev).
{ intros en w AtG Rw.
destruct(Sender en AtG)as(Src & Warm & Transport & ca & Arg & Owned).
destruct(YdPR input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site
(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(Row & Make).
exact(conj Row(Make ca Arg Owned(Transport(Y2w a e msg Ea Init)))). }
assert(Nonce:forall en t branch,reached(Ye1 d)e Yby en ->reached Yby en branch t ->
(branch=gc_col \/branch=YcN) ->Yb4r t).
{ intros en t branch AtG AtB Arms.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
refine(YdHW input ctxt s0 k lower a u en t branch D U P Site
(Yn _ _ _ _ _ _ Handler AtG)Body Low Men AtB Arms _).
intros w s Rw RunW;exact(Yd4N w s ev(path_mapped _ _ _ _ Men Rw)
(proj2(Reads en w AtG Rw))RunW). }
apply(Yewa input ctxt s0 k lower a u e ev rec d D U P Site Body Low Fr Gap Handler).
split.
- intros en AtG.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
split;[exact(sender_runtime en Men(proj1(Sender en AtG)))|split].
{ intros t Hit;exact(nonce_read t true(path_mapped _ _ _ _ Men Hit)
(Nonce en t gc_col AtG Hit(or_introl eq_refl))(G en AtG t Hit)). }
intros w Rw.
pose proof(Yn _ _ _ _ _ _ Handler AtG)as RG.
destruct(Reads en w AtG Rw)as(Row & Seed).
pose proof(path_mapped _ _ _ _ Men Rw)as Mw.
split;[exact Row|split;[exact(YbWX w ev Mw Seed)|]].
exact(YcjV input ctxt s0 k lower a u w ev D U P Site
(Yn _ _ _ _ _ _ RG Rw)Body Low Mw Seed).
- intros h AtH;destruct(T h AtH)as(Inc & Seeds);split.
{ destruct(YaVP d e h(proj1 Me)AtH)as(en & AtG & Hit).
exact(nonce_read h false(path_mapped _ _ _ _ Me AtH)
(Nonce en h YcN AtG Hit(or_intror eq_refl))Inc). }
intros w last ex ActiveTail R Iw Fault.
exact(YdAq input ctxt s0 k lower a u w last e ev rec ex
D U P Site(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ AtH R))
Body Low Fr Gap(Seeds w last ex ActiveTail R Fault)Iw Fault). }
destruct Eop as[E|E].
- assert(Fa:eval a Yan=Some(ValWord(n2w 240)))by(rewrite Fetch,<-E;reflexivity).
destruct(Yj43 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
(fun e Rl Re Fe=>Ready false e E Rl Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;apply NLz;rewrite E;exact Bad].
- assert(Fa:eval a Yan=Some(ValWord(n2w 245)))by(rewrite Fetch,<-E;reflexivity).
destruct(Yj44 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
(fun e Rl Re Fe=>Ready true e E Rl Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;apply NLz;rewrite E;exact Bad].
Qed.

Theorem Yiii input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->Ye5N start lower ->Yeb9 start lower ->YcIk start lower.
Proof.
intros D start U P AWH GS Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 P2 Arena.
destruct(classic(w2n op=240 \/w2n op=245))as[Eop|Nop].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41(fun H=>False_ind _(Nop H))P2 Arena). }
destruct(classic(exists z,Y3J a z(w2n op) /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41(fun _=>Lz)P2 Arena). }
apply(YaNB start x y u pc Bx Run Ey P2).
exact(YfKP input ctxt s0 k lower D U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Eop NLz).
Qed.
End Qyw.

Module QXR.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM Qbz QbB Qax QN QT Q0w Qbi.
Import string.
Import QEr Qke QAZ QjN.
Import Qfs QQM.
Import ListNotations.
Definition start_mark(p:prog 64):=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "start_child")|_=>false end.
Definition YbhT f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit
["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"execute_block";"generic_call";"generic_create";"main";"op_call";"op_callcode";"op_create";"op_create2";
"op_delegatecall";"op_dispatch";"op_staticcall";"process_checked_system_transaction";"process_create_message";
"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";
"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"])).
Example start_excluded:forallb(YaE start_mark YbhT)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst evaluate.
Inductive start_spine:prog 64->Prop:=
| start_here:start_spine YTa
| start_dec k sh e b:start_spine b ->start_spine(Dec k sh e b)
| start_seq a b:YrQ(Seq a b)=false ->excludes_site start_mark YbhT a=true ->start_spine b ->start_spine(Seq a b)
| start_bind k sh f args b:YbhT f=true ->start_spine b ->start_spine(DecCall k sh f args b).
Example start_spine_checked:start_spine YcN.
Proof.
repeat first[apply start_here|apply start_dec|apply start_seq;[reflexivity|vm_compute;reflexivity|]|apply start_bind;[vm_compute;reflexivity|]].
Qed.

Lemma YgrO {F} s f args b ls rt w:
code s=Yi ->QJ.entry_call s f args b ls rt ->YbhT f=true ->
reached b(set_locals ls(dec_clock s))Yhr(w:state 64 F) ->False.
Proof.
intros C Ent A R.
pose proof(Yeh start_mark YbhT start_excluded _ _ _ _ _ _ C Ent A)as No.
pose proof(YaT start_mark YbhT start_excluded b(set_locals ls(dec_clock s))_ _ C No R)as Bad.
change(true=false)in Bad;discriminate Bad.
Qed.

Lemma Ye98 {F} p(s w:state 64 F):
start_spine p ->code s=Yi ->reached p s Yhr w ->caller_path YrQ YTa w p s.
Proof.
intros Sp;revert s;induction Sp;intros s C Reach;
destruct(Ya5 _ _ _ _ Reach)as[(Bad & _)|(q & u & Edge & Tail)];try discriminate Bad;
pose proof(Ye5 _ _ _ _ C Edge)as Cu.
- unfold YTa in Edge;inversion Edge;subst.
+ destruct(Ya5 _ _ _ _ Tail)as[(_ & ->)|(b & v & Enter & Next)];[apply at_mark;reflexivity|].
unfold Yhr in Enter;inversion Enter;subst;exfalso.
eapply YgrO;[exact C|eassumption|vm_compute;reflexivity|exact Next].
+ destruct(Ya5 _ _ _ _ Tail)as[(Bad & _)|(b & v & Enter & Next)];[discriminate Bad|inversion Enter].
- inversion Edge;subst;eapply after_dec;[reflexivity|eassumption|reflexivity|eapply IHSp;eassumption].
- inversion Edge;subst.
+ pose proof(YaT start_mark YbhT start_excluded _ _ _ _ Cu H0 Tail)as Bad.
change(true=false)in Bad;discriminate Bad.
+ eapply after_seq;[exact H|eassumption|eapply IHSp;eassumption].
- inversion Edge;subst.
+ exfalso;eapply YgrO;[exact C|eassumption|exact H|exact Tail].
+ eapply after_bind;first[reflexivity|eassumption|eapply IHSp;eassumption].
Qed.

Example begin_excluded:forallb(YaE YrQ YbhT)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example begin_spine:checked_spine YrQ YbhT YcN=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ydaz {F}(s w t:state 64 F):
code s=Yi ->reached YcN s Yhr w ->reached YcN s YTa t ->w=t.
Proof.
intros C At Other.
exact(Yble YrQ YbhT begin_excluded YcN s w t YTa begin_spine C
eq_refl(cut_path_reaches _ _ _ _ _(Ye98 _ _ _ start_spine_checked C At))Other).
Qed.
Lemma Yljm {F}(s w last:state 64 F)ex:
code s=Yi ->reached YcN s Yhr w ->
evaluate(Yhr,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
exists t,evaluate(YcN,s)=(Some(Exception(strlit "EvmErr")ex),t).
Proof.
intros C At Run.
assert(B:evaluate(YTa,w)=(Some(Exception(strlit "EvmErr")ex),last)).
{ unfold YTa;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run;reflexivity. }
destruct(Yjy _ _ _ _ _(Ye98 _ _ _ start_spine_checked C At)_ _ B)as(t & Done & _).
now exists t.
Qed.
End QXR.

Module QU1.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QPY QhC QEr QRK QFO QeD QU Qke Qan QZ Qap QaE Qvz QBF QQ QFb QJ QN QdY Qad Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Definition YbcW(s:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first ca sender,
YG ev /\YD s ev /\
Ybu s bs pl rows n bo arr tx log builder msg fence first /\
Ya s(strlit "sender_address")sender /\Ycv bs tx msg fence first s sender /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YF<=w2n bs /\
Ya s(strlit "contract_address")ca /\Yb4 s bs tx msg fence first ca.

Lemma Ydod(s t:S)ev:
YbcW s ev ->gas_step s t ev ->YXG s t ->YbcW t ev.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender &
Fr & Act & Ix & Sender & Key & J & Floor & K & Created) (G & D & B & W)Names.
assert(Outer:Y57 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YAN s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_ & Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender.
refine(conj Fr(conj _(conj _(conj _(conj(Yk7 bs tx msg fence first s t sender Pass Key)
(conj _(conj Floor(conj _(YQl s t bs tx msg fence first ca Pass Created))))))))).
- unfold YD;rewrite G;exact Act.
- pose proof(proj1 Ix)as(hp & old & fresh & warm & Ptr & Align & Lim & _).
destruct Ix as(R & Reads & Fields & Links).
refine(YrL s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yo;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
- unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
- rewrite G;exact J.
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
Qed.

Lemma YcL9(s t:S)ev r:
mapped s ->YD s ev ->Yp7 r ->evaluate(YcN,s)=(r,t) ->
exists u last,reached YcN s(YLu false)u /\gas_step s u ev /\YXG s u /\
evaluate(YLu false,u)=(r,last).
Proof.
intros M A F Run.
set(slot:=match YcN with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match YcN with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
change(evaluate(Dec(strlit "reservoir")One slot(Seq store(YLu false)),s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s slot)as[v|]eqn:V in Run;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate Run].
destruct(bool_decide _)eqn:H in Run;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate Run].
lazymatch type of Run with context[evaluate(_,?st)]=>set(x:=st)in Run end.
destruct(evaluate(Seq store(YLu false),x))as[o last]eqn:Body in Run;injection Run as -> <-.
assert(X:reached YcN s(Seq store(YLu false))x).
{ eapply reached_child;[apply reached_root|apply dec_run;[exact V|exact(proj1(bool_decide_spec _)H)]]. }
assert(G:Yam3 ev store)by(apply Ybr5;vm_compute;reflexivity).
assert(L:YXG s x).
{ intros k I;unfold x;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity. }
destruct(seq_split _ _ _ _ _ Body)as[(u & Write & Tail)|(Bad & Write)].
- destruct(G x u None M A(or_introl eq_refl)Write)as(Step & Loc).
exists u,last;refine(conj(reached_child _ _ _ _ _ _ X(seq_right_run _ _ _ _ Write))(conj Step(conj _(Tail)))).
intros k I;exact(eq_trans(Loc eq_refl k I)(L k I)).
- assert(Store:forall dst val,evaluate(panLang.Store dst val,x)<>(r,last)).
{ intros dst val W;rewrite evaluate_eqn in W;cbn[evaluate_body]in W.
destruct(eval x dst)as[[[ptr]| |]|],(eval x val)as[w|];try(destruct F as[(v0 & ->)|(v0 & ->)];discriminate W).
destruct(mem_stores _ _ _ _)in W;destruct F as[(v0 & ->)|(v0 & ->)];discriminate W. }
exfalso;unfold store in Write;exact(Store _ _ Write).
Qed.
End QU1.

Module QUV.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qbif QhC Q2R Qbch QzY QawR Qbcf QazK QeD QAs Qb9 QeH QT QBZ QU Qap4 Qan QaK Qaj Qvz QQ QbZ Qab Qai QJ Qac Qag Qaa QN QdY QG Qaq Qbo Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yi9t input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->
reached Yz d(Yh guestFn_modify_state_commit)en ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Ya en(strlit "addr")addr ->Ycv bs tx msg fence first en addr ->
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
Ybu t bs pl rows n bo arr tx log builder msg fence first /\
Yb1 en t bs tx msg fence first /\
(forall a,YA msg 176 a ->memory t a=memory en a).
Proof.
intros D start Site Path(R & Ix & Fields & Links)J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Path))as Me.
destruct(YUr input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(Order & K & Before & After & Cap).
destruct Key as[Sep|Created].
- assert(Range:Yol tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
destruct(Ya25 en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as(New & Index & Floor & All & High & Msg).
pose proof(YbEH en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as Step.
exact(conj(conj New(conj Index(conj Floor All)))(conj(fun X H=>proj1(proj2 Step X H))Msg)).
- destruct(Ya3n en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Created Run)as(New & Index & Floor & All & Keep & High & Msg).
exact(conj(conj New(conj Index(conj Floor All)))(conj Keep Msg)).
Qed.
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).

Theorem YdAl input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot Yz d ->reached Yz d nonce s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YF<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall a,YA msg 176 a ->memory t a=memory s a) /\
Tables t /\Yb1 s t bs tx msg fence first.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time.
pose proof(Yn _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->
Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Key z /\Yb1 s z bs tx msg fence first /\
(forall a,YA msg 176 a ->memory z a=memory s a)).
{ intros g z val At E Arg Get.
pose proof(Yeb s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yb2 s g _ _ _ _ _ _(Ya1 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z /\Yb1 g z bs tx msg fence first /\
(forall a,YA msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(Y0m input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))as(New & Keep & Words);auto.
- destruct(YXk input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Created Floor Get ltac:(lia))as(New & Keep & Words);auto. }
destruct Both as(New & Keep & Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Yb2 g z _ _ _ _ _ _ Keep Created).
- split;[|intros a C;rewrite(Words a C),(f_equal memory E:memory g=memory s);reflexivity].
exact(YeA s g z _ _ _ _ _(Ya1 s g _ _ _ _ _ E)Keep). }
unshelve epose proof(Yasa s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Kz & Rz & Wz).
pose proof(YrL z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yb2 z u _ _ _ _ _ _(fun X H=>proj1(Yxg z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Yi9t input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v
D Root Path New Ju A Ku Body)as(Final & Keep & Wlast).
split.
{ intros a C;rewrite(f_equal memory End:memory t=memory last),(Wlast a C).
rewrite(table_older_words _ _ _ _ Frame a);[exact(Wz a C)|].
destruct Live as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Msg & Fit & _).
pose proof(table_heap_before _ _ _ _ Frame)as Old.
unfold Yo in Ptr,Old;rewrite Old in Ptr;injection Ptr as <-.
unfold YA in C;lia. }
split;[exact(Yeb last t _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yx End)(f_equal memaddrs End)(f_equal be End)Final)|].
refine(YeA s z t _ _ _ _ _ Rz _).
refine(YeA z u t _ _ _ _ _(fun X H=>proj1(Yxg z u _ _ _ _ _ hp top Frame X H))_).
exact(YeA u last t _ _ _ _ _ Keep(Ya1 last t _ _ _ _ _ End)).
Qed.

Theorem YbIh input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot Yz d ->reached Yz d nonce s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YF<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t /\Yb1 s t bs tx msg fence first.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time.
exact(proj2(YdAl input ctxt initial k d s t ca lower bs pl rows n bo arr tx log builder msg fence first ret
D Root Rd U P M I Addr K J Floor Call Time)).
Qed.
End QUV.

Module Qc6s.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QhC QVd QEr QWL QSX QFO QY QU Qke QaL0 QXR QAZ Qb8 Qan Qap Qbg QaE QQ Qab QJ Qaa QmP QN QdY Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yljn(s w a stop:S)bs pl rows n bo arr tx log builder msg fence first ev rec ca sender ex:
mapped s ->reached YcN s Yhr w ->reached YcN s(nonce_tail false)a ->
evaluate(nonce_tail false,a)=(Some(Exception(strlit "EvmErr")ex),stop) ->
YG ev ->Yaw s ev rec ->YXl s a ->
Ybu a bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YF<=w2n bs ->
Ya a(strlit "contract_address")ca ->Ya a(strlit "sender_address")sender ->
Yb4 a bs tx msg fence first ca ->Yawb w.
Proof.
intros M Sc Path Run Fr Stack Keys Tables J Floor Ca Sender New.
assert(Flow:Yp7(Some(Exception(strlit "EvmErr")ex)))by(right;now exists ex).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Low & Ord & Parent) & _).
unfold YD in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(Ybdk a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)
as(x & z & At & Eq & Cx & Sx & Mark & Mem & Body & End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Ybdl x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)
ltac:(rewrite G;exact Sa)ltac:(rewrite G;exact Fa)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Flow Body)as(m & site & last & Visit & Cm & Cs & Ms & Fs & _ & Bound & Room & Gl & From & To & A & B & Outside & Tail & Exit).
pose proof(Yn _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
pose proof(Yn _ _ _ _ _ _ Path Next)as Site.
pose proof(Ydaz s w site(proj1 M)Sc Site)as ->.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
refine(conj(YafB a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside)
(conj _(conj Floor(conj Cm(conj To _))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact J. }
refine(Yb2 a site bs tx msg fence first ca _ New).
intros owns R.
refine(Yiz a site bs tx msg fence first owns R(YbN _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
End Qc6s.

Module QbeY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QhC QVd QEr QWL QSX QFO QY QU Qke QaL0 QXR QAZ Qb8 Qan Qap Qbg QaE QQ Qab QJ Qaa QmP QN QdY Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qb9 QeD.
Definition YarK(s:S):=
exists bs pl rows n bo arr tx log builder msg fence first m ca sender sp fp,
Ybu s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YF<=w2n bs /\
Ya s(strlit "cm")m /\
Yj s m 32=panSem.Word ca /\Yb4 s bs tx msg fence first ca /\
Yj s m 16=panSem.Word sender /\Ycv bs tx msg fence first s sender /\
Ya s(strlit "child_mark")sp /\Ya s(strlit "child_mem_mark")fp /\
w2n m+176<=w2n sp /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp).

Definition YbJ2(s w:S):=
YarK w /\exists a,reached YcN s(nonce_tail false)a /\
FLOOKUP(globals a)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr").

Theorem YjPd(s w a stop:S)bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v:
mapped s ->reached YcN s Yhr w ->reached YcN s(nonce_tail false)a ->
evaluate(nonce_tail false,a)=(Some(panSem.Return v),stop) ->
YG ev ->Yaw s ev rec ->YXl s a ->
Ybu a bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YF<=w2n bs ->
Ya a(strlit "contract_address")ca ->Ya a(strlit "sender_address")sender ->
Yb4 a bs tx msg fence first ca ->Ycv bs tx msg fence first a sender ->YbJ2 s w.
Proof.
intros M Sc Path Run Fr Stack Keys Tables J Floor Ca Sender New Read.
assert(Flow:Yp7(Some(panSem.Return v)))by(left;now exists v).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Low & Ord & Parent) & _).
unfold YD in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(Ybdk a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)
as(x & z & At & Eq & Cx & Sx & Mark & Mem & Body & End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Ybdl x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)
ltac:(rewrite G;exact Sa)ltac:(rewrite G;exact Fa)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Flow Body)as(m & site & last & Visit & Cm & Cs & Ms & Fs & _ & Bound & Room & Gl & From & To & A & B & Outside & Tail & Exit).
pose proof(Yn _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
pose proof(Yn _ _ _ _ _ _ Path Next)as Site.
pose proof(Ydaz s w site(proj1 M)Sc Site)as ->.
split.
2:{ exists a;split;[exact Path|rewrite Gl,FLOOKUP_UPDATE;reflexivity]. }
assert(Keep:Yb1 a site bs tx msg fence first).
{ intros owns R.
refine(Yiz a site bs tx msg fence first owns R(YbN _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca,sender,sp,fp.
refine(conj(YafB a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside)
(conj _(conj Floor(conj Cm(conj To(conj(Yb2 a site _ _ _ _ _ _ Keep New)_)))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact J. }
refine(conj From(conj _(conj Ms(conj Fs(conj Room _))))).
- destruct Read as[Sep|R];[now left|right;exact(Yb2 a site _ _ _ _ _ _ Keep R)].
- rewrite Gl,!FLOOKUP_UPDATE;auto.
Qed.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QhC QzY QEr QFO QeD Qb9 QeH QU Qke QU1 QMa QaL0 QKT QUV Qc6s QXR QAZ Qb8 QaK Qaj QQ QbZ Qab Qai QJ Qaa QN QkW QG.

Import ListNotations.


Theorem YgsA input ctxt s0 k lower(d u s w last:S)ev rec v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz d ->reached Yz d YcN s ->
evaluate(Yz,d)=(None,u) ->lower<=clock u ->
YbcW s ev ->Yaw s ev rec ->
reached YcN s Yhr w ->evaluate(YcN,s)=(Some(panSem.Return v),last) ->
YbJ2 s w.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as M.

assert(Flow:Yp7(Some(panSem.Return v)))by(left;now exists v).
destruct(YcL9 s last ev _ M(proj1(proj1 Stack))Flow Run)as(x & y & Path & Gas & Names & Body).
destruct(Ydod s x ev I Gas Names)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender &
Fr & Act & T & Addr & Key & J & Floor & Ca & New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(YawX x y false sender _ Mx Addr Flow Body)as(en & fin & rv & after & Site & Init & Arg & Nonce & Out & Loc & Next & Tail).
pose proof(Yn _ _ _ _ _ _ Rd(Yn _ _ _ _ _ _ Path Site))as Visit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(Ync x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te & Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Ycv bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yb2 x en _ _ _ _ _ _(Ya1 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(YbIh input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf & Keep).
destruct(Ync fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf
(Yb2 en fin _ _ _ _ _ _ Keep Ke))as(Ta & Ka).
pose proof(Yn _ _ _ _ _ _ Path Next)as Pa.
refine(YjPd s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v
M Sc Pa Tail Fr Stack _ Ta _ Floor _ _ Ka _).
- destruct(YeK s ev rec Stack)as(sp & Sp & _).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin),
(YaPF en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root(Yn _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit(proj1 journal_globals_fixed));exact Je.
- unfold Ya;rewrite Loc;exact Ca.
- unfold Ya;rewrite Loc;exact Addr.
- destruct Read as[Sep|R];[now left|right].
exact(Yb2 fin after _ _ _ _ _ _(Ya1 fin after _ _ _ _ _ Out)
(Yb2 en fin _ _ _ _ _ _ Keep R)).
Qed.
End QbeY.

Module Qc6t.
Import Base.
Import words.
Import panSem.
Import QaA QY Qjc QZ QaI QbW Qbf QaG QQ3 Qaq Qar QaO Qad Qng QaT QeE Qcd.

Import Qbdu Qeu Qbn.
Open Scope N_scope.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem YhpA {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp stop rec:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
window_output s t hp stop bs rec ->
YbT s tx ->
(forall spec,List.In spec tx_rows ->YfH s tx spec) ->
YbT t tx /\
(forall spec,List.In spec tx_rows ->YfH t tx spec).
Proof.
intros Tables[Ptr Stop Al(Span & Limit)G Domain Byte Keep High]Floor Rows.
assert(Owned:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold Ybp;right;right;right;right;right;auto. }
pose proof Tables as(cap & old & fresh & warm & Heap & _ & _ & Before & TxFence & Fence & Msg & First & _).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(RecordCell:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
{ apply(Yhg s t tx Floor);intros spec Member;exact(RecordCell _(transaction_field_fits spec Member)). }
intros spec Member;destruct(Rows spec Member)as(cap & row & H & Slot & Linked).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(Yx9 s bs pl rows n bo arr tx log builder msg fence first
spec(Yv row)Tables Member Slot)as(h & actual & Hp & _ & Address & _ & Actual & Apart).
assert(Eq:actual=row)by(exact(Ya6 s h hp actual row Actual(proj1 Linked)Address)).
subst actual.
exists stop,row;split;[exact Stop|split;[rewrite RecordCell by(exact(transaction_field_fits spec Member));exact Slot|]].
apply(YpT t hp stop row Span).
apply(Yed s t hp row Linked Domain Byte).
intros b len a Seg Cell.
destruct(proj1 Linked)as(Low & Width & Wide & Contents).
destruct(Ycu s hp _ _ _ _ Contents Low Wide b len Seg)as(Min & Len & Top).
specialize(Apart _ _ b len Owned Seg).
unfold YS in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
unfold YA in Cell;apply Keep;lia.
Qed.
End Qc6t.

Module QdFG.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import QbP Qcaw Qbdu QcA QT Qa2 Qau QTI Qan QdK Qaj Qdw QfE QQ Qcs Qab Qai QhJ Qaf Qao QJ Qcm QNg QN QG QakR Qad Qae.

Import QbjN QbuC Qbdv Qa07 Qaqv Qaia Ql2 QaG QaiY QFC Qsb Qj9 QkW Qaa Qac Qap QsK QU QbZ QfY Qbv QPq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).

Import QbKL Qhk QbwL QbjM Qb9 QeD QaR QaA QvG Qnu QaE Qkh QFb.

Import Qc0q QblH QdY Qag Qc6t.
Theorem Yh0J input ctxt s0 k(s t:S)ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deploy_checks s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YD s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YF<=w2n bs ->Ya s(strlit "addr")key ->YeR s bs 72 20 key ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Look Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YamE _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)
as[Eq|(x & y & a & b & r & q & Rx & Ex & Kx & Mark & Ra & Ea & Read & Et)].
{ exact(Yeb s t _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycd s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(YaiP x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G & hp & H & Fit).
pose proof(Ynf s x bs 72 20 key Ex Bk)as Bx.
pose proof(Yeb s x _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yx Ex)(f_equal memaddrs Ex)(f_equal be Ex)Ix)as Ixx.
destruct(YgTX x y bs pl rows n bo arr tx log builder msg fence first key r
Mx Ixx Kx(fun hp row=>Ye0x x bs 72 20 key hp row Bx)Mark)as(Iy & _).
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(YbpR input ctxt s0 k a D Root)as(owner & nib & Bs & Nib & Nlo).
pose proof R as(h & old & fresh & warm & Ptr & Al & Lim & Room & Tx & Fm & Mf & End & BG & _).
assert(Ka:forall name,List.In name Ywm ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as <-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold Ywm;cbn[List.map List.In];tauto]. }
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya4 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2 & os & fs & ws & HH & Align & Hi & BT & TF & FM & MF & Fh & _).
unfold Yo in H,HH;rewrite H in HH;injection HH as <-.
destruct(Ya8T input ctxt s0 k a b lower bs hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)
Sponge Nib Nlo Read Floor(N.le_refl _)Spa)as(stop & Out).
destruct(Yeb y a _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yx Ea)(f_equal memaddrs Ea)(f_equal be Ea)Iy)as(Layout & Ind & Fields & Links).
pose proof(YhpA a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Layout Out Fields Links)as(Tf & Tl).
pose proof(YbFw x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark
(Yfh s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Look))as Ly.
destruct(Yd5i a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Out
(Yfh y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Ly))as((Rb & _ & Ib) & _).
exact(Yeb b t bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx Et)(f_equal memaddrs Et)(f_equal be Et)(conj Rb(conj Ib(conj Tf Tl)))).
Qed.
End QdFG.

Module QbDL.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qi7 QdV QbL QaB QT QU Qm7 Qap QTN Qap0 QFC Qbu Qaj QaiY QZh Qsb QpV QQ QbZ Qbp Q8H QKg Qc2 Qab Qai Qaf Qao QL2 QJ QfY Qac Qbs Qgh Qnu Qaa QaG QN QkW QoD Ql2 QG QaO Qam QacX Qach.

Import QbuB QXQ QsK QaaD Qj9 QaK Qa3 Qis QaV Qbv.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QaQI Qcv8 Qcb5 Qa07 QeV Qe4 QbZ QfY Qaa Qnu Qan QaG QU Qsb.
Import QdFG Q2R QdY Qag.
Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.


Import Qc6o QaY6 Qhk QhC QeD QaV9 Qkh Qb9 QTN QaE QvG Qa6.

Theorem YenJ input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_account_deployable)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YD en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YF<=w2n bs ->Yah bs tx ->Ya en(strlit "addr")target ->
Yb4 en bs tx msg fence first target ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
Ybu z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix Tables.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.

pose proof(Ya4 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Yb2 en e bs tx msg fence first target
(Ya1 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(YafC input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P(Yfh en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass & Im & _).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(Yfh mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yb2 e mid bs tx msg fence first target Pass CeKey)as(Al & _ & Owned).
pose proof(proj2(YST mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
assert(Ax:YD x ev).
{ change(YD mid ev);unfold YD;rewrite(Ysn e mid _ Ce Get _(or_introl eq_refl));exact Act. }
pose proof(YJO e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya4 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
destruct(YXk input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P(Yeb en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)
eq_refl CeKey Sponge Get ltac:(lia))as(Mid & _).
pose proof(Yh0J input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Ax Sx Floor Sponge Key
(Ynf mid x _ _ _ _ eq_refl Bk)Ixx
(Yeb mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Mid))as Final.
exact(Yeb last z _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)Final).
Qed.
End QbDL.

Module QbPz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QbL QZi QaE6 QeD Qb9 Qkg QY QT Qke QaY6 Qbcr QbPy QacO Qan QaK QZ QbF Qap QaE Qhk QvG QQ QbZ Qa6 Qab QFb Q3P QXQ Q8P Qai QJ Qac Qaa QN QG Qa7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Import QU QTN Qiu QbzG Qa5R QhC QajZ QmD.
Import Qas0 Qa3 QsK QPY QRK Qa9V QaQI Qao Qis QaG QbXM QaD Qaz.

Import Qvz Qbo QdY QAs Qae Qag Qad.

Definition YbIj(s:S):=exists bs pl rows n bo arr tx log builder msg fence first addr ev,
YG ev /\YD s ev /\
Ybu s bs pl rows n bo arr tx log builder msg fence first /\
Ya s(strlit "sender_address")addr /\Ycv bs tx msg fence first s addr /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YF<=w2n bs.

Lemma Ycpr(s:S)hit:
mapped s ->YbIj s ->
YRN(YaCC hit)s(strlit "increment_nonce")YdHP.
Proof.
intros M(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & addr & ev & Fr & Act & Ix & Sender & Key0 & J & Floor)
site args x p ls rt Here Route Enter.
destruct(YaPG s x ev hit site args M Act Route Here)as((G & D & B & W) & Names & ->).
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & Args & Lookup & _).
rewrite(proj1 Mx)in Lookup.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->).
assert(KeyAt:Ya x(strlit "sender_address")addr)by(unfold Ya;rewrite Names by(right;reflexivity);exact Sender).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
set(c:=set_locals ls(dec_clock x)).
pose proof(proj1 Ix)as(hp & old & fresh & warm & Ptr & Align & Lim & _).
assert(F:table_heap_frame s c hp hp).
{ constructor.
- exact Ptr.
- change(Yo x hp);unfold Yo;rewrite G;exact Ptr.
- exact Align.
- split;[apply N.le_refl|exact Lim].
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))G).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))G).
- exact D.
- exact B.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia).
assert(H:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia. }
destruct Ix as(R & Reads & Fields & Links).
right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
refine(conj(YrL s c bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links F)
(conj Addr(conj _(conj _ Floor)))).
- destruct Key0 as[Sep|Created];[now left|right].
exact(Yb2 s c _ _ _ _ _ _(fun X H=>proj1(Yxg s c _ _ _ _ _ hp hp F X H))Created).
- change(FLOOKUP(globals x)(strlit "journal")=Some(ValWord log));rewrite G;exact J.
Qed.
End QbPz.

Module QaX5.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qa8H QbL QPY QUL QhC QRK Qb9 QT QU QbnS QajZ QZ QaE QvG QQ QFb Q8P Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Import Qbr5 QbDK QeD Qa6 Qan Qhk Qap.

Import QbDL QbPz QdY Qvz Qbo Qad Qae.

Definition Yaaa(d s:S):=exists bs pl rows n bo arr tx log builder msg fence first ca sender ev sp,
w2n YF<=w2n bs /\YdG s bs pl rows n bo arr tx log builder msg fence first /\
Yb4 s bs tx msg fence first ca /\Ya s(strlit "contract_address")ca /\
Yah bs tx /\YG ev /\YD s ev /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\
Ya s(strlit "sender_address")sender /\Ycv bs tx msg fence first s sender /\
Ybu s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals d)(strlit "journal")=Some(ValWord log).

Lemma Yiql input ctxt s0 k lower(d s z:S)b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->Yaaa d s ->
QJ.entry_call s(strlit "account_deployable")QUL.Ynr b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->
YbIj(set_var(strlit "deployable")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & ev & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key & I & J) (vs & Args & Look & _)Run Time Jz.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
pose proof(Ya1 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yck1 input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yb2 s en bs tx msg fence first ca Enter Created)
(Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az & Post & Move).
pose proof(YenJ input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yb2 s en bs tx msg fence first ca Enter Created)
(Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yeb s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I))as Iz.
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ev.
refine(conj Fr(conj Az(conj(Yeb z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj(eq_trans Jz J)Floor)))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Yk7 bs tx msg fence first s q sender _ Key).
intros X R;destruct(Move X(Enter X R))as(Y & Ry & Keep).
exists Y;exact(conj(Ya1 z q _ _ _ _ _ eq_refl Y Ry)Keep).
Qed.

Lemma Ydxm(d s t:S)ev:
Yaaa d s ->YD s ev ->gas_step s t ev ->YXG s t ->Yaaa d t.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & child & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key & I & J)Act(G & D & B & W)Names.
unfold YD in Act,Ev;rewrite Act in Ev;injection Ev as <-.
assert(Outer:Y57 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YAN s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_ & Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj _(conj(YQl s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first s t
(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
- refine(conj Fr(conj _(conj _(conj Low(conj _(conj _(conj _ J))))))).
+ unfold YD;rewrite G;exact Act.
+ rewrite G;exact Sp.
+ unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
+ exact(Yk7 bs tx msg fence first s t sender Pass Key).

+ pose proof(proj1 I)as(hp & old & fresh & warm & Ptr & Align & Lim & _).
destruct I as(R & Reads & Fields & Links).
refine(YrL s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yo;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
Qed.
End QaX5.

Module Qa9W.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qbe QDM QhC Qb9 QbOS QVU QT QU Qan Qaj Qhk QvG QQ QbZ Qbp Qab Qai QJ Qac Qaa QN QG Qaz.
Import Qa8H.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Import alignment.

Import QblH QdY QaX5 Qag QUL QbnS Qa8H Qa3 QbL QeD QaE QvG Qap Qa6.
Theorem Yf9c input ctxt s0 k(en z:state 64 HostMemory.HostMemory)ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
w2n YF<=w2n bs ->w2n bs<=w2n(YE bs) ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
Yb4 en bs tx msg fence first key ->Ya en(strlit "addr")key ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
Ybu z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At0 U P Run Low Floor Order Ix Created Ka Tables.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(Ya4 _ _ _ _ _ _ _ _ At Whole B)as Tl.

lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> Out.
assert(Ez:Yl z=Yl last)by(rewrite <-Out;reflexivity).
pose proof(YP _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.

pose proof(Yn _ _ _ _ _ _ At0 At)as Site.
pose proof(Yfh en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb2 en x bs tx msg fence first key(Ya1 en x _ _ _ _ _ eq_refl)Created)as Cx.
destruct(YkJ x bs tx msg fence first key Cx(proj2(proj2 Index)))as(Tx & Bl).
assert(Arg:Ya x(strlit "addr")key)by reflexivity.
destruct(YdSf input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first key
D Site U P ltac:(lia) (Yeb en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)
Floor Arg Tx Bl B)as(Post & _).
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
exact(Yeb last z _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yx Ez)(f_equal memaddrs Ez)(f_equal be Ez)
(Yeb y last _ _ _ _ _ _ _ _ _ _ _ _ Data Dom Byte Post)).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ydhy input ctxt s0 k lower(d s z:S)b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->Yaaa d s ->
QJ.entry_call s(strlit "is_account_alive")QUL.Ynr b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
Yaaa d(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & ev & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key & I & J) (vs & Args & Look & _)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
destruct(YbEK input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yb2 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created)Addr)
as(Post & Pass & Scratch).
pose proof(Yb2 en z bs tx msg fence first ca Pass
(Yb2 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj(Yfh z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)
(conj(Yb2 z q bs tx msg fence first ca(Ya1 z q _ _ _ _ _ eq_refl)Cz)
(conj _(conj Order(conj Fr(conj _(conj(Scratch sp Sp)(conj Low(conj _(conj _(conj _ J)))))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- change(YD z ev);unfold YD.
rewrite(Y3F en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Yk7 bs tx msg fence first s q sender _ Key).
intros X R;exists X;split;[|auto].
exact(Ya1 z q _ _ _ _ _ eq_refl X(Pass X(Ya1 s en _ _ _ _ _ eq_refl X R))).
- refine(Yeb z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl _).
exact(Yf9c input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yb2 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created)Addr
(Yeb s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I)).
Qed.
End Qa9W.

Module Qb4B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPY QUL QRK QajZ QaE QQ Qbp QjK Qao Qi8 QN Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import ListNotations.

Import QaKI QbY5 Qke QJ Qaa Qbu Q44 Qarq Qkg QaM.
Import Qc6p QbDK Qclg QaK QG QbZ Qai Qab.
Import QbAf Qa9W QaX5 QbPz QzY QeH.
Theorem YeLF input ctxt s0 k lower(a u en t:S)branch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped en ->reached Yby en branch t ->(branch=gc_col \/branch=YcN) ->
(forall w s,reached Yby en Ygs w ->evaluate(Ys4,w)=(None,s) ->Yaaa a s) ->
YbIj t.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yb4o en t branch(proj1 M)At Arms)as(w & Enter & Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite Y9y,Yae2 in E,Path.
destruct(Qarq.path_seq _ _ _ _ _ _ Path eq_refl)as(s & Warm & Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YP _ _ _ _ Warm Mw)as Ms.
destruct(Yan5 _ _ _ _ _ _ _ Tail)as(b & ls & rt & v & z & Call & Body & Sh & Ty & Rest).
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(Ydhy input ctxt s0 k lower a s z b ls rt v D U P
(Yn _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in *.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YP _ _ _ _ Body Ms).
pose proof Post as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & ev & sp &
_ & _ & _ & _ & _ & _ & Active & _).
destruct(Yctm ev q t Mq Active Rest)as(x & Reach & Gas & Names & PathX).
pose proof(Ydxm a q x ev Post Active Gas Names)as X.
unfold YFg in PathX,Reach.
destruct(Yan5 _ _ _ _ _ _ _ PathX)as(p & l & ty & val & last & Inp & Check & Shape & Ty2 & End).
pose proof(Qarq.YTA _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)
(continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(Yiql input ctxt s0 k lower a x last p l ty val D U P
(Yn _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)_).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After(proj1 journal_globals_fixed)).
Qed.
End Qb4B.

Module Qyx.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QaL0 Qamf.
Import Qfm Qhq BBCopy QvT Qku QeD Qb2 QdA QwD Qks QY Qke QbPz Qbxq QAZ Qkq Qb8 QaK Qdi Qa1 Qbj Qap Qca Qak Qaj Qhk QeP QbE QcB Qa5 QQ QaQ QiT QkF Qab Qai QaH Qkx Qe6 Qfg Qeo QJ Qac Qxd Qi1 QcY Qaa QN Qxj Qx5 Qy9 QG Qay QwP QnM Qms QFJ Qv4 Qv7 Qyw.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Definition Yf5C(d:bool)(e:RunState):=
(forall en,reached(Ye1 d)e Yby en ->
forall s,reached Yby en gc_col s ->YbIj s) /\
(forall u2,reached(Ye1 d)e YcN u2 ->
YbIj u2 /\
forall w last ex,tail_active u2 ->reached YcN u2 Yhr w ->evaluate(Yhr,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yawb w).

Definition Yg3t(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
~(exists z,Y3J a z(w2n op) /\u=set_locals(locals a)z) ->
forall ev rec,Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
YdG a bs pl rows n bo arr tx log builder msg fence first /\
Ycx bs tx msg fence first x ev /\
Yj a ev 168=Yj a msg 152 /\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached Yz a(Ye1 d)e ->
Yl e=Yl a ->Yf5C d e.

Lemma Yk5N start lower:mapped start ->Yg3t start lower ->Ye5N start lower.
Proof.
intros M S98 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
destruct(S98 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G & T);split.
- intros en V s Hit.
exact(Ycpr s true(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ V Hit))(G en V s Hit)).
- intros h V;destruct(T h V)as(I & Rest).
exact(conj(Ycpr h false(path_mapped _ _ _ _ Me V)I)Rest).
Qed.
End Qyx.

Module Qyz.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QaL0 Qamf.
Import Qfm Qhq BBCopy QvT Qku QUL QeD Qb2 QdA QwD Qks QY Qke QaX5 Qb4B QbPz Qbp0 Qbxq QAZ Qkq Qb8 QaK Qdi Qa1 Qbj Qap Qca Qak Qaj Qhk QeP QbE QcB Qa5 QQ QaQ QiT QkF Qab Qai QaH Qkx Qe6 Qfg Qeo QJ Qac Qxd Qi1 QcY Qaa QN Qxj Qx5 Qy9 QG Qay QwP QnM Qms QFJ Qv4 Qv7 Qyx.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Definition Yf5D(a:RunState)(d:bool)(e:RunState):=
(forall en,reached(Ye1 d)e Yby en ->
forall w s,reached Yby en Ygs w ->evaluate(Ys4,w)=(None,s) ->Yaaa a s) /\
(forall u2,reached(Ye1 d)e YcN u2 ->
forall w last ex,tail_active u2 ->reached YcN u2 Yhr w ->evaluate(Yhr,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yawb w).

Definition Yg3u(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
~(exists z,Y3J a z(w2n op) /\u=set_locals(locals a)z) ->
forall ev rec,Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
YdG a bs pl rows n bo arr tx log builder msg fence first /\
Ycx bs tx msg fence first x ev /\
Yj a ev 168=Yj a msg 152 /\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached Yz a(Ye1 d)e ->
Yl e=Yl a ->Yf5D a d e.

Lemma Yk5O input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yg3u start lower ->Yg3t start lower.
Proof.
intros D start M U P S99 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
destruct(S99 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G & T).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Get:forall en branch t,reached(Ye1 d)e Yby en ->
reached Yby en branch t ->(branch=gc_col \/branch=YcN) ->YbIj t).
{ intros en branch t V R Arms.
exact(YeLF input ctxt s0 k lower a u en t branch D U P Site
(Yn _ _ _ _ _ _ Handler V)Body Low(path_mapped _ _ _ _ Me V)R Arms(G en V)). }
split.
- intros en V s Hit;exact(Get en _ _ V Hit(or_introl eq_refl)).
- intros h V;split;[|exact(T h V)].
destruct(YaVP d e h(proj1 Me)V)as(en & AtG & Hit).
exact(Get en _ _ AtG Hit(or_intror eq_refl)).
Qed.
End Qyz.

Module Qcwf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QUL QhC QY Qjc QT QU QaiJ QmD QZ Qap Qhk QvG QQ Qbq Qac Qag QbW QxQ Qmy Qbf QaG QN Qaq QdY Qar Ql2 QaO Qad Qeu Qbm Qng QaT QeE Qcd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Lemma YjaO {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YbT s tx ->(forall spec,List.In spec tx_rows ->YfH s tx spec) ->Yj s msg 152=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yj t msg 32=Yj s msg 32 /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\
YbT t tx /\(forall spec,List.In spec tx_rows ->YfH t tx spec).
Proof.
intros Tables Order Links Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_ & Cell) & _);change(Yj s msg 152=Word(Yv r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready & Away).
destruct(Yoy s t hp ret M H Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(YjU s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YR bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yj t base off=Yj s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L & Le & End);unfold Yj.
apply(W base len _ L Le End(proj1(YeZ _ _)Away base len Own));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
{ assert(Own:YR bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(L & Le & End).
unfold Yj;apply(W _ _ _ L Le End(proj1(YeZ _ _)Away _ _ Own)).
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(YJ9 s t hp r key value ret Ready H Lim M T K V Run)|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ cbn[tx_rows List.In];intros spec[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
assert(Cells:forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec In;apply(Record tx 72);[left;right;auto|exact(Fit spec In)]. }
split;[exact(Yhg s t tx Order Cells)|].
assert(Keep:forall spec,List.In spec tx_rows ->YfH s tx spec ->YfH t tx spec).
{ intros spec Member(cap & q & P & Slot & Row).
unfold Yo in P,H;rewrite H in P;injection P as <-.
exists stop,q;split;[exact Hp|split;[rewrite Cells by exact Member;exact Slot|]].
apply(YpT t hp stop q(proj1 Span)).
apply(Yed s t hp q Row Dom Byte).
intros b len a Seg C.
destruct(Ybg s tx tx_rows fresh spec Tx Member)as(p & actual & z & Eq & ((_ & Sc) & _ & _)).
assert(I:List.In actual(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya6 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));congruence).
subst actual;rename I into Iq;clear Eq.
assert(Ne:Yv r<>Yv q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq;apply(List.NoDup_remove_2(map Yv(old++fresh))(map Yv siblings)(Yv r)ND);apply in_or_app;left;rewrite Eq;apply in_map;exact Iq. }
pose proof Row as((Base & Wi & Str & Rep) & _);destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(L & N & End).
exact(W b len a L N End(proj1(YeZ _ _)(proj2 Group r q Ir(in_or_app _ _ _(or_introl Iq))Ne)b len Seg)C).
}
intros spec I;exact(Keep spec I(Links spec I)).
Qed.

Theorem YfLo {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first ca:
mapped s ->YG ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Yj s msg 152 ->Yjr s msg 152 ->
Ya s(strlit "contract_address")ca ->Yb4 s bs tx msg fence first ca ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ys4,s)=(None,t) ->
Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Link Tr K Created I Tables Run.
destruct(proj1 I)as(hp & old & fresh & warm & Ptr & _).
destruct(Tr hp Ptr)as(r & Slot & Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Yca s ev 168 M Fr);[lia|reflexivity]).
destruct(Y92 s t ev(Yv r)ca M K Ev(conj D(eq_trans Link Slot))Run)
as(en & fin & rv & Entry & Exit & Names & Tab & Key & V & SetCall).
pose proof(Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm & Cache & Idx).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en msg 152=Word(Yv r))by(rewrite(f_equal(fun x=>Yj x msg 152)Entry:Yj en msg 152=Yj s msg 152);exact Slot).
assert(H:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(Yhs s en hp r(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
destruct(Yeb s en _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yx Entry)(f_equal memaddrs Entry)(f_equal be Entry)Tables)as(_ & _ & TF & Links).
destruct(YjaO en fin bs pl rows n bo arr tx log builder msg fence first(Yv r)ca(n2w 1)rv
Rm TF Links SlotE Me Tab Key V SetCall)as(_ & _ & Tfin & Lfin).
destruct(Y5h s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created I Run)
as(_ & _ & It & _).
destruct(Yfh t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Exit)It)as(Rf & _ & Read).
exact(Yeb fin t bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx Exit)(f_equal memaddrs Exit)(f_equal be Exit)(conj Rf(conj Read(conj Tfin Lfin)))).
Qed.
End Qcwf.

Module Qa3i.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QbL QUL QhC Qb9 QY QT QU Qke QbeX QaQI QaiJ QacO QmD Qan QcK Qap Qbu QaE Qhk QvG QsK QQ Qab QXQ Qbq QjK QJ Qac QbA Qi8 QN Qa3 Qaz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Import Qa6 QeD.
Import QajZ Qclg QFC.
Import Qcwf QaX5 QdY.
Definition Ya3q(a s:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first ca,
YG ev /\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
Yj s ev 168=Yj s msg 152 /\Yjr s msg 152 /\
Ya s(strlit "contract_address")ca /\Yb4 s bs tx msg fence first ca /\
YdG s bs pl rows n bo arr tx log builder msg fence first /\w2n YF<=w2n bs /\Yah bs tx /\
exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\
Ya s(strlit "sender_address")sender /\Ycv bs tx msg fence first s sender /\
Ybu s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).

Lemma YbA5(a s t:S)ev:mapped s ->Ya3q a s ev ->
evaluate(Ys4,s)=(None,t) ->Yaaa a t.
Proof.
intros M(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca &
Fr & Ev & Link & Tr & K & Key & I & Floor & Order & sp & sender & Sp & Low & Name & Read & Fields & J)Run.
destruct(Y5h s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)
as(Names & KeyT & It & Move).
destruct(Y92 s t ev(Y8(memory s)ev 168)ca M K Ev
(conj(Yca s ev 168 M Fr ltac:(lia)eq_refl)(Ybo s ev 168))Run)
as(en & fin & rv & Entry & Exit & _ & _ & _ & _ & Call).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
pose proof(YfLo s t ev bs pl rows n bo arr tx log builder msg fence first ca
M Fr Ev Link Tr K Key I Fields Run)as Post.
refine(conj Floor(conj It(conj KeyT(conj _(conj Order(conj Fr(conj _(conj _(conj Low(conj _
(conj(Yk7 bs tx msg fence first s t sender Move Read)(conj Post J)))))))))))).
- unfold Ya;rewrite Names;exact K.
- unfold YD;rewrite(f_equal globals Exit:globals t=globals fin),
(YUD en fin _(proj1 Me)Call _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
- rewrite(f_equal globals Exit:globals t=globals fin),
(YUD en fin _(proj1 Me)Call(strlit "scratch_ptr")ltac:(unfold frame_keys;cbn[List.map List.In];tauto)),
(f_equal globals Entry:globals en=globals s);exact Sp.
- unfold Ya;rewrite Names;exact Name.
Qed.
End Qa3i.

Module Qys.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QaL0 Qamf.
Import Qfm Qhq BBCopy QvT Qku QUL QeD Qb2 QdA QwD Qks QY Qke QaX5 Qb4B QbPz Qbp0 Qbxq QAZ Qkq Qb8 QaK Qdi Qa1 Qbj Qap Qca Qak Qaj Qhk QeP QbE QcB Qa5 QQ QaQ QiT QkF Qab Qai QaH Qkx Qe6 Qfg Qeo QJ Qac Qxd Qi1 QcY Qaa QN Qxj Qx5 Qy9 QG Qay QwP QnM Qms QFJ Qv4 Qv7 Qyx.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import Qyz Qa3i.
Definition Yf5A(a:RunState)(d:bool)(e:RunState):=
(forall en,reached(Ye1 d)e Yby en ->
forall w,reached Yby en Ygs w ->exists child,Ya3q a w child) /\
(forall u2,reached(Ye1 d)e YcN u2 ->
forall w last ex,tail_active u2 ->reached YcN u2 Yhr w ->evaluate(Yhr,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yawb w).

Definition Yg3r(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
~(exists z,Y3J a z(w2n op) /\u=set_locals(locals a)z) ->
forall ev rec,Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
YdG a bs pl rows n bo arr tx log builder msg fence first /\
Ycx bs tx msg fence first x ev /\
Yj a ev 168=Yj a msg 152 /\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached Yz a(Ye1 d)e ->
Yl e=Yl a ->Yf5A a d e.

Lemma Yk5f start lower:mapped start ->Yg3r start lower ->Yg3u start lower.
Proof.
intros M S100 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
destruct(S100 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G & T).
split;[|exact T].
intros en V w s R Warm.
destruct(G en V w R)as(child & Ready).
exact(YbA5 a w s child(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ V R))Ready Warm).
Qed.
End Qys.

Module Q7d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QbL QZi QaE6 QeD Qb9 Qkg QY QT Qke QaY6 Qbcr QbPy QacO Qan QaK QZ QbF Qap QaE Qhk QvG QQ QbZ Qa6 Qab QFb Q3P QXQ Q8P Qai QJ Qac Qaa QN QG Qa7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Import QU QTN Qiu QbzG Qa5R QhC QajZ QmD.
Import Qa3i QQC Q2R QdY Qvz Qbo Qad Qag.
Definition YIz(a h:S)ev bs tx msg fence first:=exists pl rows n bo arr log builder sp,
YG ev /\YD h ev /\Ybd h /\
YdG h bs pl rows n bo arr tx log builder msg fence first /\
Ycx bs tx msg fence first h ev /\
w2n YF<=w2n bs /\Yah bs tx /\
FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\w2n sp<=w2n ev /\
Yj h ev 168=Yj h msg 152 /\
Ybu h bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).

Theorem Ycph input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a Yby h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped h ->YIz a h ev bs tx msg fence first ->reached Yby h Ygs w ->
YamA w ev /\
(forall ca,Ya h(strlit "contract_address")ca ->Yb4 h bs tx msg fence first ca ->
Yjr h msg 152 ->Ya3q a w ev).
Proof.
intros Decl start U P Site Rd DRun Cut M
(pl & rows & n & bo & arr & log & builder & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & LoSp & Le & Link & Tables & J)Rw.
destruct(warming_origin h w M Rw)as(x & p & ls & rt & rv & z & Path & Enter & Body & Frame & LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(YasS h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(Yaqx h x ev Fr Clear)as Outer.
destruct(YAN h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
destruct Outer as(D & B & Keys & Writes).
pose proof(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Yk7 bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
assert(Phase:YFw true x tx addr).
{ destruct(YvE bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfL x bs tx addr(proj2(proj2 Ix))(YazL x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }

set(c:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Rd Child)as Hit.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(Yfh x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:Ycv bs tx msg fence first c addr).
{ refine(Yk7 bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(Ya1 x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
destruct(YafC input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move & Post & Cells & Linked).
pose proof(Yfh z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yj w ev 168=Yj w msg 152).
{ split;[exact(YbW8 w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:Yjr w msg 152).
{ apply(Y2w z w msg Frame);apply Linked;apply(Y2w x c msg eq_refl).
refine(YbA0 h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(Ysn c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YD x ev);unfold YD;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yazk YbA7 warming_closed Yby warming_spine h w Ygs(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(YaiX(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Yb2 z w bs tx msg fence first ca(Ya1 z w _ _ _ _ _ Frame)
(Yb2 c z bs tx msg fence first ca Move
(Yb2 x c bs tx msg fence first ca(Ya1 x c _ _ _ _ _ eq_refl)
(YQl h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+ rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YJO c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
+ split;[exact LoSp|]. split;[|split;[|split;[|exact J]]].
* unfold Ya;rewrite LocalSender;exact KeyAt.
* refine(Yk7 bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya1 z w _ _ _ _ _ Frame X(Move X R)).
* assert(F:table_heap_frame h c hp hp).
{ constructor;[exact Ptr| |exact Align|split;[apply N.le_refl|exact Hi]| | |exact D|exact B|].
- change(Yo x hp);unfold Yo;rewrite(proj1 Clear);exact Ptr.
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))(proj1 Clear)).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))(proj1 Clear)).
- intros arg Range;apply Writes;left;lia. }
destruct Tables as(Rm & Reads & Fields & Links).
pose proof(YrL h c bs pl rows n bo arr tx log builder msg fence first hp hp Rm Reads Fields Links F)as Tc.
refine(Yeb z w _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)_).
destruct Kc as[Sep|Contract].
-- exact(YbIg input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Tc Addr Sep Floor Body ltac:(lia)).
-- exact(proj1(YXk input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Tc Addr Contract Floor Body ltac:(lia))). }
change(Yj(Yl w)ev 168=Yj(Yl w)msg 152);rewrite Frame.
change(Yj z ev 168=Yj z msg 152);rewrite(Cells 152 ltac:(lia)).
change(Yj z ev 168=Yj x msg 152).
assert(MsgX:Yj x msg 152=Yj h msg 152).
{ unfold Yj;apply Writes;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite MsgX,<-Link.
destruct Clear as(G & _ & _ & Keep).
transitivity(Yj x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo & Roof & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
exact(YHS input ctxt s0 k c z rv(ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- unfold Yj;apply Keep;intros i In E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;cbn in In;lia.
Qed.
End Q7d.

Module QbPA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QLy QT QaRj Qke Qb4y QU QhC Qaxv Qcwc QkW QakI QY Qac Qamg QbY4 QbTU Qbbd QaKl Qan QaK Qap QbY QUu QpV QQ Qa6 QXQ Qai QJ Qbv Qag Qaa QN QG Qv7.
Import Qa5R.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Q7d Qeu Qng QaT Qhk.
Lemma YcSm input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->w2n YF<=w2n bs ->Yah bs tx ->
YbY e Yc3 Yc2 YF ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall en,reached(Ye1 d)e Yby en ->YbT en tx /\
forall spec,List.In spec tx_rows ->YfH en tx spec) ->
YdX(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\
forall en,reached(Ye1 d)e Yby en ->YdWi en /\
(Yj e ev 168=Yj e msg 152 ->YIz a en ev bs tx msg fence first) /\
YbAZ e en msg /\
exists ca,Ya en(strlit "contract_address")ca /\Yb4 en bs tx msg fence first ca.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Journal Fields.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
split.
- refine(YePM start e ev rec d C Root M Fr Gap Scratch _).
intros -> site args Here.
refine(Ya7U input ctxt s0 k lower a u e e ev rec YiY(Yh guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt At Enter.
destruct Seed as(I & (Idx & Target) & _).
exact(Yaje start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap I Idx Target At Here Enter).
- intros en At.
destruct(YVX d e en(proj1 M)At)as(pre & Run & Frame).
assert(Scan:forall early prior,evaluate(creation_cut early d,e)=(None,prior) ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder prior).
{ intros early prior RunCut.
refine(Ye6h e ev rec bs pl rows n bo arr tx log msg fence first builder start d early
C Root M Floor Fr Gap Scratch _ e None prior(reached_root _ _)Seed RunCut Logic.I).
intros -> site args Here.
exact(Yek6 input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder
site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here). }
pose proof(Scan false pre Run)as Post.
destruct Post as(I & Live & Slot & Msg & Links).
pose proof(rjbL_data e pre en ev rec(f_equal(@Yx HostMemory.HostMemory)Frame)I)as J.
destruct(proj1(proj1(proj1 J)))as(Ev & _ & Emp & _).
pose proof(Yc8T ev bs pl rows n bo arr tx log msg fence first builder pre en Frame Live)as Final.
split.
+ exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;exact(conj Fr(conj Ev(conj Emp Final))).
+ split.
2:{ split;[exact(fun H=>Y2w pre en msg Frame(Links H))|]. refine(Yeah e en d bs pl rows n bo arr tx log builder msg fence first M Scratch At Floor _).
intros early prior Exec;exact(proj1(proj1(proj1(proj2(Scan early prior Exec))))). }
intros Link.
destruct(YeK en ev rec(proj1(proj1 J)))as(sp & Sp & LoSp & Hi).
exists pl,rows,n,bo,arr,log,builder,sp.
refine(conj Fr(conj Ev(conj Emp(conj(proj1 Final)(conj(proj2 Final)(conj Floor(conj Order(conj Sp(conj LoSp(conj _ _))))))))));[lia|].
split.
2:{ destruct(Fields en At)as(F & L).
exact(conj(conj(proj1(proj1 Final))(conj(proj2(proj2(proj1 Final)))(conj F L)))Journal). }
change(Yj(Yl en)ev 168=Yj(Yl en)msg 152);rewrite Frame.
exact(eq_trans Slot(eq_trans Link(eq_sym Msg))).
Qed.
End QbPA.

Module Qcwg.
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
Import alist.
Import extra.
Import Qa61 QLy QcuQ QPl QbjO Qbdw Qaxv QHj Qxl QY QT Qclc Qbiy QbuE QbTU Qc6k Qkb Qan Qap QbY QUu QpV QxX QQ Qer Qab QFb Qao QJ Qbv Qag QN QZ Qqa Qc6l QG Qad Qae.
Import Qa5R.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaKl Qc6t Qbdu QdY QdO Qvz Qbo Q8P.
Section Scan.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).

Definition YaWc builder(x:S):=rjbL e ev rec x /\(YbPD ev bs pl rows n bo arr tx log msg fence first builder x /\
Yj x ev 168=Yj e ev 168 /\Yj x msg 152=Yj e msg 152 /\YbAZ e x msg) /\
Ybu x bs pl rows n bo arr tx log builder msg fence first.
Lemma YdAd builder(x z:S):
YaWc builder x ->rjbL e ev rec z ->creation_cells x z ev ->Yj z ev 168=Yj x ev 168 ->YaWc builder z.
Proof.
intros(Ix & L & R & Reads & Fields & Links)Iz C W.
pose proof(YcKZ e ev rec bs pl rows n bo arr tx log msg fence first builder x z(conj Ix L)Iz C W)as Post.
refine(conj Iz(conj(proj2 Post)_)).
pose proof R as(hp & old & fresh & warm & Ptr & Align & Lim & _).
destruct C as((D & B & G & Keep) & _).
refine(YrL x z bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr| |exact Align|lia| | |exact D|exact B|].
- unfold Yo;rewrite G by(unfold Ylu;cbn[List.map List.In];tauto);exact Ptr.
- apply G;unfold Ylu;cbn[List.map List.In];tauto.
- apply G;unfold Ylu;cbn[List.map List.In];tauto.
- intros a Lo;apply Keep;left;change(w2n hp<=scratchStart)in Lim;lia.
Qed.
Lemma Yjah builder second early:
mapped e ->YbY e Yc3 Yc2 YF ->w2n YF<=w2n bs ->YG ev ->w2n rec+104<=w2n ev ->
Y1H(creation_cut early second)e(YaWc builder).
Proof.
intros M Layout Floor Fe Gap.
apply Yasn;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yaa hp size)).
{ destruct(proj1 I)as(_ & _ & h0 & fp & sp & (Hp & _) & _ & Top & _).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yaa hp size)).
{ destruct I as(Ix & (Live & A & B0 & Link) & R & Reads & Fields & Links).
assert(Window:window_output x z hp(Yaa hp size)bs(n2w scratchStart)).
{ destruct Out as[Old New Al Span Glob Dom Byte Keep High].
constructor;try assumption.
- intros name In;apply Glob;unfold YcdO in In;cbn[List.map List.In]in In.
repeat destruct In as[<-|In];try discriminate;contradiction.
- intros q Lo End;apply Keep;lia.
}
destruct(YhpA x z bs pl rows n bo arr tx log builder msg fence first hp _ _ R Window Fields Links)as(Tf & Tl).
pose proof(YdWd ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)as Final.
refine(conj(YbZy x z e ev rec hp _ Fe Gap Out Ix)
(conj(conj Final _) (conj(proj1(proj1 Final))(conj(proj2(proj2(proj1 Final)))(conj Tf Tl))))).
destruct(proj1(proj1 Live))as(h & old & fresh & warm & H & _ & _ & BT & TF & FM & Top & Fit & _).
pose proof(Yc7 x hp h P H)as ->.
refine(conj(eq_trans _ A)(conj(eq_trans _ B0)_)).
3:{ intros Init.
pose proof(YdWd ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)as Post.
refine(YbA0 x z bs pl rows n bo arr tx log builder msg fence first hp(proj1(proj1 Live))(proj1(proj1 Post))P
(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_(Link Init)).
intros q L U;apply(fresh_low _ _ _ _ Out);lia. }
all: unfold Yj.
- apply(fresh_high _ _ _ _ Out);destruct Fe as(L & Roof & _).
change(w2n ev+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);exact(N.le_trans _ _ _ L(N.le_add_r _ _)).
- apply(fresh_low _ _ _ _ Out);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YaUu e en second _ M Layout(YaNn early second e en f args Visit))as ScratchE.
destruct(YaLU en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind & Dest).
set(entry:=set_locals ls(dec_clock en))in *.
refine(YaSR x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo entry(Yaa hp size)).
{ change(Yo en(Yaa hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> & _ & ->)|(-> & [(_ & ->)|(_ & ->)])].
- refine(YaRu entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Ya3l entry z hp(Yaa hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yaa;apply aligned_align)Room Cap Dest Run).
- exact(Ya3k entry z hp(Yaa hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yaa;apply aligned_align)Room Cap Dest Run).
Qed.
Theorem Yf9M builder(start:S) (second early:bool):
panSem.code start=Yi ->
reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->
w2n YF<=w2n bs ->YG ev ->w2n rec+104<=w2n ev ->
YbY e Yc3 Yc2 YF ->
(second=false ->forall site args,YJ site(strlit "get_account")args ->
YcC(creation_prefix second)e(YaWc builder)site(strlit "get_account")args) ->
YdX(creation_cut early second)e(YaWc builder)(creation_cut early second).
Proof.
intros Cs Root M Floor Fe Gap Layout Writers.
pose proof(Yjah builder second early M Layout Floor Fe Gap)as Pair.
set(o:=e).
set(Q:=YaWc builder).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E D B I;apply(YdAd builder x z I);[exact(rjbL_data o x z ev rec E(proj1 I))|split;[exact(YQL x z ev E D B)|unfold Yj;now rewrite(f_equal fst E:memory z=memory x)]|unfold Yj;now rewrite(f_equal fst E:memory z=memory x)]).

assert(CheckCut:Yj7(sender_pair second 2)(effect_function(YbPB second)5)(creation_cut early second)=true)
by(destruct early,second;vm_compute;reflexivity).
enough(Scan:forall depth q,Yj7(sender_pair second depth)(effect_function(YbPB second)5)q=true ->
YdX(creation_cut early second)e Q q)by exact(Scan _ _ CheckCut).
intros depth;induction depth using lt_wf_ind.
intros stmt Check.
refine(Yzp(creation_cut early second)e Q T _(Yoq _ _ Q T(YbPB second)_ M 5)M(sender_pair second depth)_ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix & Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
apply orb_true_iff in B as[B|Ga].
2:{ apply andb_true_iff in Ga as[Off Name];apply Bool.negb_true_iff in Off;apply bool_decide_spec in Name;subst f.
destruct(YdV8 e early second site x _ _ At Here)as(w & V & Hw).
exact(Writers Off w args Hw x p ls rt r0 z V(conj Ix Len)Enter Body Fl). }
apply orb_true_iff in B as[B|Ex].
2:{ apply bool_decide_spec in Ex;subst f.
destruct(YdV8 e early second site x _ _ At Here)as(orig & Ro & Co).
destruct(YgN YiY _ _ _ _ _ _ _ _ Root Ro Co)as(w & V & Hw).
refine(YdAd builder x z(conj Ix Len) (YEE start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)_ _).
2:exact(proj2(YfVN start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)).
exact(YcPQ start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl). }
unfold Ya5b in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+ exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(YjI _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
refine(YdAd builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
* exact(creation_charge ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
* exact(proj2(Yhou ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
+ apply bool_decide_spec in Pop;subst f.
pose proof(YjI _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
refine(YdAd builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
* exact(creation_pop ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
* exact(proj2(Yhov ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
- intros q Sp.
destruct(Yg4h _ _ _ Sp)as(fuel & k & size & f & args & tail & E & -> & Fill & Next).
exact(Pair k size f args tail Fill T(H fuel ltac:(lia)tail Next)).
Qed.
End Scan.
End Qcwg.

Module QcLj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QLy QeD QY QT QaRj QaY6 QbTU QbuD QaKl Qm7 Qan QaK QZ Qap QUu QpV QsK QQ Qa6 Qab QXQ Qai Qao QJ Qbv Qaa QN QkW QG Qam.
Import Qa5R.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qb4y Qcwg QdY Q2R QQC.
Lemma Yi9W input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Yh guestFn_op_create)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->w2n YF<=w2n bs ->Yah bs tx ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
YJ site(strlit "get_account")args ->
YcC(creation_prefix false)e(YaWc e ev rec bs pl rows n bo arr tx log msg fence first builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Seed Here x p ls rt r z At(Ix & Live & Tables)Enter Body Fl.
pose proof(Yek6 input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args
D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here x p ls rt r z At(conj Ix Live)Enter Body Fl)as(Iz & Post).
refine(conj Iz(conj Post _)).
destruct Seed as(Ie & (Idx & Target) & _).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YrB a u e x z YiY(Yh guestFn_op_create)site _ args p ls rt r lower
Rd DRun Low At Here Enter Body)as(Time & Rp).
destruct(Ya3s start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap Ie Idx Target At Here Enter)as(key & Addr & Key & Phase).
destruct Enter as(vs & _ & L & _);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Yos(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yeb x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)as Tc.
destruct Key as[Sep|Created].
- exact(YbIg input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv
D Into U P Tc Addr Sep Floor Body Time).
- exact(proj1(YXk input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv
D Into U P Tc Addr Created Floor Body Time)).
Qed.
End QcLj.

Module QbPB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QLy QT QaRj Qke Qb4y QU QhC Qaxv Qcwc QkW QakI QY Qac Qamg QbY4 QbTU Qbbd QaKl Qan QaK Qap QbY QUu QpV QQ Qa6 QXQ Qai QJ Qbv Qag Qaa QN QG Qv7.
Import Qa5R.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Q7d Qeu Qng QaT Qhk.
Import Qcwg QcLj QdY.
Lemma YcSk input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->w2n YF<=w2n bs ->Yah bs tx ->
YbY e Yc3 Yc2 YF ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
YbT e tx ->
(forall spec,List.In spec tx_rows ->YfH e tx spec) ->
forall en,reached(Ye1 d)e Yby en ->YbT en tx /\
forall spec,List.In spec tx_rows ->YfH en tx spec.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Fields Links en At.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
destruct(YVX d e en(proj1 M)At)as(pre & Run & Frame).
pose proof(proj1(proj2 Seed))as(Ix & _).
assert(Initial:YaWc e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj(proj1 Seed)(conj(proj2 Seed)(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))). }
assert(Post:YaWc e ev rec bs pl rows n bo arr tx log msg fence first builder pre).
{ refine(Yf9M e ev rec bs pl rows n bo arr tx log msg fence first builder start d false
C Root M Floor Fr Gap Scratch _ e None pre(reached_root _ _)Initial Run Logic.I).
intros -> site args Here.
exact(Yi9W input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder
site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here). }
exact(proj2(proj2(Yeb pre en bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)(proj2(proj2 Post))))).
Qed.
End QbPB.

Module Qa9X.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QbL Qkh QaKI QUL QhC QzY QRK QeD Qb9 QeH QT QU Qke QU1 Qbr5 Qa9W QbDL QaX5 QbY5 QbAf Qarq QaK QvG QQ QbZ Qbp Qab Qai QJ Qaa QN QdY QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Local Opaque evaluate Yi dispatcher guestAst.

Import extra.

Import ListNotations.

Lemma YenH input ctxt s0 k lower(d s z:S)b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->Yaaa d s ->
QJ.entry_call s(strlit "account_deployable")QUL.Ynr b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->
exists child,YbcW(set_var(strlit "deployable")val(set_locals(locals s)z))child.
Proof.
intros D start U P At M(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & ev & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key & I & J) (vs & Args & Look & _)Run Time Jz.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
pose proof(Ya1 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yck1 input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yb2 s en bs tx msg fence first ca Enter Created)
(Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az & Post & Move).
pose proof(YenJ input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yb2 s en bs tx msg fence first ca Enter Created)
(Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yeb s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I))as Iz.
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
assert(MoveQ:Qkh.YeG s q bs tx msg fence first).
{ intros X R;destruct(Move X(Enter X R))as(Y & Ry & Keep).
exists Y;exact(conj(Ya1 z q _ _ _ _ _ eq_refl Y Ry)Keep). }
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender.
refine(conj Fr(conj Az(conj(Yeb z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj(eq_trans Jz J)(conj Floor(conj _(YQl s q bs tx msg fence first ca MoveQ Created))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- exact(Yk7 bs tx msg fence first s q sender MoveQ Key).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.

Theorem YdHV input ctxt s0 k lower(a u en t:S)branch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped en ->reached Yby en branch t ->(branch=gc_col \/branch=YcN) ->
(forall w s,reached Yby en Ygs w ->evaluate(Ys4,w)=(None,s) ->Yaaa a s) ->
exists child,YbcW t child.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yb4o en t branch(proj1 M)At Arms)as(w & Enter & Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite Y9y,Yae2 in E,Path.
destruct(Qarq.path_seq _ _ _ _ _ _ Path eq_refl)as(s & Warm & Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YP _ _ _ _ Warm Mw)as Ms.
destruct(Yan5 _ _ _ _ _ _ _ Tail)as(b & ls & rt & v & z & Call & Body & Sh & Ty & Rest).
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(Ydhy input ctxt s0 k lower a s z b ls rt v D U P
(Yn _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in *.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YP _ _ _ _ Body Ms).
pose proof Post as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender & ev & sp &
_ & _ & _ & _ & _ & _ & Active & _).
destruct(Yctm ev q t Mq Active Rest)as(x & Reach & Gas & Names & PathX).
pose proof(Ydxm a q x ev Post Active Gas Names)as X.
unfold YFg in PathX,Reach.
destruct(Yan5 _ _ _ _ _ _ _ PathX)as(p & l & ty & val & last & Inp & Check & Shape & Ty2 & End).
pose proof(Qarq.YTA _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)
(continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(YenH input ctxt s0 k lower a x last p l ty val D U P
(Yn _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)_).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After(proj1 journal_globals_fixed)).
Qed.
End Qa9X.

Module Qcb8.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QhC QzY QEr QFO QeD Qb9 QeH QU Qke QU1 QMa QaL0 QKT QUV Qc6s QXR QAZ Qb8 QaK Qaj QQ QbZ Qab Qai QJ Qaa QN QkW QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Theorem Ydof input ctxt s0 k lower(d u s w last:S)ev rec ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz d ->reached Yz d YcN s ->
evaluate(Yz,d)=(None,u) ->lower<=clock u ->
YbcW s ev ->Yaw s ev rec ->
reached YcN s Yhr w ->evaluate(Yhr,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
Yawb w.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Fault.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as M.
destruct(Yljm s w last ex(proj1 M)Sc Fault)as(t & Run).
assert(Flow:Yp7(Some(Exception(strlit "EvmErr")ex)))by(right;now exists ex).
destruct(YcL9 s t ev _ M(proj1(proj1 Stack))Flow Run)as(x & y & Path & Gas & Names & Body).
destruct(Ydod s x ev I Gas Names)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca & sender &
Fr & Act & T & Addr & Key & J & Floor & Ca & New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(YawX x y false sender _ Mx Addr Flow Body)as(en & fin & rv & after & Site & Init & Arg & Nonce & Out & Loc & Next & Tail).
pose proof(Yn _ _ _ _ _ _ Rd(Yn _ _ _ _ _ _ Path Site))as Visit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(Ync x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te & Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Ycv bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yb2 x en _ _ _ _ _ _(Ya1 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(YbIh input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf & Keep).
destruct(Ync fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf
(Yb2 en fin _ _ _ _ _ _ Keep Ke))as(Ta & Ka).
pose proof(Yn _ _ _ _ _ _ Path Next)as Pa.
refine(Yljn s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender ex
M Sc Pa Tail Fr Stack _ Ta _ Floor _ _ Ka).
- destruct(YeK s ev rec Stack)as(sp & Sp & _).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin),
(YaPF en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root(Yn _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit(proj1 journal_globals_fixed));exact Je.
- unfold Ya;rewrite Loc;exact Ca.
- unfold Ya;rewrite Loc;exact Addr.
Qed.
End Qcb8.

Module Qxs.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QaL0 Qamf.
Import QiD QapH Qfm Qkm BBCall Qhq BBCopy QvT QsN Qku QeD Qa5Q Qb2 QdA QwD QY Qke QbnT QbKK Qa5R Qbp0 QbAf QbDK QbTZ QbuF Qbxq Qbbd QajZ QakI QacO Qkq Qau Qb8 Qan QaK Qdi Qa1 Qbj Qap Qca Qak Qaj QaN Qc6 QuH Qhk QaB0 QZr QawO Qaup QbY QeP QvG QpV QbE QcB Qa5 QQ QaQ QiT QkF Qab Qai QaH Qkx Qe6 Qfg Qeo QJ Qac Qag Qxd Qi1 QcY Qaa QN QYT Qxj QaCP Qx5 Qy9 QG Qay QwP QnM Qms QFJ QxO QxA Qv4 Qv7 Qbp1 Qa15 Qb4A Qayz.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import Qys QbPA Q7d Qa3i Qeu Qng QaT Qks QAZ QcL QbQ QaE.
Import QbPB QdY.
Import QaX5 QUL Qa9X Qcb8 Qbp0 Qke.
Definition Yg3s(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
~(exists z,Y3J a z(w2n op) /\u=set_locals(locals a)z) ->
forall ev rec,Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
YdG a bs pl rows n bo arr tx log builder msg fence first /\
Ycx bs tx msg fence first x ev /\
Yj a ev 168=Yj a msg 152 /\
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) /\
YbT a tx /\
(forall spec,List.In spec tx_rows ->YfH a tx spec).

Lemma Yk5n input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->Yg3s start lower ->Yg3r start lower.
Proof.
intros D start M U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.

destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Journal & Fields & Links).
pose proof(proj1 Ix)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(YPj input ctxt s0 k a D Site)as(block & B & Floor).
fold a in Bs;rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaH _ _ _ _(Ycf head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & RootWarm & Fin & Oth & _).
pose proof(YIg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(YaUl a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(Yqp bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(Yn _ _ _ _ _ _ Site Handler)as Root.
pose proof(YlZ start x Ycc lower M Base U P eq_refl
(Yn _ _ _ _ _ _ At(Ycf head x Past))Tx)as Arena.
assert(Pb:Yab a ev).
{ destruct Bx as(child & r & tail & root & stack & Stack & _ & _ & _ & _ & Placed & _).
pose proof(proj1(proj1 Stack))as Ev;pose proof(proj1(proj1 Ex))as Act.
change(YD x ev)in Act;unfold YD in Act,Ev;rewrite Act in Ev;injection Ev as <-;exact Placed. }
assert(ScratchE:YbY e Yc3 Yc2 YF).
{ unfold YbY;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yeb a e bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx Ea)(f_equal memaddrs Ea)(f_equal be Ea)
(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
pose proof(YcSk input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfh a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfS bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(YcSm input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfh a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfS bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix & Sender).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Ready:forall en,reached(Ye1 d)e Yby en ->
forall w,reached Yby en Ygs w ->Ya3q a w ev).
{ intros en AtG w Rw.
destruct(Sender en AtG)as(Src & Warm & Transport & ca & Arg & Owned).
destruct(Ycph input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site
(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(_ & Make).
exact(Make ca Arg Owned(Transport(Y2w a e msg Ea Init))). }
split;[intros en V w R;exists ev;exact(Ready en V w R)|].
intros h V w last ex(child & r & Stack)Sc Fault.
destruct(YaVP d e h(proj1 Me)V)as(en & AtG & Hit).
assert(Warm:forall b s,reached Yby en Ygs b ->evaluate(Ys4,b)=(None,s) ->Yaaa a s).
{ intros b s R RunW;exact(YbA5 a b s ev(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ AtG R))
(Ready en AtG b R)RunW). }
destruct(YdHV input ctxt s0 k lower a u en h YcN D U P Site
(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG)Hit(or_intror eq_refl)Warm)
as(actual & Contract).
pose proof Contract as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Active & _).
pose proof(proj1(proj1 Stack))as Ev;unfold YD in Active,Ev;rewrite Active in Ev;injection Ev as <-.
exact(Ydof input ctxt s0 k lower a u h w last actual r ex D U P Site
(Yn _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault).
Qed.
End Qxs.

Module Qmp.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QaL0 Qamf.
Import QiD QapH Qfm Qkm BBCall Qhq BBCopy QvT QsN Qku QeD Qa5Q Qb2 QdA QwD QY Qke QbnT QbKK Qa5R Qbp0 QbAf QbDK QbTZ QbuF Qbxq Qbbd QajZ QakI QacO Qkq Qau Qb8 Qan QaK Qdi Qa1 Qbj Qap Qca Qak Qaj QaN Qc6 QuH Qhk QaB0 QZr QawO Qaup QbY QeP QvG QpV QbE QcB Qa5 QQ QaQ QiT QkF Qab Qai QaH Qkx Qe6 Qfg Qeo QJ Qac Qag Qxd Qi1 QcY Qaa QN QYT Qxj QaCP Qx5 Qy9 QG Qay QwP QnM Qms QFJ QxO QxA Qv4 Qv7 Qbp1 Qa15 Qb4A Qayz.
Import QbeY Qb4B QbPz Qxs Qyw Qyx Qyz Qys.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import Qys QbPA Q7d Qa3i Qeu Qng QaT Qks QAZ QcL QbQ QaE.
Import QbPB QdY.
Import QaX5 QUL Qa9X Qcb8 Qbp0 Qke.
Definition YhAl(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
YdG a bs pl rows n bo arr tx log builder msg fence first /\
Ycx bs tx msg fence first x ev /\
Yj a ev 168=Yj a msg 152 /\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached Yz a(Ye1 d)e ->
Yl e=Yl a ->Yf5B d e.

Definition Yfph(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
YdG a bs pl rows n bo arr tx log builder msg fence first /\
Ycx bs tx msg fence first x ev /\
Yj a ev 168=Yj a msg 152 /\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached Yz a(Ye1 d)e ->
Yl e=Yl a ->Yf5C d e.

Lemma Yfpp start lower:mapped start ->Yfph start lower ->YhAl start lower.
Proof.
intros M S98 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
destruct(S98 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G & T);split.
- intros en V s Hit.
exact(Ycpr s true(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ V Hit))(G en V s Hit)).
- intros h V;destruct(T h V)as(I & Rest).
exact(conj(Ycpr h false(path_mapped _ _ _ _ Me V)I)Rest).
Qed.

Definition Yfpi(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
YdG a bs pl rows n bo arr tx log builder msg fence first /\
Ycx bs tx msg fence first x ev /\
Yj a ev 168=Yj a msg 152 /\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached Yz a(Ye1 d)e ->
Yl e=Yl a ->Yf5D a d e.

Lemma Yfpq input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yfpi start lower ->Yfph start lower.
Proof.
intros D start M U P S99 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
destruct(S99 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G & T).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Get:forall en branch t,reached(Ye1 d)e Yby en ->
reached Yby en branch t ->(branch=gc_col \/branch=YcN) ->YbIj t).
{ intros en branch t V R Arms.
exact(YeLF input ctxt s0 k lower a u en t branch D U P Site
(Yn _ _ _ _ _ _ Handler V)Body Low(path_mapped _ _ _ _ Me V)R Arms(G en V)). }
split.
- intros en V s Hit;exact(Get en _ _ V Hit(or_introl eq_refl)).
- intros h V;split;[|exact(T h V)].
destruct(YaVP d e h(proj1 Me)V)as(en & AtG & Hit).
exact(Get en _ _ AtG Hit(or_intror eq_refl)).
Qed.

Definition Yd92(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
YdG a bs pl rows n bo arr tx log builder msg fence first /\
Ycx bs tx msg fence first x ev /\
Yj a ev 168=Yj a msg 152 /\
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached Yz a(Ye1 d)e ->
Yl e=Yl a ->Yf5A a d e /\
forall h,reached(Ye1 d)e YcN h ->tail_active h ->
forall w last v,reached YcN h Yhr w ->evaluate(YcN,h)=(Some(panSem.Return v),last) ->YbJ2 h w.

Lemma Yfpo start lower:mapped start ->Yd92 start lower ->Yfpi start lower.
Proof.
intros M S100 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
destruct(S100 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as((G & T) & _).
split;[|exact T].
intros en V w s R Warm.
destruct(G en V w R)as(child & Ready).
exact(YbA5 a w s child(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ V R))Ready Warm).
Qed.

Definition YzN(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
YdG a bs pl rows n bo arr tx log builder msg fence first /\
Ycx bs tx msg fence first x ev /\
Yj a ev 168=Yj a msg 152 /\
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) /\
YbT a tx /\
(forall spec,List.In spec tx_rows ->YfH a tx spec).

Lemma YhAr input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->YzN start lower ->Yd92 start lower.
Proof.
intros D start M U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.

destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Journal & Fields & Links).
pose proof(proj1 Ix)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(YPj input ctxt s0 k a D Site)as(block & B & Floor).
fold a in Bs;rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaH _ _ _ _(Ycf head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & RootWarm & Fin & Oth & _).
pose proof(YIg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(YaUl a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(Yqp bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(Yn _ _ _ _ _ _ Site Handler)as Root.
pose proof(YlZ start x Ycc lower M Base U P eq_refl
(Yn _ _ _ _ _ _ At(Ycf head x Past))Tx)as Arena.
assert(Pb:Yab a ev).
{ destruct Bx as(child & r & tail & root & stack & Stack & _ & _ & _ & _ & Placed & _).
pose proof(proj1(proj1 Stack))as Ev;pose proof(proj1(proj1 Ex))as Act.
change(YD x ev)in Act;unfold YD in Act,Ev;rewrite Act in Ev;injection Ev as <-;exact Placed. }
assert(ScratchE:YbY e Yc3 Yc2 YF).
{ unfold YbY;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yeb a e bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx Ea)(f_equal memaddrs Ea)(f_equal be Ea)
(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
pose proof(YcSk input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfh a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfS bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(YcSm input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfh a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfS bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix & Sender).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Ready:forall en,reached(Ye1 d)e Yby en ->
forall w,reached Yby en Ygs w ->Ya3q a w ev).
{ intros en AtG w Rw.
destruct(Sender en AtG)as(Src & Warm & Transport & ca & Arg & Owned).
destruct(Ycph input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site
(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(_ & Make).
exact(Make ca Arg Owned(Transport(Y2w a e msg Ea Init))). }
assert(Both:forall h,reached(Ye1 d)e YcN h ->tail_active h ->
forall w last v(failed:bool),reached YcN h Yhr w ->
(if failed then evaluate(Yhr,w)=(Some(Exception(strlit "EvmErr")v),last)else
evaluate(YcN,h)=(Some(panSem.Return v),last)) ->if failed then Yawb w else YbJ2 h w).
{ intros h V(child & r & Stack)w last ex failed Sc Fault.
destruct(YaVP d e h(proj1 Me)V)as(en & AtG & Hit).
assert(Warm:forall b s,reached Yby en Ygs b ->evaluate(Ys4,b)=(None,s) ->Yaaa a s).
{ intros b s R RunW;exact(YbA5 a b s ev(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ AtG R))
(Ready en AtG b R)RunW). }
destruct(YdHV input ctxt s0 k lower a u en h YcN D U P Site
(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG)Hit(or_intror eq_refl)Warm)
as(actual & Contract).
pose proof Contract as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Active & _).
pose proof(proj1(proj1 Stack))as Ev;unfold YD in Active,Ev;rewrite Active in Ev;injection Ev as <-.
destruct failed.
- exact(Ydof input ctxt s0 k lower a u h w last actual r ex D U P Site
(Yn _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault).
- exact(YgsA input ctxt s0 k lower a u h w last actual r ex D U P Site
(Yn _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault). }
split.
- split;[intros en V w R;exists ev;exact(Ready en V w R)|].
intros h V w last ex Act Sc Fault;exact(Both h V Act w last ex true Sc Fault).
- intros h V Act w last v Sc Done;exact(Both h V Act w last v false Sc Done).
Qed.


Lemma YjN5 start lower:YzN start lower ->Yg3s start lower.
Proof.
intros All head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop _.
exact(All head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop).
Qed.
End Qmp.

Module Qcb9.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.



Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.

Import SourceAllocation.

Import BBCall QvT QsN QLy QoH QT QU QabB Qc6q QaTM Qjf Qb8 QaK Qap Qgx QbQ Qaj Qj9 Qsb QpV QQ Qbp Qab QJ Qbv Qac Qag QiU Qaa QN QG Qet Qv7 Qaw.
Import QaaD.
Import QbuF Qke.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Definition YbM5 {F}(s z:state 64 F)ev rec op:=
exists h value t u last,
reached Yz s(Yh(Yaz op))h /\
Yl h=Yl s /\
evaluate(Yh(Yaz op),h)=(Some(panSem.Return value),t) /\
Yl z=Yl t /\reached(Yh(Yaz op))h YcN u /\
qbb s ev rec u /\
evaluate(YcN,u)=(Some(panSem.Return(ValWord(n2w 1))),last) /\Yl t=Yl last.

Theorem YgL6 {F}(start s t:state 64 F)ev rec:
panSem.code start=Yi ->reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 240)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yab s ev ->Y7 s ->
(forall e,reached Yz s(Yh guestFn_op_create)e ->reached QG.entry_call start(Yh guestFn_op_create)e ->Yl e=Yl(YaY s(n2w 240)) ->
pair_ready false e ev rec) ->
evaluate(Yz,s)=(None,t) ->
(Ydo s t ev rec /\Yab t ev) \/(exists z,YbM5 s z ev rec 240 /\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yis Yz s s t(n2w 240)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 240))(strlit "op")(n2w 240)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 240))=Yi)by exact(proj1 M).
assert(Op:240=240 \/240=245)by(left;reflexivity).
apply(YavM s t ev rec(n2w 240)(fun z=>YbM5 s z ev rec 240)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaY s(n2w 240)) ->
Yx h=Yx s /\mapped h /\Yaw h ev rec /\Yab h ev /\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yei s h ev rec MGh Sx)|split;[exact(Yej s h ev MGh Bf)|]]]].
unfold Y7,YaL in *;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yl z=Yl t' ->qbb h ev rec t' ->
Ydo s z ev rec /\Yik z ev rec).
{ intros h t' MGh HEnd(Bw & Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(Yei t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yej t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(Yajb _ s _ z 240 rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
change(Yaz 240)with guestFn_op_create in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(WW h AtH AtG En)as(Prefix & WG & CX).
destruct(YfIX start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2 & last2 & At2 & Q2 & Rest & SF2)].
+ left;exact(Done h t' MGh HEnd Q).
+ right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact AtH|split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[|exact(conj Rest SF2)]]]]]].
destruct Q2 as((St & Obs) & Buf);split;[split;[exact St|]|exact Buf].
intros a A;rewrite(Obs a A),(f_equal fst MGh:memory h=memory s);reflexivity.
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(Yaja _ s _ z 240 exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
change(Yaz 240)with guestFn_op_create in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(WW h AtH AtG En)as(Prefix & WG & CX).
left;exact(Done h t' MGh HEnd(YfI0 start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.

Theorem YgL7 {F}(start s t:state 64 F)ev rec:
panSem.code start=Yi ->reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 245)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yab s ev ->Y7 s ->
(forall e,reached Yz s(Yh guestFn_op_create2)e ->reached QG.entry_call start(Yh guestFn_op_create2)e ->Yl e=Yl(YaY s(n2w 245)) ->
pair_ready true e ev rec) ->
evaluate(Yz,s)=(None,t) ->
(Ydo s t ev rec /\Yab t ev) \/(exists z,YbM5 s z ev rec 245 /\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yis Yz s s t(n2w 245)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 245))(strlit "op")(n2w 245)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 245))=Yi)by exact(proj1 M).
assert(Op:245=240 \/245=245)by(right;reflexivity).
apply(YavM s t ev rec(n2w 245)(fun z=>YbM5 s z ev rec 245)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaY s(n2w 245)) ->
Yx h=Yx s /\mapped h /\Yaw h ev rec /\Yab h ev /\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yei s h ev rec MGh Sx)|split;[exact(Yej s h ev MGh Bf)|]]]].
unfold Y7,YaL in *;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yl z=Yl t' ->qbb h ev rec t' ->
Ydo s z ev rec /\Yik z ev rec).
{ intros h t' MGh HEnd(Bw & Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(Yei t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yej t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(Yajb _ s _ z 245 rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
change(Yaz 245)with guestFn_op_create2 in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(WW h AtH AtG En)as(Prefix & WG & CX).
destruct(YfIQ start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2 & last2 & At2 & Q2 & Rest & SF2)].
+ left;exact(Done h t' MGh HEnd Q).
+ right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact AtH|split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[|exact(conj Rest SF2)]]]]]].
destruct Q2 as((St & Obs) & Buf);split;[split;[exact St|]|exact Buf].
intros a A;rewrite(Obs a A),(f_equal fst MGh:memory h=memory s);reflexivity.
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(Yaja _ s _ z 245 exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
change(Yaz 245)with guestFn_op_create2 in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(WW h AtH AtG En)as(Prefix & WG & CX).
left;exact(Done h t' MGh HEnd(YfIS start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.

 
End Qcb9.

Module QuX.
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
Import Qku Qckk Qcbv QavU QasW QdA QT QU QeO QaK Q37 Qap Qcc QaE Qgx QbQ QQ Qbp QaH Qao QJ Qac Q7B QiU QN QEZ Qay QhH Qaw.
Import QCC QaW QY QbZ.
Import Qa8C.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QOF Qku QasW QatA QaGf Qa9P QY Qia Qf7 Qcc QaE QajJ QbS Qt3 Q96 QTj QeX Qbh Qjp.
Import Qa8C Qc3m QG Qai QQ.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.

Import QCC Qkc Qb8 QyZ QZ Qgw.

Import Qaa Qab Qcbu Qbup QcW.
Local Opaque Yi guestAst.

 
Definition YS7(start d s t:S)ev rec tail lower :=
YdV s t ev rec /\YaJa(memory t)ev rec tail=true /\
YauP start d t ev lower /\
exists child fresh kind m,
YD t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) /\
YG child /\w2n fresh+104<=w2n child /\w2n child+280<=w2n rec /\
kind<>n2w 0 /\Yiq t fresh ev rec kind m /\Yab t child.

Theorem Ykky(start s d t:S)lower:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start Yz d ->Yl d=Yl s ->
clock t<=clock(snd(evaluate(Yz,d))) ->clock t<=clock s ->
YbL start s ->
(forall ev rec tail root stack,YaK s ev rec tail ->Yaw s ev rec ->
nested_frames root stack((ev,rec)::tail) ->Yab s ev ->
YS7 start d s t ev rec tail lower) ->
YbL start t.
Proof.
intros M Base U P Cut Site Eq End T Bank Pub.
pose proof Bank as(ev & rec & tail & root & stack & Live & N & Spill & Launch & Banks & Pl & _).
destruct(proj1 Live)as(E & R & _).
assert(C:YaK s ev rec tail)by exact(conj E(conj R Spill)).
destruct(Pub ev rec tail root stack C Live N Pl)
as(Obs & Parked & Sw & child & fresh & kind & m & Et & Ct & Fr & Sep & Below & NZ & Link & Buf).
destruct(YTB start s t root stack ev rec tail N Spill Launch T Obs)as(Sp & La).
destruct(YaJ _ _ _ N)as((_ & Gap & _) & _).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YaP2 s t root stack ev rec tail N);[exact Banks|].
intros a A;apply Obs;split;[now right|];intro Eaddr;rewrite Eaddr,Yq in A by(pose proof(w2n_lt ev);lia);lia. }
assert(Diff:~YD t ev).
{ unfold YD in *;intro A;rewrite Et in A;injection A as <-;lia. }
destruct(Sw Diff fresh Ct)as(Cap & Origin & Ready).
pose proof(Origin t eq_refl End)as New.
refine(YeD5 start s t ev rec tail child fresh Bank _ C Obs Et Ct Buf _).
- exists child,fresh,((ev,rec)::tail),root,(fresh::stack).
refine(conj(YggV start t lower child fresh M Base U P Cut Fr Sep New(Ready child Et))(conj(allocated_child root stack ev rec tail child fresh N Fr Below Sep)
(conj(spill_child t child fresh ev rec kind m _ NZ Link Sp)(conj _ _)))).
+ destruct Link as(_ & Prev & Kind & _).
exact(launch_child start t root fresh rec kind stack Prev Kind NZ New La).
+ cbn[parked_banks];rewrite Parked,Old;reflexivity.
- intros old top A B;right;exists kind,m;split;[exact NZ|split;[exact Link|]].
refine(Yfz8 d t ev fresh lower old top(proj1(path_mapped _ _ _ _ M Site))_ Cap _ B).
+ intros p st args Sub Here Low.
assert(Alc:alloc_site p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Ya11 start st p lower M Base U P Alc(Yn _ _ _ _ _ _ Site Sub)Low).
+ rewrite(f_equal(@globals _ _)Eq:globals d=globals s);exact A.
Qed.
End QuX.

Module QcLk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QXH Qlb Qah Qax QaK QZ Qcu QbO Qct QfC Qf1 Qc8 Qao QJ QaS QaR QN Qj3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Example generic_floor_checked:
YjK[]Yz=true /\YhO Yz=true /\
excludes_site YlV Yl9 Yz=true /\
List.forallb(YaE YbHs writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YiVE {F}(d s:state 64 F)bs tx msg fence first owns(addr:word 64):
code d=Yi ->YZ d bs tx msg fence first owns ->
reached Yz d Ybm s ->
w2n bs<=w2n addr ->YaG(w2n addr+8)(globals d) ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
YaG(w2n addr+8)(globals s).
Proof.
intros Code(hp & old & fresh & warm & Ptr & _ & Max & BT & TF & FM & Top & Fit & Bs & _)Site Above Alloc.
destruct generic_floor_checked as(Marks & Pure & NoInit & Table).
assert(NoReset:forall q y args,reached Yz d q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
split.
- rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)Yz d Ybm s Code ltac:(vm_compute;reflexivity)Site));exact Bs.
- refine(Ym0 Yz d _ Code NoReset YbHs Table Marks Pure _ _ _ Site generic_observer).
exact Alloc.
Qed.
End QcLk.

Module QbuG.
Import QaS.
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
Import alignment.
Import SourceSemantics Parameters.
Import QY QT Qel QaK QZ QbF Qap QaE Qbws QQ Qbga QkT QJ Qag QcLk QbA Qaa QaR QN QG Qj3 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition quiet_path {F}(d s:state 64 F):=exists f h,
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\
reached Yz d(Yh f)h /\ reached(Yh f)h Ybm s.
Definition YeVd {F}(d s t:state 64 F):=forall bs tx msg fence first owns,
YZ d bs tx msg fence first owns ->Yj t msg 32=Yj s msg 32.

Definition quiet_words {F}(d s t:state 64 F):=forall bs tx msg fence first owns,
YZ d bs tx msg fence first owns ->
forall addr,w2n bs<=w2n addr ->YaG(w2n addr+8)(globals d) ->memory t addr=memory s addr.

Lemma YkoE {F}(d s t:state 64 F):quiet_words d s t ->YeVd d s t.
Proof.
intros Keep bs tx msg fence first owns R.
pose proof R as(hp & _ & _ & _ & Ptr & _ & Max & BT & TF & FM & Top & Fit & _).
apply(Keep bs tx msg fence first owns R).
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exists hp;split;[exact Ptr|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma quiet_start_words input ctxt s0 k(d s entry final t:S)child cr cm out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
code d=Yi ->reached QG.entry_call(set_clock k s0)Yz d ->
quiet_path d s ->reached Ybm s(Yh guestFn_frame_start)entry ->
mapped entry ->Ybd entry ->YD entry child ->
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YG child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word cm ->YiL entry cm ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
Yx t=Yx final ->
(forall a,w2n a<scratchStart ->memory entry a=memory s a) ->
FLOOKUP(globals entry)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals entry)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
quiet_words d s t.
Proof.
intros D DispatchCode Site(f & h & Kind & AtH & Inner)Start M Emp Act Cur Fr Bottom Gap Ptr Q Run Final Older Bs Hp
bs tx msg fence first owns Rt addr Above Alloc.
destruct(YiVE d s bs tx msg fence first owns addr DispatchCode Rt(Yn _ _ _ _ _ _ AtH Inner)Above Alloc)
as(Name & hp & Heap & Bound & High).
change(w2n Yy)with scratchStart in High.
pose proof(YeAJ input ctxt s0 k f h entry child bs hp addr D
(Yn _ _ _ _ _ _ Site AtH)Kind(Yn _ _ _ _ _ _ Inner Start)
Act Fr(eq_trans Bs Name) (eq_trans Hp Heap)High Above Bound)as WordAt.
assert(Small:w2n addr<scratchStart)by lia.
assert(Away:Yen child cr addr).
{ pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
split.
- intros i I E;rewrite E,Yq in Small by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
- intro E;rewrite E,Yq in Small by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Quiet:YiL entry(Y8(memory entry)child 112)).
{ change(YiL entry(theWord(Yj entry child 112)));rewrite Ptr;exact Q. }
rewrite(f_equal fst Final:memory t=memory final),
(Yb7w entry final child cr out _ M Emp Act Cur Fr Gap Away Quiet WordAt Run).
exact(Older _ Small).
Qed.
End QbuG.

Module QbAg.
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
Import alignment.
Import SourceSemantics Parameters.
Import QRE QaPh QMx QaNs Qbcg Qa62 QR1 Qax5 QakG QY QT Qj7 QZ Qap Qbg QaE Qaj QbK QQ Qab Qai QJ QaW Qac Qov Qaa QN QdY QG Qj3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YcfB(en:S)msg:=
exists bs pl rows n bo arr tx log builder fence first,
sourceBase<=w2n bs /\Ybu en bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
YWx en en bs tx msg fence first.

Lemma YgAU input ctxt s0 k lower(en entry final:S)child cr cm out msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ybm en ->
lower<=clock(snd(evaluate(Ybm,en))) ->YcfB en msg ->
reached Ybm en(Yh guestFn_frame_start)entry ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
YD entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YG child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word cm ->YxK entry child cr cm ->
transfer_arguments en entry cm ->
(forall key,List.In key Yxv ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
Yj final msg 32=Yj en msg 32.
Proof.
intros D start U P Root Time
(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & Low & T & J & Rows)
At Run Ev Cur Fr Lo Gap Ptr Mode Args Keys Older.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
assert(Ready:YwT en bs pl rows n bo arr tx log builder msg fence first final).
2:{ exact(proj1(proj2(proj2 Ready))32(or_introl eq_refl)). }
refine(Yc1d en bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaN _ _ _ _ Pro))as TimeP.
destruct(YaYJ en bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root eq_refl Di Bi
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed & Move).
assert(A:YD p child)by(change(YD(Yl p)child);now rewrite E).
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(Yc07 en bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _ Seed Body Flow TimeP Move
(YaPU en bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit A Fr Low)).
- change(YgE(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(YYs input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
Qed.
End QbAg.

Module QaWi.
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
Import alignment.
Import SourceSemantics Parameters.
Import QaVm Qbz0 Qbz1 QVc QayA Qax5 QakG QY QT Qkw Qa2 QU Qgw Qia Qb8 QZ QbF Qap Qko Qbg QaE QR8 QsY QQ QbZ QiP QgB QyW QoL Qab Qai Qbq QoB QkT QJ Qac Qag QbA QB6 Qj4 Qaa QN QG QxG Qj3 Qad QPe Qaw.
Import QRE Qbz2 QCC.
Import Qa8C Qaj QcK QiX QcW.
Import QafM QbK QbpU Qbz3 Qet Qbw6 Qgg QbQ Qcf Qmh.
Import QbuG QaK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbAg.
Import Qa5M.
Lemma generic_publication_packet input ctxt s0 k lower(s t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ybm s ->
mapped s ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->(YlW s \/Yzd s) ->
YC QG.entry_call(set_clock k s0)lower ->
YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
(Yzd s ->Yc06 s t) /\
((forall root,Yzd s ->YcfB s root ->Yj t root 32=Yj s root 32) /\
exists child cr msg,YD t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
YG child /\w2n cr+104<=w2n child /\w2n child+280<=w2n rec /\
Yiq t cr ev rec(n2w 1)msg /\
(Yj t child 112=panSem.Word msg /\w2n child+280<=w2n(msg+n2w 32)%w /\
transfer_arguments s t msg) /\
(YlW s ->forall d:S,code d=Yi ->
reached QG.entry_call(set_clock k s0)Yz d ->quiet_path d s ->quiet_words d s t) /\
Yj t ev 112=Yj s ev 112 /\Yab t child).
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
pose proof Ga as(ha & fa & sa & (_ & Fpa & Spa) & _ & _ & Floor0 & Fit & _).
pose proof Stack as((Ev & Old & Emp0 & _) & (base & cap & top & _ & _ & T & B & _) & _).
destruct Emp0 as(empty & Empty).
assert(Emp0:Ybd s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as <-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:Yi9 ev rec[])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(Ydwm s t ev rec[]empty(proj1 Ms)Ev Empty Ar Geo Run)
as(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & G & Addr & Stor & Zero & Mark & Keys & Len & Outer & Older & Qt & Args).
rewrite Spa in S0;injection S0 as <-.
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Spa;injection Spa as <-.
destruct(Ydwn Ybm s site last msg _(proj1 Ms)Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last & Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaL en hp fp msg)by(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbK hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply YLw;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbK;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_ & Limit & Floor & _).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YFz en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)Open)as CodeRoom.
assert(Em:Ybd en)by(unfold Ybd;rewrite Gen;destruct Emp0 as(w & W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:YpE en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y3q en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child & -> & Fr & End & _).
pose proof(YP _ _ _ _ Open Me)as Mo.
pose proof(YFR en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YSh en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open Post)
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & Placed & _).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Y09 en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)
as(c & r & [= <-] & _ & Cr & OldLink).
rewrite Cur in Cr;injection Cr as <-.
assert(Lready:Yiq ready cr ev rec(n2w 1)msg)by(change(Yiq(Yl ready)cr ev rec(n2w 1)msg);rewrite AF;exact OldLink).
destruct(Scalars(strlit "child_mark")ltac:(cbn;tauto))as(mark & W1).
destruct(Scalars(strlit "child_mem_mark")ltac:(cbn;tauto))as(mark2 & W2).
destruct(Yc6b Ybm s ready endcall cr ev rec(n2w 1)msg mark mark2 rv
After Mr CurR Lready W1 W2 Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Keep & Link & _ & _ & Body & Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(YRU en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom(Ybo en msg 40)(Ybo en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
destruct(YTy en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho & Heap & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YD entry child)by(unfold YD;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }

assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[apply Older;left;lia|].
intros(i & I & ->);rewrite Yq in H by lia;lia. }
pose proof(Ya6M en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(PaidReady:Yzd s ->YxK entry child cr msg).
{ intro LiveRows.
split.
+ apply NNPP;intro Miss.
refine(Ybhn s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss LiveRows).
* constructor.
-- exact Hp.
-- unfold Yo;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
* assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(YbD _ _(Ybw _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+ split.
2:{ destruct(YagO en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_ & _ & O3 & _);exact O3)Low ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5)Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Cur in Cur3;injection Cur3 as <-.
apply(YtZ opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YajI en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open)
as(ch & cr0 & base0 & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite Gentry;exists fp0,sp0;auto. }
split.
{ intros LiveRows.
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj Ptr(conj(PaidReady LiveRows)(conj _(conj Registered OlderEntry)))))))))))).
intros sender recipient Caller To.
rewrite(Fields 16 ltac:(lia)),(Fields 32 ltac:(lia)).
exact(Args sender recipient Caller To). }
split.
{ intros root LiveRows RootTables.
unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
refine(YgAU input ctxt s0 k lower s entry final child cr msg out root
D U Pairs Root _ RootTables LocalStart Body Ev' Cur' Fr Bottom Gap Ptr(PaidReady LiveRows)_ Registered OlderEntry).
- rewrite Run;exact Time.
- intros sender recipient Caller To.
rewrite(Fields 16 ltac:(lia)),(Fields 32 ltac:(lia)).
exact(Args sender recipient Caller To). }
assert(Observed:(YiL entry msg \/YxK entry child cr msg) /\YD final child /\FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) /\YdV entry final child cr /\
Yj final child 112=Yj entry child 112).
{ destruct Rows as[Quiet|Rows].
- assert(Q:YiL entry msg).
{ exact(YalH site entry msg(w2n msg)Room(N.le_refl _)(Yzc site entry Msite Men)HighCell(Qt Quiet)). }
destruct(Yb7u input ctxt s0 k entry final child cr msg out D
(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(Ef & CurF & Watch & _ & Pointer).
exact(conj(or_introl Q)(conj Ef(conj CurF(conj Watch Pointer)))).
- pose proof(PaidReady Rows)as Q.
pose proof(Ya4 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(YaJL input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl)
(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(Ef & CurF & Watch & _ & Pointer).
exact(conj(or_intror Q)(conj Ef(conj CurF(conj Watch Pointer)))). }
destruct Observed as(Mode & Ef & CurF & Watch & Pointer).
exists child,cr,msg.
split;[unfold YD;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split;[exact Fr|split;[exact Gap|split;[lia|split;[|split;[|split]]]]].
- assert(SlotsK:forall i,i<64 ->i<>32 ->Yj t cr i=Yj entry cr i).
{ intros i I Ne;unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
exact(Watch _(Y2L child cr cr i Gap(or_introl eq_refl)I Ne)). }
unfold Yiq;rewrite !SlotsK by lia;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact Link|].
split;[left;exists 0;split;[lia|now rewrite(proj1 WORD_ADD_0)]|].
intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by lia;lia.
- assert(Top:w2n child+280<=w2n(msg+n2w 32)%w)by(rewrite Yq by lia;lia).
split.
{ unfold Yj;rewrite(f_equal fst Final:memory t=memory final);exact(eq_trans Pointer Ptr). }
split;[exact Top|].
intros sender recipient Caller To.
assert(Same:forall i,i=16 \/i=32 ->Yj t msg i=Yj site msg i).
{ intros i I;rewrite <-(Fields i ltac:(lia));unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
apply Watch;split;[right;rewrite Yq by lia;lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite !Yq in E by lia;lia. }
rewrite !Same by auto;exact(Args sender recipient Caller To).
- intros Quiet d DispatchCode Site Path.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D
(Yn _ _ _ _ _ _ Root LocalStart) (or_introl eq_refl))as Emp.
refine(quiet_start_words input ctxt s0 k d s entry final t child cr msg out D DispatchCode Site Path
LocalStart Men Emp Ev' Cur' Fr Bottom Gap Ptr _ Body Final OlderEntry
(Registered _(or_intror(or_introl eq_refl))) (Registered _(or_introl eq_refl))).
exact(YalH site entry msg(w2n msg)Room(N.le_refl _)(Yzc site entry Msite Men)HighCell(Qt Quiet)).
- split.
{ assert(H:w2n(ev+n2w 112)%w=w2n ev+112).
{ apply Yq;pose proof Fr0 as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;
change(dimword 64)with 18446744073709551616;lia. }
unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
rewrite Watch.
- rewrite HighCell by lia;apply Older;right;split;[lia|].
intros i I E;apply(f_equal(@w2n 64))in E;rewrite H,Yq in E by
(pose proof Fr0 as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;
change(dimword 64)with 18446744073709551616;cbn in I;intuition lia).
cbn in I;intuition lia.
- split;[right;lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite H,Yq in E by lia;lia. }
destruct(YbZs en opened ev(n2w 1)msg _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)
as(other & [= <-] & _ & _ & Buffer).
assert(Buf:Yab entry child).
{ refine(Yio opened entry child _ _ Buffer);[now rewrite Gentry|].
intros i I;unfold Ymm in I;apply Above;rewrite Yq by lia;lia. }
pose proof(Yn _ _ _ _ _ _ Root LocalStart)as Hit.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))as Emp.
refine(Yej final t child Final _).
destruct Mode as[Qt0|Paid].
+ refine(YeAU input ctxt s0 k entry final child cr out D Hit Men
(conj Ev'(conj Cur'(conj Emp _)))Fr Gap _ Body Buf).
* assert(Kept:forall i,List.In i[8;16;232] ->Yj entry child i=Yj opened child i).
{ intros i I;apply Above;rewrite Yq by(cbn in I;intuition lia);lia. }
destruct Placed as(b & h & n & f & top0 & W).
exists b,h,n,f,top0;rewrite !Kept by(cbn;tauto);now rewrite Gentry.
* change(YiL entry(theWord(Yj entry child 112)));rewrite Ptr;exact Qt0.
+ assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
exact(proj2(proj2(Yc1c input ctxt s0 k lower entry final child cr out msg D Init Hit Emp Ev' Cur' Fr Gap Bottom Ptr Paid U Pairs
(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ LocalStart Run Body))Body Buf))).
Qed.

Lemma generic_publication_records input ctxt s0 k lower(s t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ybm s ->
mapped s ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->(YlW s \/Yzd s) ->
YC QG.entry_call(set_clock k s0)lower ->
YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
(forall root,Yzd s ->YcfB s root ->Yj t root 32=Yj s root 32) /\
exists child cr msg,YD t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
YG child /\w2n cr+104<=w2n child /\w2n child+280<=w2n rec /\
Yiq t cr ev rec(n2w 1)msg /\
(Yj t child 112=panSem.Word msg /\w2n child+280<=w2n(msg+n2w 32)%w /\
transfer_arguments s t msg) /\
(YlW s ->forall d:S,code d=Yi ->
reached QG.entry_call(set_clock k s0)Yz d ->quiet_path d s ->quiet_words d s t) /\
Yj t ev 112=Yj s ev 112 /\Yab t child.
Proof.
intros D Root Ms Ga Fr Gap Stack Rows U P Time Run.
exact(proj2(generic_publication_packet input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U P Time Run)).
Qed.

Lemma YcnY input ctxt s0 k lower(s t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ybm s ->
mapped s ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->(YlW s \/Yzd s) ->
YC QG.entry_call(set_clock k s0)lower ->
YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists child cr msg,YD t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
YG child /\w2n cr+104<=w2n child /\w2n child+280<=w2n rec /\
Yiq t cr ev rec(n2w 1)msg /\
(Yj t child 112=panSem.Word msg /\w2n child+280<=w2n(msg+n2w 32)%w /\
transfer_arguments s t msg) /\
(YlW s ->forall d:S,code d=Yi ->
reached QG.entry_call(set_clock k s0)Yz d ->quiet_path d s ->YeVd d s t) /\
Yj t ev 112=Yj s ev 112 /\Yab t child.
Proof.
intros D Root Ms Ga Fr Gap Stack Rows U P Time Run.
destruct(proj2(generic_publication_records input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U P Time Run))
as(child & cr & msg & A & C & F & G & H & L & T & Keep & Rest).
exists child,cr,msg;split;[exact A|split;[exact C|split;[exact F|split;[exact G|split;[exact H|split;[exact L|split;[exact T|]]]]]]].
split;[|exact Rest].
intros Q d Code At Path;exact(YkoE d s t(Keep Q d Code At Path)).
Qed.
End QaWi.

Module Qclh.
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
Import alignment.
Import SourceSemantics Parameters.
Import QaVm Qbz0 Qbz1 QVc QayA Qax5 QakG QY QT Qkw Qa2 QU Qgw Qia Qb8 QZ QbF Qap Qko Qbg QaE QR8 QsY QQ QbZ QiP QgB QyW QoL Qab Qai Qbq QoB QkT QJ Qac Qag QbA QB6 Qj4 Qaa QN QG QxG Qj3 Qad QPe Qaw.
Import Qbz2 QCC.
Import Qa8C Qaj QcK QiX QcW.
Import QafM QbK QbpU Qbz3 Qet Qbw6 Qgg QbQ Qcf Qmh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QuX QaWi Qc3g Qckk Qcvg Qbup Qb38 QbrL QXH QaK QbYA QxF QbS.
Import ListNotations.

Theorem YiVs input ctxt s0 k lower(d s t u:S)ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz d ->reached Yz d Ybm s ->
nested_frames root stack((ev,rec)::tail) ->Yaw s ev rec ->
Yab s ev ->Yh3 s ev ->YdV d s ev rec ->
(YlW s \/Yzd s) ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
lower<=clock t ->Yx u=Yx t ->
YS7 start d d u ev rec tail lower.
Proof.
intros D start U P Site At N St Pl Fits Obs Mode Run Time Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(YvP input ctxt s0 k lower s D U P Root(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run)))as Ga.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Keep:forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
{ rewrite(f_equal fst Eq:memory u=memory t).
destruct Mode as[Qt|Rows].
- exact(Yb7y input ctxt s0 k s t ev rec D Root Ms Ga Fr Gap St Qt Run).
- exact(Yb5Q input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Rows U P Time Run). }
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall b i,w2n b<=w2n ev ->i<=280 ->w2n(b+n2w i)%w=w2n b+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
- intros a A;rewrite Keep;[exact(Obs a A)| |].
+ destruct A as([(i & Small & ->)|Hi] & _);[rewrite Off by lia;lia|lia].
+ intros i I E;subst a;destruct A as([(j & Small & J)|Hi] & _).
* apply(f_equal w2n)in J;rewrite !Off in J by(cbn in I;intuition lia);lia.
* rewrite Off in Hi by(cbn in I;intuition lia);cbn in I;intuition lia.
- split.
+ refine(YdMF s u ev rec tail root stack N St Fits _).
intros i I;apply Keep;[rewrite Off by(cbn in I;intuition lia);lia|].
intros j J H;apply(f_equal w2n)in H;rewrite !Off in H by(cbn in I,J;intuition lia);cbn in I,J;intuition lia.
+ split.
* intros Diff r Cur.
rewrite(f_equal snd Eq:globals u=globals t)in Cur.
destruct(YdN6 input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run r Cur)as(Origin & Ready & _).
split;[exact(Yegf d t u ev r lower Eq(Yev8 input ctxt s0 k lower d s t ev rec D Root At Ms Ga Fr Gap St Mode U P Time Run Pl r Cur))|].
split;[exact(Yc4E start d u t r _ _ _ At Run(f_equal fst Eq)Origin)|].
intros child A;refine(Yb74 t u child r Eq(Ready child _)).
unfold YD in A;now rewrite(f_equal snd Eq:globals u=globals t)in A.
* destruct(YcnY input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run)
as(child & cr & msg & Act & C & Fc & G & L & Link & _ & _ & _ & B).
exists child,cr,(n2w 1),msg.
unfold YD,Yiq,Yj;rewrite(f_equal snd Eq:globals u=globals t),(f_equal fst Eq:memory u=memory t).
assert(NZ:(n2w 1:word 64)<>n2w 0)by(intro FalseWord;discriminate FalseWord).
exact(conj Act(conj C(conj Fc(conj G(conj L(conj NZ(conj Link(Yej t u child Eq B)))))))).
Qed.
End Qclh.

Module QcLl.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbXO Qag QaE4 Q8v Qxq QY Q44 QT QU Qiu QZ Qap QaE Qgx QaM QQ QjR Qbq QN QcZ Qhz Qy8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.




 
Definition YbvI {F}(a en:state 64 F)ev :=
exists sender recipient,Ya en(strlit "caller")sender /\Ya en(strlit "to")recipient /\
(recipient=(ev+n2w 240)%w \/
exists pm,Yj a ev 112=panSem.Word pm /\
(YaaW ev(pm+n2w 32)%w ->Yj a pm 32=panSem.Word recipient)).

Lemma Ygz9 {F}(a h en:state 64 F)ev:
Yx h=Yx a ->YbvI h en ev ->YbvI a en ev.
Proof.
intros Data;unfold YbvI,Yj;rewrite(f_equal fst Data:memory h=memory a);auto.
Qed.

Lemma Ygz8 {F}(h u en:state 64 F)ev op tgt:
(op=241 \/op=242) ->mapped h ->YG ev ->YD h ev ->
caller_path YbU tgt u(Yh(Yaz op))h ->
YDt u en ->YbvI h en ev.
Proof.
intros Op M Fr Ev Path(sender & recipient & Caller & To & LocalTo & _).
destruct(YbZL h u ev op tgt Op M Fr Ev Path)
as(pm & dest & Ptr & _ & Actual & Kind).
unfold Ya in Actual;rewrite LocalTo in Actual;injection Actual as <-.
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|Inherited];[now left|right;exists pm;auto].
Qed.
End QcLl.

Module Qc6u.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QctN QcaE Qj3 QbTc QcZ6 Qci QG2 QjN QY QT QU Qap QaE QTA Qgx QCD QaM QQ QjR Qat Qab QaH QoB QJ Qac Qag QkZ Qa8 QN.
Open Scope N_scope.
Import finite_map.
Local Opaque evaluate Yi.
Import asm.



Definition YdOx {F}(a en:state 64 F)ev :=
exists pm,Yj a ev 112=panSem.Word pm /\YbwL en ev pm.

Lemma Yixg {F} op p(a h t en:state 64 F)ev ret:
(op=244 \/op=250) ->Yh(Yaz op)=p ->
mapped h ->YG ev ->YD a ev ->Yx h=Yx a ->
evaluate(p,h)=(Some(panSem.Return ret),t) ->
reached p h Ybm en ->YdOx a en ev.
Proof.
intros Op <- M Fr Ev Data Run At.
assert(Args:fst(Yj9(Yh(Yaz op)))=fst(Yj9(YnY op)))
by(destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target Yhe nil(Yh(Yaz op))=
Some(DecCall(strlit "started")One(strlit "generic_call")
(fst(Yj9(Yh(Yaz op))))QCD.after_started))
by(destruct Op as[->| ->];reflexivity).
destruct(YdmJ op _ h t ret eq_refl Op Args Cut M Run)
as(pre & actual & mid & flag & post & fin & _ & _ & Entry & _ & Recipient & _).
pose proof(YeU6 op h en actual Op(proj1 M)At Entry)as <-.
assert(Active:YD h ev)by(unfold YD;rewrite(f_equal snd Data:globals h=globals a);exact Ev).
destruct(Recipient ev Fr Active)as(pm & Slot & Key).
exists pm;split;[unfold Yj;rewrite <-(f_equal fst Data:memory h=memory a);exact Slot|exact Key].
Qed.
End Qc6u.

Module Qcli.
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
Import alignment.
Import SourceSemantics Parameters.
Import QIQ QhC Qct5 QeD QAs Quw QY QT Qdd Qj7 Qan QaK Qap Qbg QaE QbZ Qai QJ Qag Qaa QN QdY QG Qbl QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma YihM input ctxt s0 k lower(d u entry fin:S)child cr m sender key out
bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz d ->
evaluate(Yz,d)=(None,u) ->lower<=clock u ->
reached Yz d(Yh guestFn_frame_start)entry ->
YD entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YG child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word m ->
YdS(w2n cr)(globals entry) ->YgE entry child(cr+n2w 103)%w ->
Ybu entry bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->w2n YF<=w2n bs ->
Yj entry m 16=panSem.Word sender ->Yj entry m 32=panSem.Word key ->
Ycv bs tx msg fence first entry sender ->Yb4 entry bs tx msg fence first key ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),fin) ->
Yx u=Yx fin ->
Yb4 u bs tx msg fence first key /\
(forall i,List.In i[32;152;160] ->Yj u msg i=Yj entry msg i).
Proof.
intros D start U P Site Run Time At Act Cur Fr Low Gap Ptr Order Fresh Tables Journal Floor Sent Addr Sender K Body End.
assert(Id:YmC entry entry bs tx msg fence first).
{ split;[intros own R;exact R|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Tables)))as Fields.
unfold YfO;split;apply Fields;cbn[tx_rows List.In];tauto. }
pose proof(YgM0 entry bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower entry fin child cr m sender key out D U P
(Yn _ _ _ _ _ _ Site At)Body
(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ At Run Body))
(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Floor)
Act Cur Fr Low Gap Ptr Order Fresh(conj Tables Id)Journal Sent Addr Sender K)as Post.
destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Du & _ & Bu & _).
assert(Dom:memaddrs u=memaddrs fin)by(now rewrite Du,Df,(YbN _ _ _ _ At)).
assert(Byte:be u=be fin)by(now rewrite Bu,Bf,(reached_byte_order _ _ _ _ At)).
split.
- refine(Yb2 fin u _ _ _ _ _ _ _(Yb2 entry fin _ _ _ _ _ _(proj1(proj2 Post))K)).
intros owns R;exact(proj1(YaoI fin u bs tx msg fence first End Dom Byte owns R)).
- intros i I;unfold Yj;rewrite(f_equal fst End:memory u=memory fin).
exact(proj1(proj2(proj2 Post))i I).
Qed.

Definition YlB6(entry:S)m key:=
Yj entry m 32=panSem.Word key /\
exists bs pl rows n bo arr tx log builder anchor fence first sender,
Ybu entry bs pl rows n bo arr tx log builder anchor fence first /\
FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) /\
w2n YF<=w2n bs /\Yj entry m 16=panSem.Word sender /\
Ycv bs tx anchor fence first entry sender /\Yb4 entry bs tx anchor fence first key.
End Qcli.

Module Qcca.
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
Import alignment.
Import SourceSemantics Parameters.
Import QIQ QhC Qct5 QeD QAs Quw QY QT Qdd Qj7 Qan QaK Qap Qbg QaE QbZ Qai QJ Qag Qaa QN QdY QG Qbl QaT.
Import Qcli Qbo Qvz Qnl.
Import QZ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


 
Definition Yc4p {F}(s:state 64 F)m anchor :=
exists bs pl rows n bo arr tx log builder fence first sender key,
Ybu s bs pl rows n bo arr tx log builder anchor fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YF<=w2n bs /\
Yj s m 16=panSem.Word sender /\Yj s m 32=panSem.Word key /\
(YcL bs sender \/Yb4 s bs tx anchor fence first sender) /\Yb4 s bs tx anchor fence first key.

Lemma YkyJ(s entry:S)m anchor hp:
table_heap_frame s entry hp hp ->
FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
(forall off,off<=168 ->Yj entry m off=Yj s m off) ->
Yc4p s m anchor ->Yc4p entry m anchor.
Proof.
intros Frame J Cells(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & sender & key &
(R & Ix & Fld & Links) & Log & Mark & Send & Recv & A & B).
pose proof(YrL s entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,key.
rewrite J,Cells,Cells by lia.
refine(conj Tables(conj Log(conj Mark(conj Send(conj Recv _))))).
assert(Lift:forall k,Yb4 s bs tx anchor fence first k ->Yb4 entry bs tx anchor fence first k).
{ intros k K;refine(Yb2 s entry _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yxg s entry bs tx anchor fence first hp hp Frame X Y)). }
split;[destruct A as[Sep|H];[now left|right;exact(Lift sender H)]|exact(Lift key B)].
Qed.

Lemma Ykze input ctxt s0 k lower(d u entry fin:S)child cr m key out anchor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz d ->
evaluate(Yz,d)=(None,u) ->lower<=clock u ->
reached Yz d(Yh guestFn_frame_start)entry ->
YD entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YG child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word m ->
YdS(w2n cr)(globals entry) ->YgE entry child(cr+n2w 103)%w ->
Yc4p entry m anchor ->Yj entry m 32=panSem.Word key ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),fin) ->
Yx u=Yx fin ->
(exists bs tx fence first,Yb4 u bs tx anchor fence first key) /\
Yj u anchor 32=Yj entry anchor 32.
Proof.
intros D start U P Site Run Time At Act Cur Fr Low Gap Ptr Order Fresh
(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & sender & addr &
Tables & J & Floor & Sent & Addr & Sender & Key)Read Body End.
rewrite Read in Addr;injection Addr as <-.
pose proof(YihM input ctxt s0 k lower d u entry fin child cr m sender key out
bs pl rows n bo arr tx log builder anchor fence first D U P Site Run Time At Act Cur Fr Low Gap
Ptr Order Fresh Tables J Floor Sent Read Sender Key Body End)as(K & Words).
split;[|exact(Words 32(or_introl eq_refl))].
exists bs,tx,fence,first;exact K.
Qed.

Lemma YkyI(s entry:S)m anchor hp:
table_heap_frame s entry hp hp ->Yc4p s m anchor ->
Yj entry anchor 32=Yj s anchor 32.
Proof.
intros Frame(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & first & _ & _ &
((h & _ & _ & _ & H & _ & _ & _ & _ & _ & Fit & Bound & _) & _) & _).
destruct Frame as[Ptr _ _ _ _ _ _ _ Older].
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
pose proof(w2n_lt hp);unfold Yj;apply Older;rewrite Yq by lia;lia.
Qed.
End Qcca.

Module QIz.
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
Import QhC QzY QVd QeD Qb9 QaJT QeH Qks QY Qgg QU Qbiw QQC QMa QKT Qbix QUV Qan QaK QZ Qap Qj9 QQ QbZ QbeY Qab Qai Qa8I QBe QJ Qcca QxF Qaa QN QkW QdY QG Qae.
Import Qaq.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yu0(s:S)(msg:word 64):=
exists bs pl rows n bo arr tx log builder fence first m ca sender sp fp,
Ybu s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YF<=w2n bs /\
Ya s(strlit "cm")m /\
Yj s m 32=panSem.Word ca /\Yb4 s bs tx msg fence first ca /\
Yj s m 16=panSem.Word sender /\Ycv bs tx msg fence first s sender /\
Ya s(strlit "child_mark")sp /\Ya s(strlit "child_mem_mark")fp /\
w2n m+176<=w2n sp /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp).

Lemma Yjpw(s:S)m msg:
Ya s(strlit "cm")m ->Yu0 s msg ->Yc4p s m msg.
Proof.
intros Cm(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & cm & ca & sender & sp & fp &
Tables & J & Floor & Name & Addr & New & Sent & Read & _).
unfold Ya in Cm,Name;rewrite Cm in Name;injection Name as <-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,ca.
exact(conj Tables(conj J(conj Floor(conj Sent(conj Addr(conj Read New)))))).
Qed.

Lemma YbtL(s:S):YarK s <->exists msg,Yu0 s msg.
Proof.
split.
- intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & I).
exists msg,bs,pl,rows,n,bo,arr,tx,log,builder;exact I.
- intros(msg & bs & pl & rows & n & bo & arr & tx & log & builder & I).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg;exact I.
Qed.

Theorem YaJr bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower(d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz d ->reached Yz d YfX s ->
evaluate(Yz,d)=(None,u) ->lower<=clock u ->
mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YF<=w2n bs ->
Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Yb4 s bs tx msg fence first ca ->
Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(YfX,s)=(None,z) ->
(forall a,YA msg 176 a ->memory z a=memory s a) /\
Ybu z bs pl rows n bo arr tx log builder msg fence first /\
Yb4 z bs tx msg fence first ca /\Yb1 s z bs tx msg fence first /\
YXl s z /\(forall a,scratchStart<=w2n a ->w2n m<=w2n a ->memory z a=memory s a).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
destruct(YaYh s z m ca(proj1 M)Cm Kind Cell Pre)as
(a & b & c & v & e & f & A & (At & _ & ret & Del) & B & (Ct & Addr & rv & Mark) & E & (Et & Arg & r & Inc) & F).
pose proof(Yn _ _ _ _ _ _ Rd At)as Ra.
pose proof(Yn _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite <-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Ync s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta & Ka).
destruct(YaAg input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)
as(Tb & Kb & Step & High & DelKeep).
destruct(Ync b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc & Kc).
destruct(YQZ c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv & Keep & Hi & MarkKeep).
pose proof(Yb2 c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ync v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te & Ke).
pose proof(Ya4 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Close:YXl s e).
{ intros key In.
rewrite(f_equal globals E:globals e=globals v),
(Y93 c v guestFn_mark_account_created rv(proj1 Mc) (or_intror(or_introl eq_refl))Mark key In),
(f_equal globals B:globals c=globals b),
(Y93 a b guestFn_destroy_storage ret(proj1 Ma) (or_introl eq_refl)Del key In),
(f_equal globals A:globals a=globals s);reflexivity. }
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
assert(Se:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(YdAl input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r
D Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia))as(NonceKeep & Tf & N).
pose proof(proj2(YbsP input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r m
D Root Re U P Me Te Arg(or_intror Ke)Je Se Floor Inc ltac:(lia)))as Above.
destruct(Ync f z bs pl rows n bo arr tx log builder msg fence first ca F Tf
(Yb2 e f _ _ _ _ _ _ N Ke))as(Tz & Kz).
assert(All:Yb1 s z bs tx msg fence first).
{ intros owns R.
apply(Ya1 f z _ _ _ _ _ F),N,(Ya1 v e _ _ _ _ _ E),Keep,
(Ya1 b c _ _ _ _ _ B).
exact(proj1(proj2 Step owns(Ya1 s a _ _ _ _ _ A owns R))). }
refine(conj _(conj Tz(conj Kz(conj All(conj _ _))))).
- intros addr C;rewrite(f_equal memory F:memory z=memory f),(NonceKeep addr C),
(f_equal memory E:memory e=memory v),(MarkKeep addr C),
(f_equal memory B:memory c=memory b),(DelKeep addr C),(f_equal memory A:memory a=memory s);reflexivity.
- intros key In;rewrite(f_equal globals F:globals z=globals f),
(YaPF e f m r Me Se Inc key In);exact(Close key In).
- intros addr Lo Cap;change(w2n Yy)with scratchStart in Hi.
rewrite(f_equal memory F:memory z=memory f),(Above addr Lo Cap),(f_equal memory E:memory e=memory v),
(Hi addr Lo),(f_equal memory B:memory c=memory b),(High addr Lo),(f_equal memory A:memory a=memory s);reflexivity.
Qed.

Theorem YeEn msg input ctxt s0 k lower(d u s z o:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz d ->reached Yz d YfX s ->
evaluate(Yz,d)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->mapped s ->reached Yz d YfJ z ->Yu0 s msg ->Ya s(strlit "kind")(n2w 2) ->
(forall key,key=strlit "cm" \/List.In key Yfw ->FLOOKUP(locals z)key=FLOOKUP(locals s)key) ->qbb o ev rec s ->
evaluate(YfX,s)=(None,z) ->Yh3 s ev ->Yu0 z msg /\Yh3 z ev /\
Yj z msg 32=Yj s msg 32.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap M Hit
(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & m & ca & sender & sp & fp & T & J & Floor & Cm & Cell & K & From & Read & Ms & Fs & Room & Sp & Fp)Kind Names I Pre Fits.
destruct(YaJr bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower d u s z
D U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre)as(Words & Tz & Kz & All & Close & Above).
destruct(YeK s ev rec(proj1(proj1 I)))as(top & H & Bound & Cap).
rewrite Sp in H;injection H as <-.
split.
2:{ split;[refine(Ycm8 s z ev Fe Fits _);intros addr L;apply Above;lia|].
pose proof(proj1 T)as(hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit & Bound0 & _).
pose proof(w2n_lt hp);unfold Yj;apply Words;unfold YA;rewrite Yq by lia;lia. }
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yj;apply Above;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k d YfJ z _ D Root Hit(proj1 journal_globals_fixed))
(eq_trans(eq_sym(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed)))J)).
- unfold Ya;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|R];[now left|right;exact(Yb2 s z _ _ _ _ _ _ All R)].
- unfold Ya;rewrite Names by(right;left;reflexivity);exact Ms.
- unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
Qed.
End QIz.

Module Qald.
Import Parameters SourceSemantics SourceAllocation.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD Qb9 QeH QY QT QU Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK QZ Qap Qbg QaE Qaj Qvz Qnl Qj9 QQ QbZ Qab QFb Qai QJ Qac QIz Qaa QmP QN QkW QdY QG Qad Qbl Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YG1 {F}(s:state 64 F)ev msg:=exists bs pl rows n bo arr tx log builder fence first ca sender,
YG ev /\YD s ev /\
Ybu s bs pl rows n bo arr tx log builder msg fence first /\
Ya s(strlit "sender_address")sender /\(YcL bs sender \/Yb4 s bs tx msg fence first sender) /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YF<=w2n bs /\
Ya s(strlit "contract_address")ca /\Yb4 s bs tx msg fence first ca.

Lemma Yau1(s t:S)ev msg:
YG1 s ev msg ->gas_step s t ev ->YXG s t ->YG1 t ev msg.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender &
Fr & Act & Ix & Sender & Key & J & Floor & K & Created) (G & D & B & W)Names.
assert(Outer:Y57 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YAN s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_ & Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender.
refine(conj Fr(conj _(conj _(conj _(conj(Yk7 bs tx msg fence first s t sender Pass Key)
(conj _(conj Floor(conj _(YQl s t bs tx msg fence first ca Pass Created))))))))).
- unfold YD;rewrite G;exact Act.
- pose proof(proj1 Ix)as(hp & old & fresh & warm & Ptr & Align & Lim & _).
destruct Ix as(R & Reads & Fields & Links).
refine(YrL s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yo;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
- unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
- rewrite G;exact J.
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
Qed.

Theorem YiOp(s w a stop:S)bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v:
mapped s ->reached YcN s Yhr w ->reached YcN s(nonce_tail false)a ->
evaluate(nonce_tail false,a)=(v,stop) ->Yp7 v ->
YG ev ->Yaw s ev rec ->YXl s a ->
Ybu a bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YF<=w2n bs ->
Ya a(strlit "contract_address")ca ->Ya a(strlit "sender_address")sender ->
Yb4 a bs tx msg fence first ca ->Ycv bs tx msg fence first a sender ->Yu0 w msg.
Proof.
intros M Sc Path Run Flow Fr Stack Keys Tables J Floor Ca Sender New Read.
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Low & Ord & Parent) & _).
unfold YD in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(Ybdk a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)
as(x & z & At & Eq & Cx & Sx & Mark & Mem & Body & End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Ybdl x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)
ltac:(rewrite G;exact Sa)ltac:(rewrite G;exact Fa)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Flow Body)as(m & site & last & Visit & Cm & Cs & Ms & Fs & _ & Bound & Room & Gl & From & To & A & B & Outside & Tail & Exit).
pose proof(Yn _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
pose proof(Yn _ _ _ _ _ _ Path Next)as Site.
pose proof(Ydaz s w site(proj1 M)Sc Site)as ->.

assert(Keep:Yb1 a site bs tx msg fence first).
{ intros owns R.
refine(Yiz a site bs tx msg fence first owns R(YbN _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj(YafB a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside)
(conj _(conj Floor(conj Cm(conj To(conj(Yb2 a site _ _ _ _ _ _ Keep New)_)))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact J. }
refine(conj From(conj _(conj Ms(conj Fs(conj Room _))))).
- destruct Read as[Sep|R];[now left|right;exact(Yb2 a site _ _ _ _ _ _ Keep R)].
- rewrite Gl,!FLOOKUP_UPDATE;auto.
Qed.

Import ListNotations.

Theorem YfZw msg input ctxt s0 k lower(d u s w last:S)ev rec v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz d ->reached Yz d YcN s ->
evaluate(Yz,d)=(None,u) ->lower<=clock u ->
YG1 s ev msg ->Yaw s ev rec ->
reached YcN s Yhr w ->evaluate(YcN,s)=(v,last) ->Yp7 v ->
Yu0 w msg.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run Flow.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as M.

destruct(YcL9 s last ev _ M(proj1(proj1 Stack))Flow Run)as(x & y & Path & Gas & Names & Body).
destruct(Yau1 s x ev msg I Gas Names)as(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender &
Fr & Act & T & Addr & Key & J & Floor & Ca & New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(YawX x y false sender _ Mx Addr Flow Body)as(en & fin & rv & after & Site & Init & Arg & Nonce & Out & Loc & Next & Tail).
pose proof(Yn _ _ _ _ _ _ Rd(Yn _ _ _ _ _ _ Path Site))as Visit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(Ync x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te & Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Ycv bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yb2 x en _ _ _ _ _ _(Ya1 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(YbIh input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf & Keep).
destruct(Ync fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf
(Yb2 en fin _ _ _ _ _ _ Keep Ke))as(Ta & Ka).
pose proof(Yn _ _ _ _ _ _ Path Next)as Pa.
refine(YiOp s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v
M Sc Pa Tail Flow Fr Stack _ Ta _ Floor _ _ Ka _).
- destruct(YeK s ev rec Stack)as(sp & Sp & _).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin),
(YaPF en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root(Yn _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit(proj1 journal_globals_fixed));exact Je.
- unfold Ya;rewrite Loc;exact Ca.
- unfold Ya;rewrite Loc;exact Addr.
- destruct Read as[Sep|R];[now left|right].
exact(Yb2 fin after _ _ _ _ _ _(Ya1 fin after _ _ _ _ _ Out)
(Yb2 en fin _ _ _ _ _ _ Keep R)).
Qed.

Theorem YdH7 msg input ctxt s0 k lower(d u s w last:S)ev rec v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz d ->reached Yz d YcN s ->
evaluate(Yz,d)=(None,u) ->lower<=clock u ->
YG1 s ev msg ->Yaw s ev rec ->
reached YcN s Yhr w ->evaluate(YcN,s)=(Some(panSem.Return v),last) ->
Yu0 w msg.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run.
exact(YfZw msg input ctxt s0 k lower d u s w last ev rec _ D U P Root Rd DRun Cut I Stack Sc Run
(or_introl(ex_intro _ v eq_refl))).
Qed.

 
Definition YaQP {F}(d u:state 64 F)anchor :=
forall(second:bool)e h ev rec w last,
let handler:=Yh(if second then guestFn_op_create2 else guestFn_op_create)in
reached Yz d handler e ->Yl e=Yl d ->
reached handler e YcN h ->qbb d ev rec h ->
reached YcN h Yhr w ->
evaluate(YcN,h)=(Some(panSem.Return(ValWord(n2w 1))),last) ->
Yl u=Yl last ->YG1 h ev anchor.
End Qald.

Module QbDM.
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
Import alignment.
Import SourceSemantics Parameters.
Import QT QhC QY QaK QaE QJ QN Qag Qap.
Import Qald.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Definition YfLb {F}(d u:state 64 F) (key:word 64) :=
forall anchor,YaQP d u anchor ->
exists bs tx fence first,Yb4 u bs tx anchor fence first key.

Definition YcjS {F}(d u:state 64 F) :=
exists child fresh m key,
YD u child /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord fresh) /\
Yj u fresh 16=panSem.Word(n2w 2) /\Yj u child 112=panSem.Word m /\Yj u fresh 40=panSem.Word m /\Yj u m 32=panSem.Word key /\
w2n child+280<=w2n(m+n2w 32)%w /\YfLb d u key.
End QbDM.

Module Qclj.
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
Import alignment.
Import SourceSemantics Parameters.
Import QXH QayA QY Qgw Qb8 QaK Qclh QaWi QbQ Qaj QuX QQ QbS Qab Qai QoB QJ Qag QxF Qaa QN QG Qj3.
Import QbuG QcLl Qc6u QbDM QaE QRE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

 
Definition YgH4 {F}(d u:state 64 F)(v:N):=
exists en mid child cm,reached Yz d Ybm en /\
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
Yx u=Yx mid /\YD u child /\
Yj u child 112=panSem.Word cm /\w2n child+280<=w2n(cm+n2w 32)%w /\
transfer_arguments en u cm /\
(forall ev rec,YD d ev ->
FLOOKUP(globals d)(strlit "cur_cont")=Some(ValWord rec) ->
YdV d en ev rec /\Yj u ev 112=Yj en ev 112 /\
((v=244 \/v=250) ->YeVd d en u /\YdOx d en ev) /\
(~(v=244 \/v=250) ->YbvI d en ev)).

 
Definition Yc2T {F}(d u:state 64 F)(v:N):=
forall fresh,FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord fresh) ->
(Yj u fresh 16=panSem.Word(n2w 2) ->(v=240 \/v=245) /\YcjS d u) /\
((v=240 \/v=245) ->Yj u fresh 16=panSem.Word(n2w 2)) /\
(~(v=240 \/v=245) ->YgH4 d u v).

Theorem Yf3c v input ctxt s0 k lower(d s t u:S)ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz d ->reached Yz d Ybm s ->
nested_frames root stack((ev,rec)::tail) ->Yaw s ev rec ->
Yab s ev ->Yh3 s ev ->YdV d s ev rec ->
(YlW s \/Yzd s) ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
lower<=clock t ->Yx u=Yx t ->~(v=240 \/v=245) ->
Yaw d ev rec ->
((v=244 \/v=250) ->YlW s /\quiet_path d s /\YdOx d s ev) ->
(~(v=244 \/v=250) ->YbvI d s ev) ->
YS7 start d d u ev rec tail lower /\Yc2T d u v.
Proof.
intros D start U P Site At N St Pl Fits Obs Mode Run Time Eq NotCreate Entry Quiet Paid.
split;[exact(YiVs input ctxt s0 k lower d s t u ev rec tail root stack D U P Site At N St Pl Fits Obs Mode Run Time Eq)|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(YvP input ctxt s0 k lower s D U P Root(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run)))as Ga.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct(YcnY input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run)
as(child & cr & msg & Act & C & Fc & G & L & (_ & _ & Tag & _) & (Ptr & Top & Args) & Hold & Parent & B).
intros fresh Cur;split;[intro Kind|].
2:{ split;[intro Create;contradiction|intros _].
exists s,t,child,msg;refine(conj At(conj Run(conj Eq _))).
refine(conj _(conj _(conj Top(conj _ _)))).
- unfold YD;rewrite(f_equal snd Eq:globals u=globals t);exact Act.
- unfold Yj;rewrite(f_equal fst Eq:memory u=memory t);exact Ptr.
- unfold transfer_arguments,Yj;rewrite(f_equal fst Eq:memory u=memory t);exact Args.
- intros e r A R.
destruct Entry as((E & Old & _) & _).
unfold YD in A,E;rewrite E in A;injection A as <-.
rewrite Old in R;injection R as <-;refine(conj Obs(conj _(conj _ Paid))).
{ unfold Yj;rewrite(f_equal fst Eq:memory u=memory t);exact Parent. }
intro Op;destruct(Quiet Op)as(Q & Origin & Recipient);split;[|exact Recipient].
intros bs tx msg0 fence first owns Rt;unfold Yj;rewrite(f_equal fst Eq:memory u=memory t).
exact(Hold Q d(proj1(path_mapped _ _ _ _ M Site))Site Origin bs tx msg0 fence first owns Rt). }
rewrite(f_equal snd Eq:globals u=globals t),C in Cur;injection Cur as <-.
unfold Yj in Kind,Tag;rewrite(f_equal fst Eq:memory u=memory t),Tag in Kind;discriminate Kind.
Qed.
End Qclj.

Module Qgj.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QK7 QaWV QaK Qdi Qa1 Qca Qak QPf QN Qy9.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.

Definition Yd8b:list N:=YauJ++[81;86;87;243;253;32;84;93;59;63;49;71].
Definition Ydok:list N:=[60;55;57;62;94;82;83].
Definition YmA:list N:=[160;161;162;163;164].
Definition Ynv:list N:=[240;241;242;244;245;250].
Definition Yhly:list N:=Ydok++YmA++[85;255]++Ynv.
Definition Yd7j(i:N):=negb(List.existsb(N.eqb i)Yd8b).
Lemma Yhur:List.filter Yd7j Yabq=
[55;57;60;62;82;83;85;94;160;161;162;163;164;240;241;242;244;245;250;255].
Proof. rewrite remaining_bank_bytes_checked;vm_compute;reflexivity. Qed.

Lemma Yhud {F}(s y:state 64 F)j pc(op:word 8):
YqC s y j ->~YbM s y j ->
eval s(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w op)) ->
w2n op<>243 ->w2n op<>253 ->w2n op<>32 ->~List.In(w2n op)[84;93;59;63;49;71] ->
List.In(w2n op)Yhly.
Proof.
intros((((Ar & Ml) & _) & _) & _)NC Pc Fetch N1 N2 NK Done.
destruct Ar as[Bad|[J Na]];[contradiction|].
destruct J as[Bad|(p & b & Pos & Get & Out & N6 & N7)];[contradiction|].
rewrite Pc in Pos;injection Pos as <-;rewrite Fetch in Get;injection Get as W.
assert(E:w2n op=w2n b).
{
pose proof(w2n_lt op)as X;pose proof(w2n_lt b)as Y;change(w2n op<256)in X;change(w2n b<256)in Y.
change(dimword 64)with 18446744073709551616 in W;rewrite !N.mod_small in W by lia;exact W. }
rewrite <-E in N6,N7.
assert(Not:~List.In(w2n op)Yd8b).
{ unfold Yd8b;rewrite List.in_app_iff;intros[A|[H|[H|[H|[H|[H|[H|H]]]]]]].
- apply Na;exists pc,op;auto.
- destruct Ml as[Bad|M];[contradiction|];apply M;exists pc;split;[exact Pc|rewrite Fetch,H;reflexivity].
- exact(N6(eq_sym H)).
- exact(N7(eq_sym H)).
- exact(N1(eq_sym H)).
- exact(N2(eq_sym H)).
- exact(NK(eq_sym H)).
- exact(Done H). }
assert(K:List.In(w2n op)(List.filter Yd7j Yabq)).
{ apply List.filter_In;split;[rewrite E;exact(YbLp b Out)|].
unfold Yd7j;apply Bool.negb_true_iff.
destruct(List.existsb _ _)eqn:B;[|reflexivity].
apply List.existsb_exists in B as(q & I & EQ);apply N.eqb_eq in EQ;subst q;contradiction. }
rewrite Yhur in K.
repeat(destruct K as[H|K];[rewrite <-H;cbn;solve[repeat(first[left;reflexivity|right])]|]).
contradiction.
Qed.
End Qgj.

Module QacP.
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
Import QoH QU QaK QbQ QQ Qbp QiU Qet QaaD Qj9 QEZ QaTM Qap Qb8 Qjf QJ Qac Qag QT QN QG Qsb.
Import QaE QvG QZO QQC QeD QXQ Q8P QFb QdO Q4u QjF QajX QhJ Qa2 QaiY QkW Qab Qai QbZ Qaa QpV Qhk Qaj QY QaG Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yal4(s mid en:S)ev:
mapped s ->YD s ev ->YG ev ->
evaluate(Ytv,s)=(None,mid) ->Yl en=Yl mid ->Y57 s en ev.
Proof.
intros M A Fr Run Eq.
refine(Yaa1 s mid en ev _(YQL mid en ev(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq))).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj D(conj B(conj _ _))).
- intros key In.
refine(YbD key _(Yms key)Ytv _ s mid _(proj1 M)Run).
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros a Range;refine(Y7h s mid ev None a M A _ Run).
intros i L;apply(YbLe ev Fr a i Range);destruct L as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.

Theorem YbkK input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaw a ev rec ->Yab a ev ->YG ev ->w2n rec+104<=w2n ev ->
YdG a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->qbb a ev rec u.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
refine(YcBz a u ev rec 71(or_introl eq_refl)Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good.
destruct(YfS bs tx msg fence first a h ev E T)as(cm & target & Ptr & Name & Key & Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Cap & _ & _ & _ & Fit & Top & _).
change(w2n Yy)with scratchStart in Cap;lia. }
refine(YaD3 Yz a h t ev cm target r(qbb a ev rec)
At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1(proj1 Q)))) (fun x y=>YgC a x y ev rec)_ _ I Body Good).
- intros stmt x y o fuel Check Mx(Bw & Buf)Step Flow.
exact(conj(YLp x y a ev rec stmt fuel o Check Mx Fr Gap Bw Step Flow)
(proj2(Yr8 stmt x y ev rec fuel o Check Mx Fr(conj(proj1(proj1 Bw))Buf)Step Flow))).
- intros en z v Site(mid & Fee & Eq)Arg Q Get.
pose proof(Yal4 h mid en ev Mh(proj1(proj1(proj1(proj1 I))))Fr Fee Eq)as Outer.
pose proof(Yaa1 a h en ev(YQL a h ev(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1(proj1 Q))))as Ae.
destruct(All)as(Dom & B & Keys & Words).
destruct(YEf ev bs pl rows n bo arr tx log builder msg fence first a en
(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as(_ & Live & _ & Reads).
pose proof(proj2(YAN h en ev bs pl rows n bo arr tx log builder msg fence first
(proj1(Yfh a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
assert(Phase:YFw true en tx target).
{ destruct(YvE bs tx msg fence first en target
(Yk7 bs tx msg fence first h en target Pass Key)Reads)as[[L|H]|[R _]].
- left;right;exact(Yav7 en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(YeK en ev rec(proj1(proj1 Q)))as(sp & Sp & Bound & Cap).
pose proof(Ya4 _ _ _ _ _ _ _ _ Site Run Get)as Time.
exact(Ya7T input ctxt s0 k en z a ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Root Site)U P Get ltac:(lia)Fr Gap Live target Phase Arg Sp Bound Cap Q).
Qed.
End QacP.

Module Qu4.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qfm BBCall QaLk Qhq BBCopy QvT QsN Qku QeD Qb2 QdA QwD Qkq QaHw Qb8 QaK Qdi Qa1 Qbj Qap Qca Qak QbQ Qaj Qhk QeP Qj9 QbE QcB Qa5 QQ QaQ QiT QkF Qai QaH Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj QacP Qx5 Qy9 QG Qay QwP QnM Qxs Qms QFJ Qv4 Qaw.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Local Abbreviation S104:=(state 64 HostMemory.HostMemory).




Definition dispatch_ready(byte:N)(pre:S104->word 64->word 64->Prop)(start:S104)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
w2n op=byte ->forall ev rec,Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->pre a ev rec.




Definition YaD4(a:S104)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first,
YdG a bs pl rows n bo arr tx log builder msg fence first /\Ycx bs tx msg fence first a ev.
End Qu4.

Module QMB.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.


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
Import Qd6 Qbe Qh1 QjY Qas QT QU Qap QaV Qj9 Qsb QSV Qeg QxX QyH QQ QWY QQy Qgf Qab QhY Qrq QJ Qac Qag Qj6 QN Qam.
Import QLW QY QZ.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Definition Yna {F}(o:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b(x:state 64 F):=
(YG ev /\w2n rec+104<=w2n ev) /\qbb o ev rec x /\
Yg2 x ev rec bs pl rows n bo arr tx log builder msg fence first a b /\Yee x bs pl rows n bo arr tx log builder msg fence first.

Lemma Ygil {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r base off:
YKO ev(base+n2w off)%w ->
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yaf r ->
(qbb o ev rec t /\Yj t base off=Yj s base off) \/
exists u last,reached body start q u /\mapped u /\Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
Yj u base off=Yj s base off /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Safe Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
destruct(YhH body start s t key sh _[]q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Slot:Yj z base off=Yj s base off).
{ pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
apply(proj2(YZU s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)).
exact Safe. }
assert(Se:YcE(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(YTY body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(YgC o z t ev rec Ft Iz)|unfold Yj;rewrite(f_equal memory Ft:memory t=memory z);exact Slot]].
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:Yw5 s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Yrh(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YV9 s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(YYa s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YP6 _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj Tail Ft))]]].
exact(conj N(conj(YgC o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma Ygik {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yaf r ->
(qbb o ev rec t /\Yj t ev 112=Yj s ev 112) \/
exists u last,reached body start q u /\mapped u /\Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
Yj u ev 112=Yj s ev 112 /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M Site B.
refine(Ygil body start s t o ev rec bs pl rows n bo arr tx log builder msg fence first a b key sh q r ev 112 _ M Site B).
pose proof(proj1(proj1 B))as(_ & Top & _);change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !Off in Same by lia|rewrite Off by lia];lia.
Qed.

Lemma YeFe {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r base off:
YKO ev(base+n2w off)%w ->
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yaf r ->
exists u last,reached body start q u /\mapped u /\Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
Yj u base off=Yj s base off /\
Ya u key(ev+n2w 240)%w /\locals u=locals s |+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Safe Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
destruct(YhH body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & A & L & _).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(YmM 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(Ybhc(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl & Mem).
assert(Slot:Yj z base off=Yj s base off).
{ apply Mem;left;pose proof(proj2 Safe);lia. }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
assert(Iz:qbb o ev rec z).
{ apply(YcwU s z o ev rec Fr Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros x[X|[X|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in *.
assert(Bind:Yw5 s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Yrh(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(YV9 s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(YYa s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YP6 _ _ _ _ _ Ms Bind)|split;[|split;[exact Slot|split;[exact(Ybsi s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(YgC o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma Ygij {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yaf r ->
exists u last,reached body start q u /\mapped u /\Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
Yj u ev 112=Yj s ev 112 /\
Ya u key(ev+n2w 240)%w /\locals u=locals s |+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M Site B.
refine(YeFe body start s t o ev rec bs pl rows n bo arr tx log builder msg fence first a b key sh es q r ev 112 _ M Site B).
pose proof(proj1(proj1 B))as(_ & Top & _);change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !Off in Same by lia|rewrite Off by lia];lia.
Qed.

Lemma YbtU {F}(o x y:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->
Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b x ->
Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros E D B(N & Ix & LF & LH);split;[exact N|split;[exact(YoF o x y ev rec E Ix)|split]].
- exact(Yads x y ev rec bs pl rows n bo arr tx log builder msg fence first a b E D B LF).
- exact(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first LH E D B).
Qed.
Lemma YQD {F}(o x y:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
Yl y=Yl x ->
Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b x ->
Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Eq;assert(G:globals y=globals x)by exact(f_equal(@globals 64 F)Eq);assert(Mm:memory y=memory x)by exact(f_equal(@memory 64 F)Eq).
apply YbtU;[unfold Yx;now rewrite G,Mm|exact(f_equal(@memaddrs 64 F)Eq)|exact(f_equal(@be 64 F)Eq)].
Qed.

Lemma YeFd {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r base off:
YKO ev(base+n2w off)%w ->
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yaf r ->
(qbb o ev rec t /\Yj t base off=Yj s base off) \/
exists u last w,reached body start q u /\mapped u /\Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
Yj u base off=Yj s base off /\
locals u=locals s |+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Safe Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(YhH body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(YbtU o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
assert(Slot:Yj z base off=Yj s base off).
{ refine(reader_invocation body start(fun u=>Yj u base off=Yj s base off)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site eq_refl Entry Body Fl0).
intros x y Eq _ _;unfold Yj;now rewrite(f_equal fst Eq:memory y=memory x). }
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(proj1(proj2(YQD o z t ev rec bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)))|unfold Yj;rewrite(f_equal memory Ft:memory t=memory z);exact Slot]].
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(YbaZ _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w & ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in *.
assert(Mu:mapped u).
{ assert(Bind:Yw5 s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YP6 _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(YQD o z u ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|exact(conj Slot(conj eq_refl(conj Tail Ft)))] ]].
Qed.

Lemma Ygii {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yaf r ->
(qbb o ev rec t /\Yj t ev 112=Yj s ev 112) \/
exists u last w,reached body start q u /\mapped u /\Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
Yj u ev 112=Yj s ev 112 /\
locals u=locals s |+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M Site B.
refine(YeFd body start s t o ev rec bs pl rows n bo arr tx log builder msg fence first a b key sh es q r ev 112 _ M Site B).
pose proof(proj1(proj1 B))as(_ & Top & _);change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !Off in Same by lia|rewrite Off by lia];lia.
Qed.

 
End QMB.

Module Q5u.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qnr QaB Qas QY QT QU QE7 Qfq QcK Qap Qj9 Qsb QsK QQ Qgr Qbq QeR QfY Qac QbA Qbs QaG QPs QN Qar QaO QcZ Qhz Qsz Qad Qa4 Qcd Q0n Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Theorem YlJi {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first r hp addr ret:
w2n rec+104<=w2n ev ->YG ev ->qbb o ev rec s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Word(Yv r) ->Yj s msg 152=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yas r=20 ->
w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->YbS s bs tx ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
qbb o ev rec t /\Yak t bs pl rows n bo arr tx log builder msg fence first /\YbS t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr Idx Run.
pose proof(Yhni s t o ev rec r hp addr ret Fr N(Ycz s ev rec(proj1(proj1 Ix)))M Ev S168 Row Hp Lim Addr Ix Run)as Q.
set(tab:=Yv r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Yca s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Y8(memory s)ev 168))by apply Ybo.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaB warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(YcW s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[Yf3 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeC s ev 168(Y8(memory s)ev 168)Ev D(Ybo s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Sup:YIV tab(array_order(table_arrays_at r))(YcT(table_arrays_at r))addr hp(Yas r))by(right;rewrite Bytes;exact(conj Hi Fit)).
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
destruct(YbO5 en fin bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv
RMen(or_introl eq_refl)S152(Yhs s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Sup Men eq_refl eq_refl eq_refl SetCall)
as(stop & target & _ & _ & _ & _ & _ & RMfin & _).
pose proof(YcFn en fin bs pl rows n bo arr tx log builder msg fence first(Yv r)addr(n2w 1)rv RMen
(YdD s en _ _ eq_refl Idx)S152 Men eq_refl eq_refl eq_refl SetCall)as Ifn.
split;[exact(Q)|split].
- exact(Ycd fin t _ _ _ _ _ _ _ _ _ _ _ _ FrT RMfin).
- exact(YdD fin t _ _ FrT Ifn).
Qed.

 
Theorem Yhnm {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first r hp addr c ret:
w2n rec+104<=w2n ev ->YG ev ->qbb o ev rec s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Word(Yv r) ->Yj s msg 152=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yas r=20 ->
w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->YbS s bs tx ->
evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
qbb o ev rec t /\Yak t bs pl rows n bo arr tx log builder msg fence first /\YbS t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr C Idx Run.
change(evaluate(Seq(If YId YXa panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaB(If YId YXa panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
enough(G:qbb o ev rec u /\Yak u bs pl rows n bo arr tx log builder msg fence first /\YbS u bs tx).
{ destruct G as(G1 & G2 & G3);split;[exact(YgC o u t ev rec EndFrame G1)|split];
[exact(Ycd u t _ _ _ _ _ _ _ _ _ _ _ _ EndFrame G2)|exact(YdD u t _ _ EndFrame G3)]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YId eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(YcW s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(YlJi en fin o ev rec bs pl rows n bo arr tx log builder msg fence first r hp addr rv N Fr
(YgC o s en ev rec eq_refl Ix)
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Ev S168 S152
(Yhs s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl(YdD s en _ _ eq_refl Idx)WCall)as(I1 & I2 & I3).
split;[exact(YgC o fin u ev rec Inner I1)|split];
[exact(Ycd fin u _ _ _ _ _ _ _ _ _ _ _ _ Inner I2)|exact(YdD fin u _ _ Inner I3)].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact(conj Ix(conj RM Idx)).
Qed.
End Q5u.

Module Q2D.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.


Import Qd6 QjY QoH Qas QeL QY QT QU Qm7 QcK QZ Qap Qcw Qaj Qm4 Qhk QaV Qbr QMB Q5u Qj9 Qsb QpV QsK Qeg QQ QbZ Qer Qab Qai QJ QeR QfY Qbs Qaa QaG QnA QN QkW Qar QG Qcd Qae.
Import Qac QJt QVO QhE Qi7 Qfq.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

Lemma Yg97 {F}(s t o:state 64 F)ev rec stmt fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaU r ->qbb o ev rec t.
Proof.
intros Check M Fr Gap(Bw & Buf)Step Flow.
exact(conj(YLp s t o ev rec stmt fuel r Check M Fr Gap Bw Step Flow)
(proj2(Yr8 stmt s t ev rec fuel r Check M Fr(conj(proj1(proj1 Bw))Buf)Step Flow))).
Qed.

Lemma YbHb {F}(o s t:state 64 F)ev rec:
Yl t=Yl s ->qbb o ev rec s /\Yj s ev 112=Yj o ev 112 ->
qbb o ev rec t /\Yj t ev 112=Yj o ev 112.
Proof.
intros Frame(Q & Eq);split;[exact(YgC o s t ev rec Frame Q)|].
unfold Yj;rewrite(f_equal memory Frame:memory t=memory s);exact Eq.
Qed.

Lemma YaRW {F}(s t o:state 64 F)ev rec stmt fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaU r ->Yj s ev 112=Yj o ev 112 ->
qbb o ev rec t /\Yj t ev 112=Yj o ev 112.
Proof.
intros Check M Fr Gap Q Run Flow Ptr.
split;[exact(Yg97 s t o ev rec stmt fuel r Check M Fr Gap Q Run Flow)|].
destruct(Y4A s ev rec Fr Gap(proj1(proj1 Q)))as(Cls & _ & Cell).
exact(eq_trans(proj2(proj2(YZZ stmt s t ev rec fuel r _ _ Check M Fr Gap Cls Cell Run Flow)))Ptr).
Qed.

Lemma YbtV {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c:
mapped s ->Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "c")c ->evaluate(YxC,s)=(None,t) ->
qbb o ev rec t /\Yak t bs pl rows n bo arr tx log builder msg fence first /\
YbS t bs tx /\locals t=locals s /\Yj t ev 112=Yj s ev 112.
Proof.
intros M(N & Ix & LF & LH)Addr C E.
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(Yxf s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj s ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj s msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(YcW s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Yhnm en z o ev rec bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv Gap Fr
(YgC o s en ev rec eq_refl Ix)
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152
(Yhs s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl
(YdD s en _ _ eq_refl Idx)Body)as(I1 & I2 & I3).
assert(Slot:Yj t ev 112=Yj s ev 112).
{ unfold Yj;rewrite(f_equal memory Ft:memory t=memory z).
refine(Yd4u en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168
(Yhs s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body _ _).
change(w2n Yy)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(YgC o z t ev rec Ft I1)|split;[exact(Ycd z t _ _ _ _ _ _ _ _ _ _ _ _ Ft I2)|split;[exact(YdD z t _ _ Ft I3)|exact(conj Loc Slot)]]].
Qed.

Theorem YceH input ctxt s0 k fb T h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq YjM(panLang.Seq YxC(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
Yd9(effect_function YcE 3)T=true ->
reached QG.entry_call start fb h ->
Yna h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
qbb h ev rec t /\Yj t ev 112=Yj h ev 112.
Proof.
intros D start Shape Ct Root Bh U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Ygik _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[Done|(u1 & l1 & S1 & M1 & B1 & H1 & R1 & F1)];[exact Done|apply(YbHb h l1 t ev rec F1)].
destruct(Ygij _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & H2 & A2 & _ & R2 & F2);apply(YbHb h l2 l1 ev rec F2).
destruct(Ygii _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[Done|(u3 & l3 & c & S3 & M3 & B3 & H3 & Loc3 & R3 & F3)];[|apply(YbHb h l3 l2 ev rec F3)].
{ exact(conj(proj1 Done)(eq_trans(proj2 Done)(eq_trans H2 H1))). }
pose proof(eq_trans H3(eq_trans H2 H1))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
assert(Ch:Yd9(effect_function YcE 2)YjM=true /\
keeps_local(strlit "addr")YjM=true /\keeps_local(strlit "c")YjM=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc & Ka & Kc).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(YaRW u3 l3 h ev rec YjM 2 _ Cc M3 Fr Gap I3 E Lf Slot3). }
destruct(YaRW u3 u4 h ev rec YjM 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4 & Slot4).
pose proof(Yqa YjM u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN YjM u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(YjM,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in *;rewrite(YeV _(YjM,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(YSX u4 l3 o M4 E5 Good). }
destruct(YbtV u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5 & Slot5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
destruct(YhH _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YbHb h last l3 ev rec Ft).
pose proof(YgC h u5 en ev rec eq_refl I5)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:YdQ en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(YfL en bs tx _(YdD u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YbZQ input ctxt s0 k en z h ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Kept:Yj z ev 112=Yj en ev 112).
{ refine(Y1a input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen _ _ U P Body ltac:(lia));
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YaRW u6 last h ev rec T 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap
(YgC h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))).
Qed.
End Q2D.

Module QRc.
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
Import QiD QjY Qb8 QaK Qap QaE QbQ Qaj Q2D QMB Qj9 Qeg QQ QbZ Qbp Qgf Qab QlB Qai QJ Qaa QN QZO QEZ QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition YPZ(a:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first aa ak,
Yg2 a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak /\
Yee a bs pl rows n bo arr tx log builder msg fence first.

Lemma YcGG(a:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
YlD bs pl rows n bo arr tx log builder msg fence first a ->
Yaw a ev rec ->Yqc a ->YPZ a ev rec.
Proof.
intros(e & r & aa & ak & _ & _ & _ & L)St Core.
pose proof L as((E & R & _) & T & _).
pose proof St as((A & B & _) & _).
unfold YD in E,A;rewrite A in E;injection E as <-;rewrite B in R;injection R as <-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,aa,ak.
exact(conj L(Yiw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)).
Qed.

Theorem YdDJ input ctxt s0 k lower(a u:S)ev rec op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->(op=49 \/op=63) ->
eval a Yan=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaw a ev rec ->Yab a ev ->YG ev ->w2n rec+104<=w2n ev ->
YPZ a ev rec ->qbb a ev rec u.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & aa & ak & L & LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op Yz4)by(destruct Which as[->| ->];cbn;tauto).
refine(YcBz a u ev rec op Byte Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good.
assert(Bh:Yna h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YQD h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t).
{ pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct Which as[->| ->].
- exact(proj1(YceH input ctxt s0 k _ YCA h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_balance_shape(proj1 account_tails_checked)Site Bh U P Body Good ltac:(lia))).
- exact(proj1(YceH input ctxt s0 k _ hash_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodehash_shape(proj2 account_tails_checked)Site Bh U P Body Good ltac:(lia))). }
destruct Final as((Stack & Obs) & Buf);refine(conj(conj Stack _)Buf).
intros q R;rewrite(Obs q R),(f_equal memory E:memory h=memory a);reflexivity.
Qed.
End QRc.

Module QbAh.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.


Import Qd6 QjY Qas QeL QT QU Qm7 Qan QZ Qcw Qaj Qm4 Qhk QaV Qbr Q2D QMB Qj9 Qsb Qadp Qeg QQ QbZ Qa6 Qer Qab Qai QJ QeR QfY Qaa QN QkW QG Qae.
Import QY.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

Theorem Yesc input ctxt s0 k fb chg T h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T))))) ->
Yd9(effect_function YcE 3)T=true ->
Yd9(effect_function YcE 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->
Yah bs tx ->
reached QG.entry_call start fb h ->
Yna h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
qbb h ev rec t /\Yj t ev 112=Yj h ev 112.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Ygik _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[Done|(u1 & l1 & S1 & M1 & B1 & H1 & R1 & F1)];[exact Done|apply(YbHb h l1 t ev rec F1)].
destruct(Ygij _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & H2 & A2 & _ & R2 & F2);apply(YbHb h l2 l1 ev rec F2).
destruct(Ygii _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[Done|(u3 & l3 & c & S3 & M3 & B3 & H3 & Loc3 & R3 & F3)];[|apply(YbHb h l3 l2 ev rec F3)].
{ exact(conj(proj1 Done)(eq_trans(proj2 Done)(eq_trans H2 H1))). }
pose proof(eq_trans H3(eq_trans H2 H1))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(YaRW u3 l3 h ev rec chg 2 _ Cc M3 Fr Gap I3 E Lf Slot3). }
destruct(YaRW u3 u4 h ev rec chg 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4 & Slot4).
pose proof(Yqa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in *;rewrite(YeV _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(YSX u4 l3 o M4 E5 Good). }
destruct(YbtV u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5 & Slot5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
destruct(YhH _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YbHb h last l3 ev rec Ft).
pose proof(YgC h u5 en ev rec eq_refl I5)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:YdQ en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct(Yago input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.Yn _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge Fr Gap Ien(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(YdD u5 en _ _ eq_refl Idx5)Order Kaddr Key Body)as(Iz & Kept).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(YaRW u6 last h ev rec T 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap
(YgC h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))).
Qed.
End QbAh.

Module QaVv.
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
Import Qb8 QVG QaK Qap QbQ Qaj QuH Qaup QRc QMB Qj9 QbAh QQ QbZ Qbp Qab Qai QJ Qaa QN QZO QEZ QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Theorem YeFn input ctxt s0 k lower(a u:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(n2w 59)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaw a ev rec ->Yab a ev ->YG ev ->w2n rec+104<=w2n ev ->
YPZ a ev rec ->qbb a ev rec u.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & aa & ak & L & LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In 59 Yz4)by(cbn;tauto).
refine(YcBz a u ev rec 59 Byte Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good.
assert(Bh:Yna h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YQD h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t).
{ pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(proj1(proj2 L))as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(YPj input ctxt s0 k a D Root)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct size_checks as(Ct & Cc & Ka & Kc).
exact(proj1(Yesc input ctxt s0 k _ YBq size_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D
op_extcodesize_shape Ct Cc Ka Kc Order Site Bh Floor U P Body Good ltac:(lia))). }
destruct Final as((Stack & Obs) & Buf);refine(conj(conj Stack _)Buf).
intros q R;rewrite(Obs q R),(f_equal memory E:memory h=memory a);reflexivity.
Qed.
End QaVv.

Module Qsc.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QiD QapH Qfm Qkm Qhq BBCopy Qku Qb2 QdA QwD Qkq QaK Qdi Qa1 Qbj Qca Qak QaN Qc6 QaB0 QZr QeP QRc QrT QbE QcB Qa5 QaQ QiT QkF QlB Qai QaH Qkx Qe6 Qfg Qeo QJ QeR Qxd Qi1 QcY QN QYT Qxj QaCP Qx5 Qy9 QG Qay QwP QnM Qxs Qu4 Qms QFJ Qv4 Qayz.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.

Definition Yd7w(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=49 \/w2n op=63 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->
Yqc(dec_clock x).

Lemma YaWT start lower:Yd7w start lower ->YbVk start lower.
Proof.
intros C head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop.
exact(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror(or_intror Eop))).
Qed.

Lemma YceA start lower byte: Ymi start lower ->Yd7w start lower ->
(byte=49 \/byte=63) ->dispatch_ready byte YPZ start lower.
Proof.
intros AWH C Which head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap.
pose proof(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch
ltac:(rewrite E;tauto))as Core.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaH _ _ _ _(Ycf head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & RootWarm & Fin & Oth & _).
pose proof(YIg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
refine(YcGG a ev rec bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(Yqp bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex _).
destruct Core as(bs & tx & B & T & L & I).
exists bs,tx;exact(conj B(conj T(conj(Yxr(dec_clock x)a _ _ L eq_refl eq_refl eq_refl eq_refl)
(YdD(dec_clock x)a _ _ eq_refl I)))).
Qed.
End Qsc.

Module Qju.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QiD QapH Qfm Qkm Qhq BBCopy Qku Qb2 QdA QwD Qkq QaK Qdi Qa1 Qbj Qca Qak QaN Qc6 QaB0 QZr QeP QRc QaVv QrT QbE QcB Qa5 QaQ QiT QkF QlB Qai QaH Qkx Qe6 Qfg Qeo QJ QeR Qxd Qi1 QcY QN QYT Qxj QaCP Qx5 Qy9 QG Qay QwP QnM Qxs Qu4 Qsc Qms QFJ Qv4 Qayz.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.

Definition YRS(extra:list N)(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(List.In(w2n op)extra \/w2n op=49 \/w2n op=63 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->
Yqc(dec_clock x).

Lemma YanS extra start lower:YRS extra start lower ->Yd7w start lower.
Proof.
intros C head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop.
exact(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror Eop)).
Qed.

Lemma Ya36 extra start lower byte: Ymi start lower ->YRS extra start lower ->
List.In byte extra ->dispatch_ready byte YPZ start lower.
Proof.
intros AWH C Which head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap.
pose proof(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch
ltac:(rewrite E;tauto))as Core.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaH _ _ _ _(Ycf head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & RootWarm & Fin & Oth & _).
pose proof(YIg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
refine(YcGG a ev rec bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(Yqp bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex _).
destruct Core as(bs & tx & B & T & L & I).
exists bs,tx;exact(conj B(conj T(conj(Yxr(dec_clock x)a _ _ L eq_refl eq_refl eq_refl eq_refl)
(YdD(dec_clock x)a _ _ eq_refl I)))).
Qed.
End Qju.

Module QaKO.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qi7 QiD Qd6 QjY QaLU QGw Qbdr QLW Qasz Qbgi Qas QeL QY QT QU Qm7 Qfq Qb8 Qan QcK QaK QZ Qap QaE Qcw QbQ Qaj Qm4 Qhk QaV QhE Qbr Q2D QMB Qj9 Qsb QsK Qeg QQ QbZ Qer Qab QlB Qai QJ QeR QfY Qac QUk QW4 Qbs Qaa QaG QN QkW Qar QEZ QG QaO Qbm Qae.
Import QavQ Qadp QVG QrT Qwh Qaz QuH Qa6 QbDd.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

Lemma YdwB {F}(o s t:state 64 F)ev rec msg:
Yl t=Yl s ->qbb o ev rec s /\Yj s msg 32=Yj o msg 32 ->
qbb o ev rec t /\Yj t msg 32=Yj o msg 32.
Proof.
intros Frame(Q & Eq);split;[exact(YgC o s t ev rec Frame Q)|].
unfold Yj;rewrite(f_equal memory Frame:memory t=memory s);exact Eq.
Qed.

Lemma Ydau {F}(s t o:state 64 F)ev rec stmt fuel r msg:
w2n(msg+n2w 32)%w+8<=scratchStart ->
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaU r ->Yj s msg 32=Yj o msg 32 ->
qbb o ev rec t /\Yj t msg 32=Yj o msg 32.
Proof.
intros Low Check M Fr Gap Q Run Flow Ptr.
split;[exact(Yg97 s t o ev rec stmt fuel r Check M Fr Gap Q Run Flow)|].
destruct(YSY s ev rec _ Fr Gap(proj1(proj1 Q))Low)as(Cls & _ & Cell).
exact(eq_trans(proj2(proj2(YZZ stmt s t ev rec fuel r _ _ Check M Fr Gap Cls Cell Run Flow)))Ptr).
Qed.

Lemma Ygiy {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck:
mapped s ->Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YK3 ck,s)=(None,t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
YfC t tx(YE bs) /\Yfe s t tx msg.
Proof.
intros M(N & Ix & LF & LH)Addr C E Post.
destruct N as(Fr & _).
pose proof LF as((Act & _) & (hp & old & fresh & warm & Lay) & (fl & Rows) & Links).
pose proof Rows as(TA & _).
assert(S168:Yj s ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj s msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
destruct(YcW s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
split.
{ apply(YiI z t _ _ Ft).
refine(YfhQ en z ev bs pl rows n bo arr tx log builder msg fence first _ a(ev+n2w 240)%w c rv Fr
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(proj1(proj2 LF)))
(YiI s en _ _ eq_refl(proj1(proj2(proj1 LH))))M Act S168 S152 eq_refl eq_refl Body). }
destruct(Yd4y s t en z _ _ eq_refl Ft
(YfhR en z ev a(ev+n2w 240)%w c rv Fr M Act S168 eq_refl eq_refl Body))
as[Frame|(entry & fin & ret & Start & End & T & K & V & SetCall)].
- exact(Ygl s t tx msg Frame).
- pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & _).
destruct(Ybg _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre & item & rest & Eq & ((_ & Slot) & _)).
change(Yj s msg 152=Word(Yv item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(YbVn s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ ret
Lay Post _ M Start End T K V SetCall).
right;left;rewrite Eq;apply in_elt.
Qed.

Theorem Yd70 input ctxt s0 k fb T chg(ext:bool)h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(if ext then strlit "code" else strlit "a")(YON ext)(Yv6 ext)[panLang.Var Local(strlit "addr")]T))))) ->
Yd9(effect_function YcE 3)T=true ->
(Yd9(effect_function YcE 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
Yah bs tx ->
reached QG.entry_call start fb h ->
Yna h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
w2n YF<=w2n bs ->
qbb h ev rec t /\Yj t msg 32=Yj h msg 32.
Proof.
intros D start Shape Ct(Cc & Ka & Kc)Order Root Bh U P Run Good Low Sponge.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(YaJP h msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj(proj1(proj1(proj2(proj2(proj2 Bh)))))Sponge). }
assert(Safe:YKO ev(msg+n2w 32)%w).
{ pose proof(proj1(proj1 Bh))as(Floor & Top & _);change scratchEnd with 2965299200 in Top.
split;[intro Same;rewrite Same,Yq in Below by(change(dimword 64)with 18446744073709551616;lia)|];lia. }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Ygil _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r msg 32 Safe Ms S0 Bh Run Good)
as[Done|(u1 & l1 & S1 & M1 & B1 & H1 & R1 & F1)];[exact Done|apply(YdwB h l1 t ev rec msg F1)].
destruct(YeFe _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r msg 32 Safe Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & H2 & A2 & _ & R2 & F2);apply(YdwB h l2 l1 ev rec msg F2).
destruct(YeFd _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r msg 32 Safe Ms S2 B2 R2 Good)
as[Done|(u3 & l3 & c & S3 & M3 & B3 & H3 & Loc3 & R3 & F3)];[|apply(YdwB h l3 l2 ev rec msg F3)].
{ exact(conj(proj1 Done)(eq_trans(proj2 Done)(eq_trans H2 H1))). }
pose proof(eq_trans H3(eq_trans H2 H1))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(Ydau u3 l3 h ev rec chg 2 _ msg Below Cc M3 Fr Gap I3 E Lf Slot3). }
destruct(Ydau u3 u4 h ev rec chg 2 None msg Below Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4 & Slot4).
pose proof(Yqa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in *;rewrite(YeV _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(YSX u4 l3 o M4 E5 Good). }
destruct(YbtV u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5 & _).
destruct(Ygiy u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 RM5)as(Cache & Slot5 & _).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
destruct(YhH _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yv6 ext)=Some([(strlit "addr",One)],(Yz7 ext,YON ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(Yv6 ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yhw(Yv6 ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YdwB h last l3 ev rec msg Ft).
pose proof(YgC h u5 en ev rec eq_refl I5)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:YdQ en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(YfL en bs tx _(YdD u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct ext.
{ assert(RmEn:=Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5).
pose proof(Qaa.Yn _ _ _ _ _ _ Root In)as Visit.
pose proof(YdD u5 en _ _ eq_refl Idx5)as Reads.
pose proof(Yb2z input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
Visit U P ltac:(lia)Sponge Fr Gap Ien RmEn Reads Order Kaddr Key Body)as Iz.
pose proof(proj1(YdO2 input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D
Visit U P ltac:(lia)Sponge RmEn(YiI u5 en _ _ eq_refl Cache)Reads Order Kaddr
ltac:(rewrite Off;change(w2n Yy)with scratchStart;lia)
ltac:(rewrite Off;change(dimword 64)with 18446744073709551616;lia)Body))as Kept.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(Ydau u6 last h ev rec T 3 r msg Below Ct(path_mapped _ _ _ _ Ms Next)Fr Gap
(YgC h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))). }
pose proof(YbZQ input ctxt s0 k en z h ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
pose proof(YaSV input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)Sponge _ Kp Kb Kaddr
(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5))as Records.
pose proof(proj1(proj2 Records))as Kept.
exact(Ydau u6 last h ev rec T 3 r msg Below Ct(path_mapped _ _ _ _ Ms Next)Fr Gap
(YgC h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))).
Qed.

Theorem Ykzx input ctxt s0 k lower(a u:S)ev rec op
bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->(op=49 \/op=63 \/op=59) ->
eval a Yan=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaw a ev rec ->Yab a ev ->YG ev ->w2n rec+104<=w2n ev ->
YlD bs pl rows n bo arr tx log builder msg fence first a ->
Yqc a ->w2n YF<=w2n bs ->Yj u msg 32=Yj a msg 32.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap(e & rr & aa & ak & _ & _ & _ & L)Core Sponge.
pose proof L as((E0 & R0 & _) & Rm & _).
pose proof St as((A & B & _) & _).
unfold YD in E0,A;rewrite A in E0;injection E0 as <-;rewrite B in R0;injection R0 as <-.
pose proof(Yiw a _ _ _ _ _ _ _ _ _ _ _ _ Rm Core)as LH.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(YaJP a msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj Rm Sponge). }
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op Yz4)by(destruct Which as[->|[->| ->]];cbn;tauto).
destruct(YSY a ev rec _ Fr Gap St Below)as(_ & Hand & _).
pose proof(Ycz a ev rec St)as Floor0.
refine(YTS Yz a a u ev rec op _ Byte(reached_root _ _)Fetch M Fr Gap Floor0 Hand _ Run).
intros h t r At E Body Good.
assert(Bh:Yna h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YQD h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t /\Yj t msg 32=Yj h msg 32).
{ pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof Rm as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
assert(Ch:Yd9(effect_function YcE 2)YjM=true /\
keeps_local(strlit "addr")YjM=true /\keeps_local(strlit "c")YjM=true)by(vm_compute;repeat split;reflexivity).
destruct Which as[->|[->| ->]].
- exact(Yd70 input ctxt s0 k _ YCA YjM false h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_balance_shape(proj1 account_tails_checked)Ch Order Site Bh U P Body Good ltac:(lia)Sponge).
- exact(Yd70 input ctxt s0 k _ hash_tail YjM false h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodehash_shape(proj2 account_tails_checked)Ch Order Site Bh U P Body Good ltac:(lia)Sponge).
- destruct size_checks as(Ct & Cc & Ka & Kc).
exact(Yd70 input ctxt s0 k _ size_tail YBq true h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodesize_shape Ct(conj Cc(conj Ka Kc))Order Site Bh U P Body Good ltac:(lia)Sponge). }
destruct Final as(((Stack & Obs) & Buf) & Slot).
refine(YVx t ev rec _ _ Below Stack _).
unfold Yj in Slot;rewrite(f_equal memory E:memory h=memory a)in Slot.
exact Slot.
Qed.
End QaKO.

Module Qbr6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Q0R Q7K Qom QeL QT Qon Qap QbQ QaiY QaV Qbr Q2D Qj9 Qsb QQ Qab Qao QJ Qbv Qag QN QkW Qam.
Import QY QZ.
Import QaKO QLW Qac Qd6 Qer.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

 
Definition YaUa(ev msg ptr:word 64)off :=
(ptr=ev /\off=112) \/ (ptr=msg /\off=32 /\w2n(msg+n2w 32)%w+8<=scratchStart).

Lemma YfHc ev msg ptr off:
YG ev ->YaUa ev msg ptr off ->YKO ev(ptr+n2w off)%w.
Proof.
intros(Floor & Top & _)Which;change scratchEnd with 2965299200 in Top.
assert(E:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)
by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct Which as[(-> & ->)|(-> & -> & Low)].
- split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !E in Same by lia|rewrite E by lia];lia.
- split;[intro Same;rewrite Same,E in Low by lia|];lia.
Qed.
Lemma Yeu2 {F}(o s t:state 64 F)ev rec ptr off:
Yl t=Yl s ->qbb o ev rec s /\Yj s ptr off=Yj o ptr off ->
qbb o ev rec t /\Yj t ptr off=Yj o ptr off.
Proof.
intros Frame(Q & Eq);split;[exact(YgC o s t ev rec Frame Q)|].
unfold Yj;rewrite(f_equal memory Frame:memory t=memory s);exact Eq.
Qed.

Lemma YcCf {F}(s t o:state 64 F)ev rec stmt fuel r msg ptr off:
YaUa ev msg ptr off ->
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaU r ->Yj s ptr off=Yj o ptr off ->
qbb o ev rec t /\Yj t ptr off=Yj o ptr off.
Proof.
intros[(-> & ->)|(-> & -> & Low)].
- exact(YaRW s t o ev rec stmt fuel r).
- exact(Ydau s t o ev rec stmt fuel r msg Low).
Qed.
End Qbr6.

Module Qclk.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.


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
Import Qd6 Qbe QjY Qbnj Qas QU QaV QMB Qj9 Qsb QSV QxX QQ QQy Qgf Qab Qrq QJ Qac Qag QN.
Import Q2D QLW QY Qap QZ.
Import Qbr6.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Lemma Ydop {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r ptr ofs:
YaUa ev msg ptr ofs ->
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yaf r ->
(qbb o ev rec t /\Yj t ptr ofs=Yj s ptr ofs) \/
exists u last w,reached body start q u /\mapped u /\Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
Yj u ptr ofs=Yj s ptr ofs /\locals u=locals s |+ (key,w) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Watch Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
destruct(YhH body start s t key sh _[]q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Slot:Yj z ptr ofs=Yj s ptr ofs).
{ pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
apply(proj2(YZU s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)).
exact(YfHc ev msg ptr ofs Fr Watch). }
assert(Se:YcE(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(YTY body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(YgC o z t ev rec Ft Iz)|unfold Yj;rewrite(f_equal memory Ft:memory t=memory z);exact Slot]].
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:Yw5 s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Yrh(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YV9 s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(YYa s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(YP6 _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj eq_refl(conj Tail Ft)))]]].
exact(conj N(conj(YgC o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma Ydou {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh f es q r ptr ofs:
YaUa ev msg ptr ofs ->
arithmetic_reader 5 f=true ->
mapped start ->reached body start(panLang.DecCall key sh f es q)s ->
Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->Yaf r ->
(qbb o ev rec t /\Yj t ptr ofs=Yj s ptr ofs) \/
exists u last w,reached body start q u /\mapped u /\Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
Yj u ptr ofs=Yj s ptr ofs /\locals u=locals s |+ (key,w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Watch Ar Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.

destruct(YhH body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=fun y:state 64 F=>Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b y /\Yj y ptr ofs=Yj s ptr ofs).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx(B & P);split;[exact(YbtU o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx B)|unfold Yj;rewrite(f_equal(@fst _ _)Ex:memory y=memory x);exact P]).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Bs eq_refl)Entry Body Fl0)as(Qz & Slot).
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
- right;exists(set_var key v(set_locals(locals s)z)),last,v.
exact(conj Next(conj(path_mapped _ _ _ _ Mst Next)(conj(YQD o z(set_var key v(set_locals(locals s)z))ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)(conj Slot(conj eq_refl(conj Tail Ft)))))).
- left;split;[exact(YgC o z t ev rec Ft(proj1(proj2 Qz)))|unfold Yj;rewrite(f_equal memory Ft:memory t=memory z);exact Slot].
Qed.

Theorem Yh9i {F}(h t:state 64 F)q r ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ptr ofs:
YaUa ev msg ptr ofs ->
mapped h ->Yna h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
evaluate(copy_bindings q,h)=(r,t) ->Yaf r ->
(qbb h ev rec t /\Yj t ptr ofs=Yj h ptr ofs) \/
exists u last c,reached(copy_bindings q)h q u /\mapped u /\Yna h ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
Yj u ptr ofs=Yj h ptr ofs /\Ya u(strlit "addr")(ev+n2w 240)%w /\Ya u(strlit "acc")c /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Watch Ms Bh Run Good.
pose proof(YfHc ev msg ptr ofs(proj1(proj1 Bh))Watch)as Safe.
set(Post:=fun t:state 64 F=> (qbb h ev rec t /\Yj t ptr ofs=Yj h ptr ofs) \/
exists u last c,reached(copy_bindings q)h q u /\mapped u /\Yna h ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
Yj u ptr ofs=Yj h ptr ofs /\Ya u(strlit "addr")(ev+n2w 240)%w /\Ya u(strlit "acc")c /\
evaluate(q,u)=(r,last) /\Yl t=Yl last).
change(Post t).
assert(Back:forall x y,Yl y=Yl x ->Post x ->Post y).
{ intros x y Frame[Done|(u & last & c & A & M & I & Ptr & D & C & E & Eq)].
- left;exact(Yeu2 h x y ev rec ptr ofs Frame Done).
- right;exists u,last,c;exact(conj A(conj M(conj I(conj Ptr(conj D(conj C(conj E(eq_trans Frame Eq)))))))). }
pose proof(reached_root(copy_bindings q)h)as S0.
unfold copy_bindings in S0,Run.
destruct(Ydop _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S0 Bh Run Good)
as[Done|(u1 & l1 & v1 & S1 & M1 & B1 & P1 & L1 & R1 & F1)];[left;exact Done|].
apply(Back _ _ F1).
destruct(YeFe _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r ptr ofs Safe Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & P2 & A2 & _ & R2 & F2).
apply(Back _ _ F2).
rewrite P1 in P2.
destruct(Ydop _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S2 B2 R2 Good)
as[Done|(u3 & l3 & v3 & S3 & M3 & B3 & P3 & L3 & R3 & F3)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P2))|].
apply(Back _ _ F3).
rewrite P2 in P3.
destruct(Ydop _ h u3 l3 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S3 B3 R3 Good)
as[Done|(u4 & l4 & v4 & S4 & M4 & B4 & P4 & L4 & R4 & F4)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P3))|].
apply(Back _ _ F4).
rewrite P3 in P4.
destruct(Ydop _ h u4 l4 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S4 B4 R4 Good)
as[Done|(u5 & l5 & v5 & S5 & M5 & B5 & P5 & L5 & R5 & F5)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P4))|].
apply(Back _ _ F5).
rewrite P4 in P5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(Ydou _ h u5 l5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "sat_word")_ _ r ptr ofs Watch Ar6 Ms S5 B5 R5 Good)
as[Done|(u6 & l6 & v6 & S6 & M6 & B6 & P6 & L6 & R6 & F6)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P5))|].
apply(Back _ _ F6).
rewrite P5 in P6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(Ydou _ h u6 l6 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "words_of")_ _ r ptr ofs Watch Ar7 Ms S6 B6 R6 Good)
as[Done|(u7 & l7 & v7 & S7 & M7 & B7 & P7 & L7 & R7 & F7)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P6))|].
apply(Back _ _ F7).
rewrite P6 in P7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(Ydou _ h u7 l7 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "extend_memory_cost1")_ _ r ptr ofs Watch Ar8 Ms S7 B7 R7 Good)
as[Done|(u8 & l8 & v8 & S8 & M8 & B8 & P8 & L8 & R8 & F8)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P7))|].
apply(Back _ _ F8).
rewrite P7 in P8.
destruct(YeFd _ h u8 l8 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r ptr ofs Safe Ms S8 B8 R8 Good)
as[Done|(u9 & l9 & v9 & S9 & M9 & B9 & P9 & L9 & R9 & F9)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P8))|].
apply(Back _ _ F9).
rewrite P8 in P9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(Ydou _ h u9 l9 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "add_sat")_ _ r ptr ofs Watch Ar10 Ms S9 B9 R9 Good)
as[Done|(u10 & l10 & v10 & S10 & M10 & B10 & P10 & L10 & R10 & F10)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P9))|].
apply(Back _ _ F10).
rewrite P9 in P10.
right;exists u10,l10,v9;split;[exact S10|split;[exact M10|split;[exact B10|split;[exact P10|]]]].
split.
- unfold Ya in *.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat(rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
unfold Ya;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.
End Qclk.

Module Qcll.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qasz Qas QY QT Qpd QU QcK QZ QbQ QMB Q5u Qsb Qeg QyH QQ QeR QfY Qag Qbs QnA QN QkW Qar Qcd Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Lemma YdDK {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck:
Y7 s ->mapped s ->Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YK3 ck,s)=(None,t) ->
locals t=locals s /\Y7 t /\(forall i,i<280 ->Yj t ev i=Yj s ev i) /\(Yab s ev ->Yab t ev) /\exists aa ak,Yna o ev rec bs pl rows n bo arr tx log builder msg fence first aa ak t.
Proof.
intros Arena M Live Addr C E.
destruct Live as(N & Ix & LF & LH).
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
assert(Setup:YfD s ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct(YeK s ev rec(proj1(proj1 Ix)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & _ & Le & _).
rewrite T in Top;injection Top as <-;exists fp,top;auto.
- split;[exact(proj1 LF)|split;[exact(proj2(proj2(proj2 LF)))|exists a,b;exact(proj2 LF)]]. }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(YcW s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(Yxf s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj s ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj s msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
pose proof(proj2(proj2(proj1 LH)))as Idx.
destruct(Yhnm en z o ev rec bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv Gap Fr
(YgC o s en ev rec eq_refl Ix)
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152
(Yhs s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl
(YdD s en _ _ eq_refl Idx)Body)as(I1 & I2 & I3).
split;[exact Loc|].
pose proof(YgC o z t ev rec Ft I1)as Jt.
pose proof(Ynw s en ev rec ev bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Setup)as Se.
destruct(Yhn3 en z ev rec bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w c rv Fr M Se
(lookup_handles_data s en bs pl rows n bo arr tx log builder msg fence first LH eq_refl eq_refl eq_refl)Hi Fit eq_refl eq_refl Body)as(Sz & High & Buf & Hz).
split;[exact(proj1(Ynw z t ev rec ev bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx _)Ft)(f_equal(@memaddrs 64 _)Ft)(f_equal(@be 64 _)Ft)Sz))|].
split.
{ intros i Small;unfold Yj;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z).
apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;lia. }
split;[intros b0;exact(proj2 Jt)|].
destruct Sz as(_ & _ & St & _ & aa & ak & Lz).
exists aa,ak;split;[exact N|split;[exact Jt|split]].
- exact(Yix z t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak Ft(conj St Lz)).
- exact(lookup_handles_data z t bs pl rows n bo arr tx log builder msg fence first Hz
(f_equal(@Yx _)Ft)(f_equal(@memaddrs 64 _)Ft)(f_equal(@be 64 _)Ft)).
Qed.
End Qcll.

Module Qclm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QjY Q0R Qasz Qas QeL QY QU Qau Qcw Qaj Qm4 QaV Qbr Q2D QMB Qj9 Qclk Qcll Qsb Qeg QQ QbZ Qer Qab Qai QJ Qac Qbs Qaa QN QG Qaw.
Import Qbr6 QaKO.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.
Theorem Yh9y input ctxt s0 k q h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ptr ofs:
YaUa ev msg ptr ofs ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->
Yna h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->
(qbb h ev rec t /\Yj t ptr ofs=Yj h ptr ofs) \/
Yy2(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\Y7 u /\
Yna h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak u /\
Yj u ptr ofs=Yj h ptr ofs /\Ya u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros Watch D start Root Bh U P Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(Yh9i h t _ r ev rec bs pl rows n bo arr tx log builder msg fence first a b ptr ofs Watch Ms Bh Run0 Good)
as[Done|(u3 & l3 & c & S3 & M3 & B3 & Ptr3 & A3 & C3 & R3 & F3)];[left;exact Done|].
assert(Ch:Yd9(effect_function YcE 2)Ye6=true /\
keeps_local(strlit "addr")Ye6=true /\keeps_local(strlit "acc")Ye6=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;exact(Yeu2 h l3 t ev rec ptr ofs F3(YcCf u3 l3 h ev rec Ye6 2 _ msg ptr ofs Watch Cc M3 Fr Gap I3 E Lf Ptr3)). }
destruct(YcCf u3 u4 h ev rec Ye6 2 None msg ptr ofs Watch Cc M3 Fr Gap I3 E Logic.I Ptr3)as(I4 & Ptr4).
pose proof(Yqa Ye6 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN Ye6 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(Ye6,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in *;rewrite(YeV _(Ye6,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(Yai5 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YFJ u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya4 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YK2 start u4 lower(strlit "acc")M0(Yad _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YdDK u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
right;split.
{ destruct(YcW u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists YFJ,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite <-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
assert(Keep:Yj u5 ptr ofs=Yj u4 ptr ofs).
{ destruct Watch as[(-> & ->)|(-> & -> & _)].
- exact(High5 112 ltac:(lia)).
- exact(proj1(proj2(Ygiy u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 RM5))). }
exists u5,l3,aa,ak;exact(conj S5(conj M5(conj Arena5(conj B5(conj(eq_trans Keep Ptr4)(conj A5(conj R5 F3))))))).
Qed.
End Qclm.

Module Qcln.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QY QhS QZ QbQ Qxp QMB QpV QdN Ql3 QQ QjM QJ QN QdO QG Qaw.
Import Qbr6.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.
Lemma Ydol {F}(start x t o:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv ptr ofs:
YaUa ev msg ptr ofs ->
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->
Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b x ->
Yab x ev ->Y7 x ->
QJ.entry_call x(strlit "extend_memory")args YcX ls rt ->
evaluate(YcX,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
Yna o ev rec bs pl rows n bo arr tx log builder msg fence first a b t /\
Yab t ev /\Y7 t /\Yj t ptr ofs=Yj x ptr ofs.
Proof.
intros Watch site Cs Root M(N & (Xx & Bf0) & (_ & Links) & Handles)Bf Ba Enter Body.
destruct N as(Fe & Gap);pose proof(conj Fe Gap)as N.
destruct(YEE start x t o site ev rec args YcX ls rt _ Cs Root(conj eq_refl eq_refl)M Fe Gap
(conj Xx(conj Bf Ba))Enter Body Logic.I)as(Xt & Bt & At).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
split.
2:{ split;[exact Bt|split;[exact At|]].
destruct Watch as[(-> & ->)|(-> & -> & Below)];[|exact(Low _ Below)].
unfold Yj;apply Hz;
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;
change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);
rewrite !Yq in * by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact N|split;[exact(conj Xt Bt)|]].
- split;[split;[exact(proj1 Sz)|]|exact(YQG x t bs pl rows n bo arr tx log builder msg fence first Handles K Dom Be Low)].
apply(Yx2 x t bs pl rows n bo arr tx log builder msg fence first ev a b Links K Dom Be Low).
intros off Cases;unfold Yj;apply Hz;
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;
change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);
rewrite !Yq in * by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qcln.

Module QbAi.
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
Import Qi7 Qwh QjY Qas QT QU Qa4g Qape Qan Qaj Qhk Qj9 Qsb QrT QQ QbZ Qa6 Qbp Qab Qai QJ QeR QfY Qaa QaQ0 QaG QN QkW QG Qaz Qam Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.

Import alignment.

Theorem YbJj input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
w2n rec+104<=w2n ev ->qbb o ev rec ex ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YfC ex tx(YE bs) ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall addr,w2n ev<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge Gap Ix RM C Idx Order Addr High Fit Run addr Above.

assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(YhH _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(YgC o ex en ev rec eq_refl Ix)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Idxen:YbS en bs tx)by exact(YdD ex en _ _ eq_refl Idx).
assert(Key:YdQ en bs tx target)by(left;exact(conj High Fit)).
destruct(YfL en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(Y1a input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)RMen _ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia))as Kz.
destruct(Ybfg input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YiI ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(YhH _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yak en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YN1 input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(Ya8Z en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n Yy)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal(@memory 64 _)Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal(@memory 64 _)Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _ => _ end]=>destruct x end;inversion Tail2;subst;
change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.
End QbAi.

Module QbHp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Q0R QaTN Qas QY QT QU Qm7 QhS Qan QZ Qaj QaV QMB Qj9 Qclm Qcln Qsb QbAi Qadp QQ QbZ Qa6 Qab Qai QJ Qac Qag Qbs Qaa QN QG Qet Qam Qaw Qae.
Import Qbr6 QbDd.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.
Theorem YfHg input ctxt s0 k h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ptr ofs:
YaUa ev msg ptr ofs ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in

let fb:=Yh guestFn_op_extcodecopy in
reached QG.entry_call start fb h ->
Yah bs tx ->
Yna h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
(qbb h ev rec t /\Yj t ptr ofs=Yj h ptr ofs) \/
Yy2 fb h ev(strlit "warm_after_charge") /\Yy2 fb h ev(strlit "ext_code_of") /\
(exists u last,reached fb h YzS u /\mapped u /\qbb h ev rec u /\Yj u ptr ofs=Yj h ptr ofs /\
evaluate(YzS,u)=(r,last) /\Yl t=Yl last).
Proof.
intros Watch D start fb Root Order Bh Sponge U P Run Good Low.
pose proof Bh as(N & _).
destruct N as(Fr & Gap).
destruct(Yh9y input ctxt s0 k YyH h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b ptr ofs Watch
D Root Bh U P Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Ba & Bx & Ptrx & Addr & Rx & F)].
{ left;exact Done. }
unfold YyH in S,Rx.
destruct(Ykt _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(Y7v x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YGi x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(YcW x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
destruct(Ydol start x y h ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ptr ofs Watch
C Hit M Bx(proj2(proj1(proj2 Bx)))Ba Ent Eval)as(By & Bfy & Bay & Ptry).
pose proof(YQD h y u5 ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y7 u5)by(unfold Y7,YaL in *;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yej y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(YhH _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & fin & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(YQD h u5 en ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & Ien & _ & (RMen & Cache & Idx) & _).
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Yn _ _ _ _ _ _ Root In)as HitCode.
destruct(Yago input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
HitCode U P ltac:(lia)Sponge Fr Gap Ien RMen Idx Order Kaddr(or_introl(conj Hi Fit))Body)as(Iz & Upper).
assert(Ptrz:Yj z ptr ofs=Yj en ptr ofs).
{ destruct Watch as[(-> & ->)|(-> & -> & _)];[exact Upper|].
exact(proj1(YdO2 input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _
D HitCode U P ltac:(lia)Sponge RMen Cache Idx Order Kaddr Hi Fit Body)). }
pose proof(YbJj input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
HitCode U P ltac:(lia)Sponge Gap Ien RMen Cache Idx Order Kaddr Hi Fit Body)as Cells.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;apply Cells.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
assert(Ptr5:Yj u5 ptr ofs=Yj h ptr ofs).
{ unfold Yj;rewrite(f_equal memory Frame:memory u5=memory y);exact(eq_trans Ptry Ptrx). }
exists u,fin;exact(conj Next(conj(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)
(conj(YgC h z u ev rec eq_refl Iz)(conj(eq_trans Ptrz Ptr5)(conj Tail(eq_trans F Ft)))))).
Qed.
End QbHp.

Module QbHq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Q0R Q7K Qom QeL QT Qon Qap QbQ QaiY QaV Qbr Q2D Qj9 Qsb QQ Qab Qao QJ Qbv Qag QN QkW Qam.
Import QY QZ.
Import Qbr6.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.
Lemma Yh9p {F}(x z h:state 64 F)ev rec args p ls rt r msg ptr ofs:
YaUa ev msg ptr ofs ->
panSem.code x=Yi ->YG ev ->w2n rec+104<=w2n ev ->qbb h ev rec x ->
copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->qbb h ev rec z /\Yj z ptr ofs=Yj x ptr ofs.
Proof.
intros Watch Cy Fr Gap(Bank & Buf)Span En Body Flow.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(YjP _(Yju 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(Yafh x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Buf as(fp & Fp & Base & Len & Cap).
destruct(YeK x ev rec(proj1 Bank))as(sp & Top & _ & Bound).
destruct(proj1(proj1 Bank))as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
split.
2:{ unfold Yj;apply W;destruct Watch as[(-> & ->)|(-> & -> & Low)];[right|left;lia].
pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YBb h x z ev rec Fr Gap _ _ Bank Buf).
- intros k _;rewrite G;reflexivity.
- intros addr A;apply W;right;lia.
Qed.

Lemma YfHr {F}(x z h:state 64 F)ev rec r msg ptr ofs:
YaUa ev msg ptr ofs ->
mapped x ->YG ev ->w2n rec+104<=w2n ev ->qbb h ev rec x ->Yj x ptr ofs=Yj h ptr ofs ->
(forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->
Yab u ev ->copy_span u ev args) ->
evaluate(YzS,x)=(r,z) ->Yaf r ->qbb h ev rec z /\Yj z ptr ofs=Yj h ptr ofs.
Proof.
intros Watch M Fr Gap B Ptr0 Span Run Good.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun y:state 64 F=>qbb h ev rec y /\Yj y ptr ofs=Yj h ptr ofs).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t)
by(intros s t E _ _(H & Ptr);split;[exact(YoF h s t ev rec E H)|unfold Yj;rewrite(f_equal(@fst _ _)E:memory t=memory s);exact Ptr]).
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yd9 Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcC copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Ptr)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(Yh9p u y h ev rec args p ls rt o msg ptr ofs Watch(proj1(path_mapped _ _ _ _ M At))Fr Gap I
(Span site args u At Here(proj2 I))Entry Body Flow)as(Q & Eq);exact(conj Q(eq_trans Eq Ptr)). }
pose proof(YtX copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(Ykt _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o & E & ->)|(y & E & S & R)].
- exact(Guard _ _(reached_root _ _)(conj B Ptr0)E Lf).
- destruct(Guard _ _(reached_root _ _)(conj B Ptr0)E Logic.I)as(Q & Ptr).
exact(YcCf y z h ev rec copy_pc 3 r msg ptr ofs Watch ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M S)
Fr Gap Q R Lf Ptr).
Qed.
End QbHq.

Module Qaz5.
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
Import BBCopy Qa4j Qa5u Qb8 QaK Qap QbQ Qaj QuH Qaup QRc QMB Qj9 QbHp QbHq Qsb QQ QbZ Qbp Qab Qai QJ Qaa QN QZO QEZ QG.
Import QT Q2D QY QaV QW4 QVO Qfq Qac.
Import Qel Qan Qbr6 QiD QlB QUk Qeg Qgf QaE.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Theorem YfG7 input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ptr ofs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(n2w 60)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaw a ev rec ->Yab a ev ->YG ev ->w2n rec+104<=w2n ev ->
YdU a ->Yg2 a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ->
Yee a bs pl rows n bo arr tx log builder msg fence first ->YaUa ev msg ptr ofs ->qbb a ev rec u /\Yj u ptr ofs=Yj a ptr ofs.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready L LH Watch.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In 60 Yz4)by(cbn;tauto).
assert(Handler:forall h t r,reached Yz a(Yh(Ytm 60))h ->
Yl h=Yl a ->evaluate(Yh(Ytm 60),h)=(r,t) ->Yaf r ->
qbb a ev rec t /\Yj t ptr ofs=Yj a ptr ofs).
{ intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Bh:Yna h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YQD h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t /\Yj t ptr ofs=Yj h ptr ofs).
{ pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(proj1(proj2 L))as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(YPj input ctxt s0 k a D Root)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct(YfHg input ctxt s0 k h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ptr ofs Watch
D Site Order Bh Floor U P Body Good ltac:(lia))as[Done|(Warm & Code & x & last & Visit & Mx & Ix & Ptr & Tail & Frame)].
- exact Done.
- apply(Yeu2 h last t ev rec ptr ofs Frame).
destruct(YfHr x last h ev rec r msg ptr ofs Watch Mx Fr Gap Ix Ptr
(Y49 a ev rec M Fr Gap St Pb Ready h E(Y6A h ev(proj1 Mh)Warm Code)x Visit)
Tail Good)as(Q & Slot);exact(conj Q Slot). }
destruct Final as(((Stack & Obs) & Buf) & Slot);split.
2:{ unfold Yj;rewrite <-(f_equal memory E:memory h=memory a);exact Slot. }
refine(conj(conj Stack _)Buf).
intros q R;rewrite(Obs q R),(f_equal memory E:memory h=memory a);reflexivity.
}
split.
- refine(YcBz a u ev rec 60 Byte Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good;exact(proj1(Handler h t r At E Body Good)).
- assert(Hand:Yen ev rec(ptr+n2w ofs)%w).
{ destruct Watch as[(-> & ->)|(-> & -> & Lo)].
- exact(proj1(proj2(Y4A a ev rec Fr Gap St))).
- exact(proj1(proj2(YSY a ev rec _ Fr Gap St Lo))). }
refine(YTS Yz a a u ev rec 60 _ Byte(reached_root _ _)Fetch M Fr Gap(Ycz a ev rec St)Hand _ Run).
intros h t r At E Body Good.
destruct(Handler h t r At E Body Good)as(((Stack & Obs) & Buf) & Slot).
unfold Yj in Slot;rewrite <-Slot.
destruct Watch as[(-> & ->)|(-> & -> & Lo)].
+ exact(proj2(proj2(Y4A t ev rec Fr Gap Stack))).
+ exact(YVx t ev rec _ _ Lo Stack eq_refl).
Qed.

Theorem YeFf input ctxt s0 k lower(a u:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(n2w 60)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaw a ev rec ->Yab a ev ->YG ev ->w2n rec+104<=w2n ev ->
YdU a ->YPZ a ev rec ->qbb a ev rec u /\Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & aa & ak & L & LH).
exact(YfG7 input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ev 112
D U P Root Fetch Run Low St Pb Fr Gap Ready L LH(or_introl(conj eq_refl eq_refl))).
Qed.

Theorem Yial input ctxt s0 k lower(a u:S)ev rec
bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->YdU a ->
eval a Yan=Some(ValWord(n2w 60)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaw a ev rec ->Yab a ev ->YG ev ->w2n rec+104<=w2n ev ->
YlD bs pl rows n bo arr tx log builder msg fence first a ->
Yqc a ->w2n YF<=w2n bs ->Yj u msg 32=Yj a msg 32.
Proof.
intros D start U P Root Ready Fetch Run Low St Pb Fr Gap(e & rr & aa & ak & _ & _ & _ & L)Core Sponge.
pose proof L as((E0 & R0 & _) & Rm & _).
pose proof St as((A & B & _) & _).
unfold YD in E0,A;rewrite A in E0;injection E0 as <-;rewrite B in R0;injection R0 as <-.
pose proof(Yiw a _ _ _ _ _ _ _ _ _ _ _ _ Rm Core)as LH.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(YaJP a msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj Rm Sponge). }

exact(proj2(YfG7 input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first aa ak msg 32
D U P Root Fetch Run Low St Pb Fr Gap Ready L LH(or_intror(conj eq_refl(conj eq_refl Below))))).
Qed.

Theorem YjsI input ctxt s0 k lower(a u:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(n2w 60)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaw a ev rec ->Yab a ev ->YG ev ->w2n rec+104<=w2n ev ->
YdU a ->YPZ a ev rec ->qbb a ev rec u.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready Head.
exact(proj1(YeFf input ctxt s0 k lower a u ev rec D U P Root Fetch Run Low St Pb Fr Gap Ready Head)).
Qed.
End Qaz5.

Module QdFH.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qfm Qhq Qku Qb2 QwD Qkq QeP Qazr QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qx5 QG QwP QnM Qxs Qu4 Qju Qms QFJ Qv4.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QdFH.

Module QcLm.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QiD QapH Qfm Qkm Qhq Qku Qb2 QwD Qkq QaE QaN Qc6 QaB0 QZr QeP QaNz Qazr QdN QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN QYT Qxj QaCP Qx5 QG QwP QnM Qxs Qu4 Qju QdFH Qms QFJ Qv4 Qayz.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcLm.

Module QdFI.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qfm Qhq Qku Qb2 QwD Qkq QaJl QeP Qazr QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qx5 QG QwP QnM Qxs Qu4 Qju QcLm Qms QFJ Qv4.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QdFI.

Module QdFJ.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qfm Qhq Qku Qb2 QwD Qkq QaJl QeP Qazr QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qx5 QG QwP QnM Qxs Qu4 Qju QcLm Qms QFJ Qv4.
Import QvU QdFI.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QdFJ.

Module QbAj.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qfm BBCall QaLk Qhq BBCopy QvT QsN Qku Qb2 QdA QwD Qkq QaHw QvU QaK Qdi Qa1 Qbj Qca Qak QaB0 QZr QeP Qaz5 Qazr QbE QcB Qa5 QaQ QiT QkF Qai QaH Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN QYT Qxj QaCP Qx5 Qy9 QG Qay QwP QnM Qxs Qu4 Qju QdFJ Qms QFJ Qv4 Qayz Qaw.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QbAj.

Module Qbp2.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qgj Qfm BBCall QaLk Qhq BBCopy QvT Qku Qb2 QdA QwD Qkq QaHw QvU QaK Qdi Qa1 Qbj Qca Qak QeP Qazr QbE QcB Qa5 QaQ QiT QkF Qai QaH Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qx5 Qy9 QG Qay QwP QnM Qxs Qu4 Qju QbAj Qms QFJ Qv4 Qaw.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End Qbp2.

Module QkB.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qgj Qfm BBCall QaLk Qhq BBCopy QvT Qku Qb2 QdA QwD Qkq QaHw QvU QaK Qdi Qa1 Qbj Qca Qak QeP Qazr QbE QcB Qa5 QaQ QiT QkF Qai QaH Qkx Qe6 Qfg Qeo Qxd Qi1 QcY Qxj Qx5 Qy9 QG Qay QwP QnM Qxs Qu4 Qju QbAj Qms QFJ Qv4 Qaw.
Import Qab QQ Qaj QN QJ Qbp2 QaSH QaEH QsN Qac Qb8 Qap.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.

Definition Ybhg(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,Yawu a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,YanH a z /\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,YanG a z /\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,Y3J a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
Y7(dec_clock x) ->List.In(w2n op)(Ydok++YmA) ->~YdU(dec_clock x) ->YbL start y.

Definition YaPd(s:state 64 HostMemory.HostMemory)(ev rec:word 64):=
YdU s ->exists l,YK4(Yl s)ev rec l.
End QkB.

Module QbPC.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qgj Qfm BBCall QaLk Qhq BBCopy QvT Qku Qb2 QdA QwD Qkq QaHw QvU QaK Qdi Qa1 Qbj Qca Qak QeP Qazr QbE QcB Qa5 QaQ QiT QkF Qai QaH Qkx Qe6 Qfg Qeo Qxd Qi1 QcY Qxj Qx5 Qy9 QG Qay QwP QnM Qxs Qu4 Qju QbAj Qms QFJ Qv4 Qaw.
Import Qab QQ Qaj QN QJ Qbp2 QaSH QaEH QsN Qac Qb8 Qap.
Import QkB Qk4.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QbPC.

Module Qclo.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qgj Qfm BBCall QaLk Qhq BBCopy QvT Qku Qb2 QdA QwD Qkq QaHw QvU QaK Qdi Qa1 Qbj Qca Qak QeP Qazr QbE QcB Qa5 QaQ QiT QkF Qai QaH Qkx Qe6 Qfg Qeo Qxd Qi1 QcY Qxj Qx5 Qy9 QG Qay QwP QnM Qxs Qu4 Qju QbAj Qms QFJ Qv4 Qaw.
Import Qab QQ Qaj QN QJ Qbp2 QaSH QaEH QsN Qac Qb8 Qap.
Import QkB Qk4.
Import QbPC QaBq.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End Qclo.

Module Qclp.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qgj QiD QapH Qfm Qhq Qku Qb2 QwD Qkq QvU QaE QaN Qc6 QaB0 QZr QeP Qk4 Qazr QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN QYT Qxj QaCP Qx5 QG Qsq QwP QnM Qxs Qu4 Qju Qbp2 QkB Qclo Qms QFJ Qv4 Qayz.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End Qclp.

Module Qwz.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qgj Qfm BBCall QaLk Qhq BBCopy QvT Qku Qb2 QdA QwD Qkq QaHw QvU QaK Qdi Qa1 Qbj Qca Qak QeP Qazr QbE QcB Qa5 QaQ QiT QkF Qai QaH Qkx Qe6 Qfg Qeo Qxd Qi1 QcY Qxj Qx5 Qy9 QG Qay QwP QnM Qxs Qu4 Qju QbAj Qms QFJ Qv4 Qaw.
Import Qab QQ Qaj QN QJ Qbp2 QaSH QaEH QsN Qac Qb8 Qap.
Import QkB Qk4.
Import QbPC QaBq.
Import Qclj.
Import QbDM.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.

Import Qclp Qsq QbQ QuX Qcc QbS Qj9 Qau QsN.
Definition YbME(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,Yawu a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,YanH a z /\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,YanG a z /\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,Y3J a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
Y7(dec_clock x) ->List.In(w2n op)Ynv ->
forall ev rec tail root stack,YaK x ev rec tail ->Yaw a ev rec ->
nested_frames root stack((ev,rec)::tail) ->Yab a ev ->
qbb a ev rec u \/YS7 start a a u ev rec tail lower /\Yc2T a u(w2n op).
End Qwz.

Module QbY6.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qfm QaRa Qkm Qhq QvT QaRT Qku Qa5Q Qb2 QwD QU Qkq Qb7 Qdh QaN Qej QeP QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qx5 QG QwP QnM Qms Qam Qbnl.
Import QFJ Qbxp QbV Qao QT Qac QtF QaV7 QsN QZh QpV Qbv QaK QKi QaHw Qaj QjR QkZ QQ Qab QvZ Qayz QaB0 QaCP QZr QYT.
Import Qclj.
Import QbDM.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QuH Qaup QNK Qgf QiD Qte QaG Qcj Qjh QaQ QbE Qa5 Qbj Qa1 QdA QaH Qay Qca Qy9 Qdi BBCopy Qak QiT Qb8 Qap.
Import ListNotations.


Import QpW Qadb QSQ QapH Qc6 Qpd.

Import Qask.

Import Qfm BBCall QaLk Qhq BBCopy QvT Qku Qb2 QdA QwD Qkq QaHw QvU QaK Qdi Qa1 Qbj Qca Qak QeP Qazr QbE QcB Qa5 QaQ QiT QkF Qai QaH Qkx Qe6 Qfg Qeo Qxd Qi1 QcY Qxj Qx5 Qy9 QG Qay QwP QnM Qxs Qu4 Qju QbAj Qms QFJ Qv4 Qaw.
Import Qab QQ Qaj QN QJ Qbp2 QaSH QaEH Qac Qb8 Qap.
Import QkB Qk4.
Import QbPC QaBq.
Import Qgj QbQ Qwz QuX Qcc QbS Qj9 Qau QsN QxF Qclh QbZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Definition YgAu(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,Yawu a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,YanH a z /\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,YanG a z /\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,Y3J a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
Y7(dec_clock x) ->List.In(w2n op)[240;241;242;245] ->
forall ev rec tail root stack,YaK x ev rec tail ->Yaw a ev rec ->
nested_frames root stack((ev,rec)::tail) ->Yab a ev ->
qbb a ev rec u \/YS7 start a a u ev rec tail lower /\Yc2T a u(w2n op).
End QbY6.

Module Qclq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe Qh1 QbpH Qcj2 QHj Qxl QY QT Qnv QcK QZ Qap QbV Qp1 QpV QxX QQ QjR QeV Qer Qab QCg Qao Qbv Qag QbA Qj6 QkZ QxF QN Qam Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Prefix.
Context {F:Type}(o:state 64 F)(ev rec:word 64).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev).
Local Abbreviation Entry:=(rjbL o ev rec).
Local Abbreviation Inv:=(fun x=>Entry x /\Yh3 x ev).

Lemma entry_transfer:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Entry x ->Entry z.
Proof. intros x z E _ _;exact(rjbL_data o x z ev rec E). Qed.

Theorem Ygiu(e:state 64 F)stmt bnd extra special suffix:
Yj7 special(effect_function bnd 5)suffix=true ->
(forall f,bnd f=true ->Yx1 f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,bnd f=true ->(Ydv YhZ f=true \/extra f=true) ->YJ site f args ->
YcC stmt e Inv site f args) ->
(forall q,special q=true ->YqI q=false ->
(forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->
YdX stmt e Inv q) ->
YdX stmt e Inv suffix.
Proof.
intros Check Class M Writers Special.
assert(T0:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base & Fits);split;[exact(entry_transfer x z E D B Base)|].
apply(YXB x z ev Fits);intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }
refine(Yzp _ e Inv T0 _(Yoq _ _ Inv T0 bnd _ M 5)M special _ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix & Fits).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ga).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(conj Ix Fits)as Full.
destruct(Class f B)as[Base|[Rd|Ext]].
2:{ exact(reader_invocation _ e Inv f Rd T0 M site args Here x p ls rt r0 z At Full Enter Body Fl). }
2:{ exact(Writers site f args B(or_intror Ext)Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Boundary;rename Base into B.
unfold Yx1 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+ apply bool_decide_spec in Chg;split.
2:{ subst f;apply(YXB x z ev Fits);intros i I;unfold Yj.
apply(Ya2W x z args p ls rt r0 ev(proj1 Mx)Ev Enter Body Fl);
intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
subst f;split.
* exact(YjI _ e o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
* exact(proj2(YuX _ e ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YS9(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybo _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T0 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;split.
2:{ subst f;exact(YgD7 x z ev rec args p ls rt r0 Mx Fr Sx Enter Body Fl Fits). }
subst f;split.
* exact(YjI _ e o ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
* exact(proj2(YuX _ e ev rec M Fr site _ args(or_introl eq_refl)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ apply(YXB x z ev Fits);intros i I;unfold Yj.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_ & Mem).
apply Mem;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
apply(rjbL_write x z o ev rec Fr Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+ exact(Writers site f args Boundary(or_introl Wr)Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At Full Body Fl;destruct(YqI q)eqn:Store.
2:{ exact(Special q Sp Store T0 x r0 z At Full Body Fl). }
destruct Full as(Ix & Fits);clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
split;[exact(YarP x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl)|].
exact(YfZc ev rec Fr Gap x z _ _ r0 Sp(proj1(proj1(proj1(proj1 Ix))))Body Fl Fits).
Qed.

Theorem Ygit(e y:state 64 F)stmt bnd extra special:
(exists k sh args suffix,stmt=DecCall k sh(strlit "stack_pop")args suffix /\

Yj7 special(effect_function bnd 5)suffix=true) ->
(forall f,bnd f=true ->Yx1 f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,bnd f=true ->(Ydv YhZ f=true \/extra f=true) ->YJ site f args ->
YcC stmt e Inv site f args) ->
(forall q,special q=true ->YqI q=false ->
(forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->
YdX stmt e Inv q) ->
Entry e ->evaluate(stmt,e)=(None,y) ->Inv y.
Proof.
intros(key & sh & es & tail & -> & Check)Class M Writers Special Seed Run.
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in *.
pose proof(proj1(proj1 Seed))as St.
refine(YdY1 e y key sh es tail ev rec Entry M Fr St entry_transfer _
(Ygiu e stmt bnd extra special tail Check Class M Writers Special)Seed Run).
assert(Here:YJ stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At Ix Enter Body Fl.
pose proof Ix as((Sx & Ox) & Bf & Ga).
split.
- exact(YjI _ e o ev rec stmt(strlit "stack_pop")es M Fr Gap eq_refl Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(YuX _ e ev rec M Fr stmt _ es(or_introl eq_refl)Here x p ls rt r z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
Qed.

Theorem YgJO(e y:state 64 F)f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
(forall site f args,Ydv YhZ f=true ->YJ site f args ->
YcC(YdN(Yh f0))e Inv site f args) ->
Entry e ->evaluate(YdN(Yh f0),e)=(None,y) ->Inv y.
Proof.
intros Kind M Writers.
refine(Ygit e y _ Yx1(fun _=>false)YqI _ _ M _ _).
- destruct Kind as[->| ->];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros;now left.
- intros site f args _[W|W];[exact(Writers site f args W)|discriminate W].
- intros;congruence.
Qed.
End Prefix.
End Qclq.

Module QcLn.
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
Import SourceSemantics.

Import HostMemory.
Import QbpH QbTz Qafx QoH QY QT QU Qkb QaHw QaTM Qjf Qb8 QaK Qap QbV QbQ QCD Q4k Qj9 QpV Qclq QaM QQ QjR Qbp Qab QoB QaaR Qao QJ Qbv Qac Qag QkZ QxF QiU Qaa QN QG Qet Qaw.
Import Qc6u QbuG.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Theorem Yjp9(start e t:S)f0 ev rec ret:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(YdN(Yh f0))e(rjbL e ev rec)site f args) ->
(forall site f args,Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(YdN(Yh f0))e(fun x=>rjbL e ev rec x /\Yh3 x ev)site f args) ->
Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(Yh f0,e)=(Some(panSem.Return ret),t) ->
exists en mid flag,reached(Yh f0)e(Yh guestFn_generic_call)en /\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\YlW en /\
rjbL e ev rec en /\Yh3 en ev /\(flag=ValWord(n2w 1) ->Yl t=Yl mid) /\
(flag<>ValWord(n2w 1) ->Ydo e t ev rec /\Yab t ev).
Proof.
intros Kind Cs Root M Fe Gap Writers Rooms Sx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(Yj9(Yh f0))=fst(Yj9(YnY op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op & Op & Args).
assert(Cut:prefix_target Yhe[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(Yh f0)))QCD.after_started))
by(destruct Kind as[->| ->];reflexivity).
destruct(Yafs op _ e t ret Op Args Cut M Run)as(pre & en & mid & flag & post & fin & Pre & Data & Inner & Call & Qg & One & Fp & Mp & Tail & End).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(Fit: rjbL e ev rec pre /\Yh3 pre ev).
{ refine(YgJO e ev rec Fe Gap e pre f0 Kind M _ Ie Pre).
intros site f args Wr Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Rooms site f args Wr Ne Here)].
intros x p ls rt r z At(Ix & Fits)Enter Body Fl.
destruct(YgN Yhe _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YEE start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap Ix Enter Body Fl)|].
exact(YbrK start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap
(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits). }
destruct Fit as(Ipre & Fpre).
assert(Fen:Yh3 en ev).
{ apply(YXB pre en ev Fpre);intros;unfold Yj;now rewrite(f_equal fst Data:memory pre=memory en). }
assert(Ien:rjbL e ev rec en)by exact(rjbL_data e pre en ev rec(eq_sym Data)Ipre).
exists en,mid,flag;split;[exact Inner|split;[exact Call|split;[exact Qg|split;[exact Ien|split;[exact Fen|split;[exact One|]]]]]].
intro Rej.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
pose proof Ien as((Sen & Oen) & Ben & _).
destruct(YaJ3 en mid ev rec flag Men Fe Gap Sen Call Rej)as(_ & Bm).
assert(Im:Ydo e mid ev rec)by(split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]).
assert(Ipost:Ydo e post ev rec).
{ apply(YqN e mid post ev rec);[|exact Im].
unfold Yx;rewrite(f_equal(@memory 64 _)Fp:memory post=memory mid),(f_equal(@globals 64 _)Fp:globals post=globals mid);reflexivity. }
pose proof(YLp post fin e ev rec QCD.after_started 1 _ started_tail_checked Mp Fe Gap Ipost Tail Logic.I)as Ifin.
destruct(Ya8c en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call Rej)as(_ & Bmid).
assert(Bpost:Yik post ev rec).
{ apply(YrU mid post ev rec);[|exact Bmid].
unfold Yx;rewrite(f_equal(@memory 64 _)Fp:memory post=memory mid),(f_equal(@globals 64 _)Fp:globals post=globals mid);reflexivity. }
pose proof(Yr8 QCD.after_started post fin ev rec 1 _ started_tail_checked Mp Fe Bpost Tail Logic.I)as Bfin.
assert(Et:Yx t=Yx fin)
by(unfold Yx;rewrite(f_equal(@memory 64 _)End:memory t=memory fin),(f_equal(@globals 64 _)End:globals t=globals fin);reflexivity).
split;[exact(YqN e fin t ev rec Et Ifin)|exact(proj2(YrU fin t ev rec Et Bfin))].
Qed.

Definition YgYm {F}(s z:state 64 F)ev rec:=
exists en mid,reached Yz s(Yh guestFn_generic_call)en /\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
YlW en /\quiet_path s en /\YdOx s en ev /\qbb s ev rec en /\Yh3 en ev /\Yx z=Yx mid.

Theorem YiwO(start s t:S)ev rec op:
(op=244 \/op=250) ->panSem.code start=Yi ->reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w op)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yab s ev ->Y7 s ->
(forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->
Yl e=Yl(YaY s(n2w op)) ->
forall site f args,Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(YdN(Yh f0))e(rjbL e ev rec)site f args) ->
(forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->
Yl e=Yl(YaY s(n2w op)) ->
(forall site f args,Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(YdN(Yh f0))e(fun x=>rjbL e ev rec x /\Yh3 x ev)site f args)) ->
evaluate(Yz,s)=(None,t) ->
(Ydo s t ev rec /\Yab t ev) \/(exists z,YgYm s z ev rec /\t=set_locals(locals s)z).
Proof.
intros Op Cs Root Fetch M Fe Gap Sx Bf Ba WW RR Call.
pose proof(Yis Yz s s t(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w op))=Yi)by exact(proj1 M).
apply(YavM s t ev rec(n2w op)(fun z=>YgYm s z ev rec)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
destruct(YeD3 op Op)as(f0 & Kind & Fb).
assert(Tr:forall h,Yl h=Yl(YaY s(n2w op)) ->
Yx h=Yx s /\mapped h /\Yaw h ev rec /\Yab h ev /\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx HostMemory.HostMemory)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yei s h ev rec MGh Sx)|split;[exact(Yej s h ev MGh Bf)|]]]].
unfold Y7,YaL in *;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YbVj _ s _ z op rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
rewrite Fb in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(Yjp9 start h t' f0 ev rec value Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)(RR h f0 Kind AtH AtG En)Sh Bh Ah HRun)
as(en & mid & flag & Inner & CallG & Qg & Ien & Fits & One & Rej).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+ right;exists rv;split;[reflexivity|].
rewrite F1 in CallG.
exists en,mid;split;[exact(Yn _ _ _ _ _ _ AtH Inner)|].
split;[exact CallG|split;[exact Qg|split]].
{ exists f0,h;exact(conj Kind(conj AtH Inner)). }
split.
{ exact(Yixg op _ s h t' en ev value Op Fb Mh Fe(proj1(proj1 Sx))MGh HRun Inner). }
split.
* destruct Ien as((St & Obs) & Buf & _).
split;[split;[exact St|]|exact Buf].
intros p Watch;rewrite(Obs p Watch),(f_equal fst MGh:memory h=memory s);reflexivity.
* split;[exact Fits|exact(f_equal(@Yx HostMemory.HostMemory)(eq_trans HEnd(One F1)))].
+ left.
destruct(Rej F1)as((St & Ot) & Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(Yei t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yej t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YbDw _ s _ z op exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
rewrite Fb in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(YcqS start h t' f0 ev rec exn Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)Sh Bh Ah HRun)as((St & Ot) & Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(Yei t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(YrU t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
End QcLn.

Module QcLo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QGP Qm7 Qcb3 QaK Qap Qbu Qaj Qag0 QWa QpV QsK QQ Qab Qai Qa8I Qao QJ Qbv Qaa QN QG Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).

Lemma YgMN input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YJ site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->
YaT2(set_locals ls(dec_clock x))) ->
YcC(before_mark mark body)e(has_room o ev rec)site f args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At(Ix & Fits)Enter Body Fl.
split;[exact(YeFk input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)|].
destruct(YrB a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Qaa.Yn _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & target & Floor & Order & RM & Idx & Addr & Key).
destruct Enter as(vs & _ & Found & _).
assert(C:panSem.code x=Yi)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(Ycm8 en z ev Fe Fits(YiGO input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap(conj(proj1 Ien)(proj1(proj2 Ien)))RM Idx Order Addr Key Body)).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(Yhw(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(YkfE input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body Fits).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YaQr en z ex C Body).
Qed.
End QcLo.

Module Qcwh.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qcj QT Qpd Qkb Qadb QSQ Qb8 QaK Qap QbV QCX Qte QQ QbZ QjR Qai Qa8I Qao QJ Qbv Qac Qag QcLo QkZ Qaa QN QG QKi QS2 Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YfSr input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Yi7 op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
let P:=fun v=>YfD v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(YdN(Yh f0))e(Yn0 op)z ->YrM(Yn0 op)z P) ->
Ydv YhZ f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YJ site f args ->
YcC(YdN(Yh f0))e(has_room e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor & Order & Ix & Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YUB f W Ne Nw)as Kind.
refine(YgMN input ctxt s0 k lower a u e e ev rec Yhe _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(YbFZ input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgN Yhe _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End Qcwh.

Module QblW.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import QIX QaB QY QT QU QE7 QcK Qap QaV Qj9 Qsb QsK QQ Qbp Qab Qbq Qa8I Qao QJ Qac QbA QxF Qbs QN Qar QcZ Qhz Qad Qam Qcd Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Theorem warm_address_above {F}(s t o:state 64 F)ev rec r hp addr ret:
YG ev ->w2n rec+104<=w2n ev ->w2n Yy<=w2n rec ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yv r) ->
YaM s hp r ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->
qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->forall a,w2n ev<=w2n a ->memory t a=memory s a.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs & Ps)Run.
set(tab:=Yv r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Yca s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Y8(memory s)ev 168))by apply Ybo.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaB warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(YcW s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[Yf3 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeC s ev 168(Y8(memory s)ev 168)Ev D(Ybo s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
pose proof(YcfI en fin hp r addr(n2w 1)rv(Yhs s en hp r eq_refl eq_refl eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
intros a A;rewrite(f_equal(@memory 64 _)FrT:memory t=memory fin);apply High;lia.
Qed.
Lemma Yd4C {F} root(start o:state 64 F)ev rec site args:
mapped start ->YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "warm_address")args ->
(forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->YabY rec(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached root start site x ->qbb o ev rec x ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->forall a,w2n ev<=w2n a ->memory z a=memory x a.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Seeds x _ ls rt At Enter)as(ev' & r0 & hp & addr & Ev' & S168 & Row & Hp & Lim & Addr & HL).
pose proof Ix as((Sx & _) & _).
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 Sx)).
rewrite Ev in Ev';injection Ev' as <-.
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(YoF o x _ ev rec eq_refl Ix).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(warm_address_above(set_locals ls(dec_clock x))z o ev rec r0 hp addr rv Fe Gap HL Mx Ev S168 Row Hp Lim Addr Ien Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y0x(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
Lemma YhnE {F} root(start o:state 64 F)ev rec site args:
mapped start ->YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "warm_address")args ->
(forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->YabY rec(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached root start site x ->qbb o ev rec x ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Yh3 x ev ->Yh3 z ev.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl Fits.
apply(Ycm8 x z ev Fe Fits).
exact(Yd4C root start o ev rec site args M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl).
Qed.
End QblW.

Module QbT0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QY QT QZ Qap QaV QWa QpV Qa8I QJ Qbv QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).

Definition Ya1D root(e o:S)ev rec site f args:=
forall x p ls rt r z,reached root e site x ->rjbL o ev rec x ->
QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
rjbL o ev rec z /\forall addr,w2n ev<=w2n addr ->memory z addr=memory x addr.

Lemma Yd6L root(e o:S)ev rec site f args:
YG ev ->Ya1D root e o ev rec site f args ->
YcC root e(has_room o ev rec)site f args.
Proof.
intros Fe W x p ls rt r z At(Ix & Fits)Enter Body Fl.
destruct(W x p ls rt r z At Ix Enter Body Fl)as(Iz & High).
exact(conj Iz(Ycm8 x z ev Fe Fits High)).
Qed.

Lemma Yflf root(e o:S)ev rec site f args:
YG ev ->Ya1D root e o ev rec site f args ->
YcC root e(Ya5M o ev rec)site f args.
Proof.
intros Fe W x p ls rt r z At(Ix & Slot)Enter Body Fl.
destruct(W x p ls rt r z At Ix Enter Body Fl)as(Iz & High).
split;[exact Iz|rewrite <-Slot;unfold Yj;apply High].
destruct Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbT0.

Module QcLp.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qa8H Qbe QT QU Qm7 QaK Qap Qap0 Qbu Qaj QbuB Qj9 Qsb QsK QQ QbZ Qbp Qab Qai Qa8I Qao QJ Qbv QxF Qaa QUA QaG QN Qatj QkW QG Qam.
Import QbT0.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Theorem Ygc6 input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YG ev ->w2n rec+104<=w2n ev ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
forall key,account_key_phase true en tx key ->Ya en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->forall a,w2n ev<=w2n a ->memory z a=memory en a.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs & Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(Ya4 _ _ _ _ _ _ _ _ At Whole B)as Tl.

pose proof(YPP en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(account_key_phase_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(YbHt x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.

assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(YaXu input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
intros addr Bnd;apply High;lia.
Qed.
Lemma Yhz4 input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "is_account_alive")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->
Ya1D(before_mark mark body)e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yd9U input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(YrB a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
destruct(YeK x ev rec(proj1(proj1 Ix)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Ygc6 input ctxt s0 k _ z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)U P Body Lz Fe Gap RM key Kp Ka Spen SpLo SpRec
(YoF o x _ ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yhw(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End QcLp.

Module Qccb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcLp Q7M QyJ Qxq Qcj QT Qpd Qkb QSQ Qb8 QaK QZ Qap QbV QCX Qbu Qgx QvG Qte QQ QbZ QjR Qaez Q2s Qai Qa8I Qaf Qao QJ Qbv Qac Qag QcLo Qaa QN QG QS2 Qjh Qaw Qae.
Import QWa QpV QY QbT0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Ygzl(o:S)input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaz 241=f0 ->mapped e ->Yl e=Yl(YaY a(n2w 241)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
let P:=fun v=>YfD v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(Yey 241)e P ->
YJ site(strlit "is_account_alive")args ->
Ya1D(before_mark YbU(Yh f0))e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor & Order & Ix & Handles)Links W1 W2 P Cb Here.
subst f0.
refine(Yhz4 input ctxt s0 k lower a u e o ev rec YbU _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

assert(Tx:lower<=clock x).
{ destruct(YgN YbU _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yaxe input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YVs
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)
as(z & Rz & Tail & Iz).
pose proof(YalZ _ paid_alive_path _ _ _(YN _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfh z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM & _ & Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YVW 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.

Lemma Ygzm input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaz 241=f0 ->mapped e ->Yl e=Yl(YaY a(n2w 241)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
let P:=fun v=>YfD v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(Yey 241)e P ->
YJ site(strlit "is_account_alive")args ->
YcC(before_mark YbU(Yh f0))e(has_room e ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Here.
apply Yd6L;[exact Fe|].
exact(Ygzl e input ctxt s0 k lower a u e f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba Lay Links W1 W2 Cb Here).
Qed.

Lemma YePq input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
let P:=fun v=>YfD v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(Yey op)e P ->
Ydv YhZ f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YJ site f args ->
YcC(before_mark YbU(Yh f0))e(has_room e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor & Order & Ix & Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YUB f W Ne Nw)as Kind.
refine(YgMN input ctxt s0 k lower a u e e ev rec YbU _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(Ya66 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgN YbU _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.

Lemma Yj3s(o:S)input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
let P:=fun v=>YfD v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(Yey op)e P ->
Ydv YhZ f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YJ site f args ->
YcC(before_mark YbU(Yh f0))e(Ya5M o ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor & Order & Ix & Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YUB f W Ne Nw)as Kind.
intros x0 p0 ls0 rt0 r0 z0 At0(Ix0 & Slot)Enter0 Body Fl.
assert(Result:rjbL o ev rec z0 /\Yj z0 ev 112=Yj x0 ev 112).
2:{ exact(conj(proj1 Result)(eq_trans(proj2 Result)Slot)). }
refine(YeFl input ctxt s0 k lower a u e o ev rec YbU _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 Ix0 Enter0 Body Fl).
intros x p ls rt At Enter.
assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(Ya66 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgN YbU _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End Qccb.

Module QbHr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT Qm7 QaK Qap Qbu Qaj QZh QsK QQ Qab QXQ Qai Qa8I Qao QJ Qbv Qaa QN QkW QG Qam QblW.
Import QbT0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).

Lemma Yhnf input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "warm_address")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->YabY rec(set_locals ls(dec_clock x))) ->
Ya1D(before_mark mark body)e o ev rec site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(YalJ input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
exact(Yd4C _ e o ev rec site args Me Fe Gap Here Seeds x p ls rt r z At
(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl).
Qed.
Lemma Yfh8 input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "warm_address")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->YabY rec(set_locals ls(dec_clock x))) ->
YcC(before_mark mark body)e(has_room o ev rec)site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds.
apply Yd6L;[exact Fe|].
exact(Yhnf input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds).
Qed.
Lemma YcxB input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y4d(set_locals ls(dec_clock x))) ->
Ya1D(before_mark mark body)e o ev rec site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Ya7U input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(YrB a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
destruct(YeK x ev rec(proj1(proj1 Ix)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- intros addr A.
exact(YHS input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Lz).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yhw(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
Lemma YdPH input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y4d(set_locals ls(dec_clock x))) ->
YcC(before_mark mark body)e(has_room o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds.
apply Yd6L;[exact Fe|].
exact(YcxB input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds).
Qed.
End QbHr.

Module Qc6v.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbpH QaDU Qxq QY QT Qap QbV Qbu QTs QFp Qp1 QatO QpV Qclq QQ QjR Qab Q3J Qa8I Qao Qbv QN Qam Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Theorem YePv {F}(e y:state 64 F)ev rec f0 bnd:
((f0=guestFn_op_call /\bnd=YRE) \/ (f0=guestFn_op_callcode /\bnd=cc_bnd)) ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,bnd f=true ->(Ydv YhZ f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args ->
YcC(before_mark YbU(Yh f0))e(has_room e ev rec)site f args) ->
rjbL e ev rec e ->evaluate(before_mark YbU(Yh f0),e)=(None,y) ->has_room e ev rec y.
Proof.
intros Kind M Fr Gap Writers.
refine(Ygit e ev rec Fr Gap e y _ bnd YcnM YqI _ _ M _ _).
- destruct Kind as[(-> & ->)|(-> & ->)];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros f B;assert(C:YRE f=true).
{ destruct Kind as[(_ & ->)|(_ & ->)];[exact B|unfold YRE;rewrite B;reflexivity]. }
clear B;rename C into B;unfold YRE,cc_bnd in B;unfold YcnM;rewrite !orb_true_iff in *.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto;
apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
- intros site f args B[Wr|Ext]Here;[exact(Writers site f args B(or_introl Wr)Here)|].
unfold YcnM in Ext;rewrite !orb_true_iff in Ext.
destruct Ext as[[G|A]|C].
+ exact(Writers site f args B(or_intror(or_introl(proj1(bool_decide_spec _)G)))Here).
+ exact(Writers site f args B(or_intror(or_intror(proj1(bool_decide_spec _)A)))Here).
+ apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At(Ix & Fits)En Body Flow.
split;[exact(Ybcs _ e e ev rec site args M Fr Gap Here x p ls rt r0 z At Ix En Body Flow)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
destruct En as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QTs.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A & K & Fw).
pose proof(YF7(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
apply(YXB x z ev Fits);intros i I;unfold Yj;apply Keep;intros j J Eq.
apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;intuition lia.
- intros;congruence.
Qed.
End Qc6v.

Module QaCq.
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
Import SourceSemantics.

Import HostMemory.
Import QaB QbpH Q8v Qaw8 QayA QbTz Qci Qafx QoH Qxq QjN QY QT QU Qkb Qjf Qb8 Qap QbV Qbu QbQ QCD QTs QLv QFp QQu QatO Qj9 QpV QaM QQ QjR Qbp Qab Qc6v Qa8I Qao QJ Qbv Qac Qag QN QG Qaw.
Import QcLl.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Definition paid_ready(h:S)f0 :=
forall pre u tgt,evaluate(before_mark YbU(Yh f0),h)=(None,pre) ->
caller_path YbU tgt u(Yh f0)h ->Yx pre=Yx u ->
YeWP pre u.

Theorem YhXU(start e t:S)ev rec ret:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydv YhZ f ||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(before_mark YbU(Yh guestFn_op_callcode))e(has_room e ev rec)site f args) ->
paid_ready e guestFn_op_callcode ->
Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(Yh guestFn_op_callcode,e)=(Some(panSem.Return ret),t) ->
(Ydo e t ev rec /\Yab t ev) \/
(exists en mid,reached(Yh guestFn_op_callcode)e(Yh guestFn_generic_call)en /\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid /\
has_room e ev rec en /\YbvI e en ev /\Yzd en).
Proof.
intros Cs Root M Fe Gap Writers Ready Sx Bf Ba Run.
destruct cc_cut as(Cut0 & Sh & FT).
destruct(YgP _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u & last & Path & Site & _ & Bind).
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(Hpre:has_room e ev rec pre).
{ refine(YePv e pre ev rec guestFn_op_callcode cc_bnd(or_intror(conj eq_refl eq_refl))M Fe Gap _ Ie Exec).
intros site f args B W Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ intros x p ls rt r z At(Ix & Fits)Enter Body Fl.
destruct(YgN YbU _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YEE start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap Ix Enter Body Fl)|].
exact(YbrK start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap
(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits). }
refine(Writers site f args _ Ne Here).
rewrite !orb_true_iff;destruct W as[H|[->| ->]];try tauto;try discriminate B;vm_compute;tauto. }
destruct Hpre as(Ipre & Fpre).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaB _ _ _ _ _ FT Bind)as(m & IfRun & TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite cc_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->Ydo e t ev rec /\Yab t ev).
{ intros(Bm & Pm).
pose proof(YLp m last e ev rec QCD.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Yr8 QCD.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yx t=Yx last)by exact(f_equal(@Yx _)Exit).
exact(conj(YqN e last t ev rec Et Bl)(proj2(YrU last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YyF)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(YchM u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(YbLI cc_pay _ _ _ _(or_introl eq_refl)(proj1 Mu)SiteB IfRun)as(en & flag & mid & Inner & MGen & Call & SFm & Sm & Addresses).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen & Oen) & Ben & _).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+ right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QCD.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|split;[rewrite Exit,Lm;exact SFm|]]].
assert(MGp:Yx en=Yx pre)by exact(eq_trans MGen(eq_sym Data)).
split;[split;[exact Ien|]|exact(conj(Ygz8 e u en ev 242 _(or_intror eq_refl)M Fe(proj1(proj1 Sx))Path Addresses) (Y1b _ _ e pre u en Exec Inner Data MGp Addresses(Ready _ _ _ Exec Path Data)))].
apply(YXB pre en ev Fpre);intros;unfold Yj;now rewrite(f_equal fst MGp:memory en=memory pre).
+ left.
destruct(YaJ3 en mid ev rec flag Men Fe Gap Sen Call F1)as(_ & Bm).
destruct(Ya8c en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_ & Pm).
assert(Em:Yx m=Yx mid)by exact(f_equal(@Yx _)SFm).
apply Tail;split.
* apply(YqN e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
* exact(proj2(YrU mid m ev rec Em Pm)).
Qed.

Theorem YhTt(start e t:S)ev rec ret:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydv YhZ f ||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(before_mark YbU(Yh guestFn_op_call))e(has_room e ev rec)site f args) ->
paid_ready e guestFn_op_call ->
Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(Yh guestFn_op_call,e)=(Some(panSem.Return ret),t) ->
(Ydo e t ev rec /\Yab t ev) \/
(exists en mid,reached(Yh guestFn_op_call)e(Yh guestFn_generic_call)en /\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid /\
has_room e ev rec en /\YbvI e en ev /\Yzd en).
Proof.
intros Cs Root M Fe Gap Writers Ready Sx Bf Ba Run.
destruct call_cut as(Cut0 & Sh & FT).
destruct(YgP _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u & last & Path & Site & _ & Bind).
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(Hpre:has_room e ev rec pre).
{ refine(YePv e pre ev rec guestFn_op_call YRE(or_introl(conj eq_refl eq_refl))M Fe Gap _ Ie Exec).
intros site f args B W Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ intros x p ls rt r z At(Ix & Fits)Enter Body Fl.
destruct(YgN YbU _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YEE start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap Ix Enter Body Fl)|].
exact(YbrK start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap
(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits). }
refine(Writers site f args _ Ne Here).
rewrite !orb_true_iff;destruct W as[H|[->| ->]];try tauto;try discriminate B;vm_compute;tauto. }
destruct Hpre as(Ipre & Fpre).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaB _ _ _ _ _ FT Bind)as(m & IfRun & TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->Ydo e t ev rec /\Yab t ev).
{ intros(Bm & Pm).
pose proof(YLp m last e ev rec QCD.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Yr8 QCD.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yx t=Yx last)by exact(f_equal(@Yx _)Exit).
exact(conj(YqN e last t ev rec Et Bl)(proj2(YrU last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YyF)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(Ychp u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(YbLI Yum _ _ _ _(or_intror eq_refl)(proj1 Mu)SiteB IfRun)as(en & flag & mid & Inner & MGen & Call & SFm & Sm & Addresses).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen & Oen) & Ben & _).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+ right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QCD.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|split;[rewrite Exit,Lm;exact SFm|]]].
assert(MGp:Yx en=Yx pre)by exact(eq_trans MGen(eq_sym Data)).
split;[split;[exact Ien|]|exact(conj(Ygz8 e u en ev 241 _(or_introl eq_refl)M Fe(proj1(proj1 Sx))Path Addresses) (Y1b _ _ e pre u en Exec Inner Data MGp Addresses(Ready _ _ _ Exec Path Data)))].
apply(YXB pre en ev Fpre);intros;unfold Yj;now rewrite(f_equal fst MGp:memory en=memory pre).
+ left.
destruct(YaJ3 en mid ev rec flag Men Fe Gap Sen Call F1)as(_ & Bm).
destruct(Ya8c en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_ & Pm).
assert(Em:Yx m=Yx mid)by exact(f_equal(@Yx _)SFm).
apply Tail;split.
* apply(YqN e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
* exact(proj2(YrU mid m ev rec Em Pm)).
Qed.
End QaCq.

Module Qc6w.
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
Import SourceSemantics.

Import HostMemory.
Import QayA QoH Qxq QT QU QaTM Qjf Qb8 QaK Qap QbV Qbu Qgx QbQ Qaof QatO Qj9 QpV QQ QjR Qbp QaCq Qa8I Qao QJ Qbv Qac Qag QxF QiU Qaa QN QG Qet Qaw.
Import QcLl.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Definition Yc1e(s z:S)ev rec:=
exists en mid,reached Yz s(Yh guestFn_generic_call)en /\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
Yzd en /\YbvI s en ev /\qbb s ev rec en /\Yh3 en ev /\Yx z=Yx mid.

Theorem Yivn(start s t:S)ev rec:
panSem.code start=Yi ->reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 242)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yab s ev ->Y7 s ->
(forall e,reached Yz s(Yh guestFn_op_callcode)e ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yl e=Yl(YaY s(n2w 242)) ->
forall site f args,(Ydv YhZ f ||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(before_mark YbU(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args) ->
(forall e,reached Yz s(Yh guestFn_op_callcode)e ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yl e=Yl(YaY s(n2w 242)) ->
forall site f args,(Ydv YhZ f ||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(before_mark YbU(Yh guestFn_op_callcode))e(has_room e ev rec)site f args) ->
(forall e,reached Yz s(Yh guestFn_op_callcode)e ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yl e=Yl(YaY s(n2w 242)) ->
paid_ready e guestFn_op_callcode) ->
evaluate(Yz,s)=(None,t) ->
(Ydo s t ev rec /\Yab t ev) \/(exists z,Yc1e s z ev rec /\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW RR Ready Call.
pose proof(Yis Yz s s t(n2w 242)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 242))(strlit "op")(n2w 242)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 242))=Yi)by exact(proj1 M).
assert(Op:242=241 \/242=242 \/242=244 \/242=250)by(right;left;reflexivity).
apply(YavM s t ev rec(n2w 242)(fun z=>Yc1e s z ev rec)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaY s(n2w 242)) ->
Yx h=Yx s /\mapped h /\Yaw h ev rec /\Yab h ev /\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx _)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yei s h ev rec MGh Sx)|split;[exact(Yej s h ev MGh Bf)|]]]].
unfold Y7,YaL in *;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YaiW _ s _ z 242 rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
change(Yaz 242)with guestFn_op_callcode in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(YhXU start h t' ev rec value Cs AtG Mh Fe Gap(RR h AtH AtG En)(Ready h AtH AtG En)Sh Bh Ah HRun)as[(Bw & Pt)|(en & mid & Inner & CallG & SFm & (Ien & Fits) & Operand & Rows)].
+ left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx _)HEnd).
pose proof(Yei t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yej t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+ right;exists rv;split;[reflexivity|].
exists en,mid;split;[exact(Yn _ _ _ _ _ _ AtH Inner)|].
split;[exact CallG|split;[exact Rows|split;[exact(Ygz9 s h en ev MGh Operand)|split]]].
* destruct Ien as((St & Obs) & Buf & _).
split;[split;[exact St|]|exact Buf].
intros p Watch;rewrite(Obs p Watch),(f_equal fst MGh:memory h=memory s);reflexivity.
* split;[exact Fits|exact(f_equal(@Yx _) (eq_trans HEnd SFm))].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YaiV _ s _ z 242 exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
change(Yaz 242)with guestFn_op_callcode in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(YegQ start h t' ev rec exn Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as((St & Ot) & Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx _)HEnd).
pose proof(Yei t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(YrU t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.

Theorem Yivm(start s t:S)ev rec:
panSem.code start=Yi ->reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 241)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yab s ev ->Y7 s ->
(forall e,reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yl e=Yl(YaY s(n2w 241)) ->
forall site f args,(Ydv YhZ f ||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(before_mark YbU(Yh guestFn_op_call))e(rjbL e ev rec)site f args) ->
(forall e,reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yl e=Yl(YaY s(n2w 241)) ->
forall site f args,(Ydv YhZ f ||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(before_mark YbU(Yh guestFn_op_call))e(has_room e ev rec)site f args) ->
(forall e,reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yl e=Yl(YaY s(n2w 241)) ->
paid_ready e guestFn_op_call) ->
evaluate(Yz,s)=(None,t) ->
(Ydo s t ev rec /\Yab t ev) \/(exists z,Yc1e s z ev rec /\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW RR Ready Call.
pose proof(Yis Yz s s t(n2w 241)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 241))(strlit "op")(n2w 241)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 241))=Yi)by exact(proj1 M).
assert(Op:241=241 \/241=242 \/241=244 \/241=250)by(left;reflexivity).
apply(YavM s t ev rec(n2w 241)(fun z=>Yc1e s z ev rec)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaY s(n2w 241)) ->
Yx h=Yx s /\mapped h /\Yaw h ev rec /\Yab h ev /\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx _)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yei s h ev rec MGh Sx)|split;[exact(Yej s h ev MGh Bf)|]]]].
unfold Y7,YaL in *;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YaiW _ s _ z 241 rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
change(Yaz 241)with guestFn_op_call in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(YhTt start h t' ev rec value Cs AtG Mh Fe Gap(RR h AtH AtG En)(Ready h AtH AtG En)Sh Bh Ah HRun)as[(Bw & Pt)|(en & mid & Inner & CallG & SFm & (Ien & Fits) & Operand & Rows)].
+ left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx _)HEnd).
pose proof(Yei t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yej t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+ right;exists rv;split;[reflexivity|].
exists en,mid;split;[exact(Yn _ _ _ _ _ _ AtH Inner)|].
split;[exact CallG|split;[exact Rows|split;[exact(Ygz9 s h en ev MGh Operand)|split]]].
* destruct Ien as((St & Obs) & Buf & _).
split;[split;[exact St|]|exact Buf].
intros p Watch;rewrite(Obs p Watch),(f_equal fst MGh:memory h=memory s);reflexivity.
* split;[exact Fits|exact(f_equal(@Yx _) (eq_trans HEnd SFm))].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YaiV _ s _ z 241 exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
change(Yaz 241)with guestFn_op_call in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(YefI start h t' ev rec exn Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as((St & Ot) & Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx _)HEnd).
pose proof(Yei t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(YrU t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
End Qc6w.

Module QbPD.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qfm QaRa Qkm Qhq QvT QaRT Qku Qa5Q Qb2 QwD QU Qkq Qb7 Qdh QaN Qej QeP QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qx5 QG QwP QnM Qms Qam Qbnl.
Import QFJ Qbxp QbV Qao QT Qac QtF QaV7 QsN QZh QpV Qbv QaK QKi QaHw Qaj QjR QkZ QQ Qab QvZ Qayz QaB0 QaCP QZr QYT.
Import QbY6 QcLn Qcwh Qa8I QblW QsK.
Import Qclj.
Import QbDM.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QuH Qaup QNK Qgf QiD Qte QaG Qcj Qjh QaQ QbE Qa5 Qbj Qa1 QdA QaH Qay Qca Qy9 Qdi BBCopy Qak QiT Qb8 Qap.
Import ListNotations.


Import QpW Qadb QSQ QapH Qc6 Qpd.

Import Qask.

Import Qfm BBCall QaLk Qhq BBCopy QvT Qku Qb2 QdA QwD Qkq QaHw QvU QaK Qdi Qa1 Qbj Qca Qak QeP Qazr QbE QcB Qa5 QaQ QiT QkF Qai QaH Qkx Qe6 Qfg Qeo Qxd Qi1 QcY Qxj Qx5 Qy9 QG Qay QwP QnM Qxs Qu4 Qju QbAj Qms QFJ Qv4 Qaw.
Import Qab QQ Qaj QN QJ Qbp2 QaSH QaEH Qac Qb8 Qap.
Import QkB Qk4.
Import QbPC QaBq.
Import Qgj QbQ Qwz QuX Qcc QbS Qj9 Qau QsN QxF Qclh QbZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLk BBCall Qbu Qxq QxO Q5G Q2s.
Import QxA QaB4.
Import QsK Qbr4 QR9.
Import QbTW QbAe.
Import QbTY Qadc QyJ Qgx QaE Qhk.
Import QXQ Q3P Qaf6 QeD QY QfY.
Import QaeA QblV Qkh.

Import QlB.
 
Import Qjf Qv4 Qccb QbHr QaCq Qc6w QayA.
Definition YfKG(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,Yawu a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,YanH a z /\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,YanG a z /\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,Y3J a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
Y7(dec_clock x) ->List.In(w2n op)[240;245] ->
forall ev rec tail root stack,YaK x ev rec tail ->Yaw a ev rec ->
nested_frames root stack((ev,rec)::tail) ->Yab a ev ->
qbb a ev rec u \/YS7 start a a u ev rec tail lower /\YcjS a u.

Definition YgzM(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,Yawu a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,YanH a z /\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,YanG a z /\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,Y3J a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
Y7(dec_clock x) ->List.In(w2n op)[241;242] ->
forall ev rec tail root stack,YaK x ev rec tail ->Yaw a ev rec ->
nested_frames root stack((ev,rec)::tail) ->Yab a ev ->
forall h,reached Yz a(Yh(Yaz(w2n op)))h ->
Yl h=Yl(YaY a(n2w(w2n op))) ->
QaCq.paid_ready h(Yaz(w2n op)).

Theorem Ykkh input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YbVk start lower ->Ymi start lower ->YcAR start lower ->
YgzM start lower ->YfKG start lower ->YgAu start lower.
Proof.
intros D start U P B AWH GS Ready Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(classic(List.In(w2n op)[241;242]))as[Two|No].
2:{ assert(Cr:List.In(w2n op)[240;245])by(cbn[List.In]in I,No|-*;tauto).
destruct(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena Cr ev rec tail root stack Chain Ex Nest Pb)as[Keep|Pub].
- left;exact Keep.
- right;split;[exact(proj1 Pub)|intros fresh Cur;split].
+ intro Tag;split;[|exact(proj2 Pub)];destruct Cr as[Eq|[Eq|[]]];[left|right];symmetry;exact Eq.
+ split.
2:{ intro Other;exfalso;apply Other;destruct Cr as[Eq|[Eq|[]]];[left|right];symmetry;exact Eq. }
intros _;destruct(proj2 Pub)as(ch & cr & cm & key & _ & C & Tag & _).
rewrite Cur in C;injection C as <-;exact Tag. }
pose proof(Ready head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena Two ev rec tail root stack Chain Ex Nest Pb)as Fund.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Use:(Ydo a u ev rec /\Yab u ev) \/(exists z,Yc1e a z ev rec /\u=set_locals(locals a)z) ->
qbb a ev rec u \/YS7 start a a u ev rec tail lower /\Yc2T a u(w2n op)).
{ intros[Ok|(z & (en & mid & Reach & ReturnG & Rows & Operand & Live & Fits & End) & Exit)].
- left;exact Ok.
- right.
pose proof(Ya4 _ _ _ _ _ _ _ _ Reach Body ReturnG)as Time.
exact(Yf3c(w2n op)input ctxt s0 k lower a en mid u ev rec tail root stack D U P Site Reach Nest
(proj1(proj1 Live))(proj2 Live)Fits
(proj2(proj1 Live))(or_intror Rows)ReturnG(N.le_trans _ _ _ Low Time)
ltac:(rewrite Exit;exact End)ltac:(cbn[List.In]in Two;intuition congruence)Ex ltac:(cbn[List.In]in Two;intuition congruence) (fun _=>Operand)). }
apply Use.
cbn[List.In]in Two;destruct Two as[E241|[E242|[]]].
- symmetry in E241.
assert(Fa:eval a Yan=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaH _ _ _ _(Ycf head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & Seed & Fin & Oth & _).
pose proof(YIg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch
(or_introl E241)ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & RM & Links & Targ).
destruct(YaRz a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(Yqp bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch(or_introl E241))as Core.
pose proof(Yiw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first
(Ycd a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YJR(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(Yivm start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ _ _ Body).
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:241=241 \/241=242)by auto.
pose proof(YPA input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YalJ input ctxt s0 k lower a u e e ev rec YbU _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>Ybia input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Ya7U input ctxt s0 k lower a u e e ev rec YbU _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with
|left Yes=>
let Facts:=Yasm input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Ya9l 241 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YD;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(YGF x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep & Reg);
exact(YKb 241 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycd a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>Yk7 bs tx msg fence first x z addr Reg Key))))
|right No=>Ya7V _(YbvH input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)
end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;subst f.
exact(YePg input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yb5I input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:241=241 \/241=242)by auto.
pose proof(YPA input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(Yfh8 input ctxt s0 k lower a u e e ev rec YbU _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>Ybia input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YdPH input ctxt s0 k lower a u e e ev rec YbU _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with
|left Yes=>
let Facts:=Yasm input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Ya9l 241 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YD;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(YGF x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep & Reg);
exact(YKb 241 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycd a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>Yk7 bs tx msg fence first x z addr Reg Key))))
|right No=>Ya7V _(YbvH input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)
end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;subst f.
exact(Ygzm input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(YePq input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
rewrite E241 in Fund;intros h AtH _ En;exact(Fund h AtH En).
- symmetry in E242.
assert(Fa:eval a Yan=Some(ValWord(n2w 242)))by(rewrite Fetch,<-E242;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaH _ _ _ _(Ycf head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & Seed & Fin & Oth & _).
pose proof(YIg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch
(or_intror E242)ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & RM & Links & Targ).
destruct(YaRz a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(Yqp bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch(or_intror(or_introl E242)))as Core.
pose proof(Yiw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first
(Ycd a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YJR(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(Yivn start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ _ _ Body).
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:242=241 \/242=242)by auto.
pose proof(YPA input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YalJ input ctxt s0 k lower a u e e ev rec YbU _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>Ybia input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Ya7U input ctxt s0 k lower a u e e ev rec YbU _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with
|left Yes=>
let Facts:=Yasm input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Ya9l 242 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YD;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(YGF x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep & Reg);
exact(YKb 242 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycd a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>Yk7 bs tx msg fence first x z addr Reg Key))))
|right No=>Ya7V _(YbvH input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)
end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yb5I input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:242=241 \/242=242)by auto.
pose proof(YPA input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(Yfh8 input ctxt s0 k lower a u e e ev rec YbU _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>Ybia input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YdPH input ctxt s0 k lower a u e e ev rec YbU _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with
|left Yes=>
let Facts:=Yasm input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Ya9l 242 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YD;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(YGF x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep & Reg);
exact(YKb 242 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycd a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>Yk7 bs tx msg fence first x z addr Reg Key))))
|right No=>Ya7V _(YbvH input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)
end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(YePq input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
rewrite E242 in Fund;intros h AtH _ En;exact(Fund h AtH En).
Qed.
End QbPD.

Module Qc6x.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qa8H Qbe QT QU QaQI QbAd Qm7 QaK Qap QFC Qbu Qaj QaiY Qsb QsK QQ QbZ Qbp Qab QXQ Qai Qa8I Qao QJ Qis Qaa QUA QaG QN QkW Qa3 QG Qam.
Import QbY3.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Import alignment.
Theorem YkTI saved input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YG ev ->w2n rec+104<=w2n ev ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
forall key,YFw true en tx key ->Ya en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
YapJ saved o ev rec en ->YapJ saved o ev rec z.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec((Bs & Ps) & Fits).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(Ya4 _ _ _ _ _ _ _ _ At Whole B)as Tl.

pose proof(YPP en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(readable_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(YbHt x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.

assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(YcxG input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(Y3F en _ _(proj1 Men)Whole _(or_introl eq_refl)).
+ exact(Y3F en _ _(proj1 Men)Whole _(or_intror(or_introl eq_refl))).
+ exact(Y3F en _ _(proj1 Men)Whole _(or_intror(or_intror(or_introl eq_refl)))).
+ exact(Y3F en _ _(proj1 Men)Whole _(or_intror(or_intror(or_intror eq_refl)))).
+ rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
split;[|apply(Ybmy saved en _ ev Fe Fits);intros addr Bnd;apply High;lia].
exact(YoF o last _ ev rec eq_refl(YBb o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
Lemma YgYh saved input ctxt s0 k lower(a u h o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "is_account_alive")args ->
YRN(before_mark mark body)h(strlit "is_account_alive")Y4d ->
Yha(before_mark mark body)h(YapJ saved o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrB a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
assert(Ien:YapJ saved o ev rec(set_locals ls(dec_clock x)))by exact(Yfio saved o x _ ev rec eq_refl Ix).
destruct(YeK _ ev rec(proj1(proj1(proj1 Ien))))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YkTI saved input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Yos(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End Qc6x.

Module QdFK.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qa07 QbjN Qcaw Qbdv Qaqv Qaia QT Qa2 QU QbAd QbuC Qap QFC Qaj QaiY QQ QbZ Qab Qai QhJ Qa8I QJ QfY Qac Qag Qaa QaG QN QkW Ql2 QG Qad Qae.
Import QbY3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YcwV saved(o x z:S)ev rec:
Yl z=Yl x ->YapJ saved o ev rec x ->YapJ saved o ev rec z.
Proof. intros E;exact(Yfio saved o x z ev rec(f_equal Yx E)). Qed.

Theorem YiqB saved input ctxt s0 k(s t o:S)ev rec key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deploy_checks s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YG ev ->w2n rec+104<=w2n ev ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YapJ saved o ev rec s ->YapJ saved o ev rec t.
Proof.
intros D start At U P Run Low Fr Gap Key RM I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YamE _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)
as[Eq|(x & y & a & b & r & q & Rx & Ex & Kx & Mark & Ra & Ea & Read & Et)].
{ exact(YcwV saved o s t ev rec Eq I). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycd s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(YaiP x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G & hp & H & Fit).
pose proof(YcwV saved o s x ev rec Ex I)as Ix.
destruct(YeK x ev rec(proj1(proj1(proj1 Ix))))as(sp & Sp & Floor & Cap).
assert(Iy:YapJ saved o ev rec y).
{ destruct Ix as(Ix & Fits).
split.
2:{ refine(Ybmy saved x y ev Fr Fits _);intros addr Hi.
apply(YazT x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n Yy)with scratchStart;lia. }
refine(YBb o x y ev rec Fr Gap _ _(proj1 Ix)(proj2 Ix)).
- intros name In;apply G;unfold Ywm,frame_keys in *;cbn[List.map List.In]in In|-*;tauto.
- intros addr Hi;apply(YazT x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n Yy)with scratchStart;lia. }
pose proof(YcwV saved o y a ev rec Ea Iy)as Ia.
apply(YcwV saved o b t ev rec Et).
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(YbpR input ctxt s0 k a D Root)as(owner & nib & Bs & Nib & Nlo).
pose proof R as(h & old & fresh & warm & Ptr & Al & Lim & Room & Tx & Fm & Mf & End & BG & _).
assert(Ka:forall name,List.In name Ywm ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as <-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[exact Sp|unfold Ywm;cbn[List.map List.In];tauto]. }
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya4 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct Ia as(Ia & Fits).
split.
2:{ refine(Ybmy saved a b ev Fr Fits _);intros addr Hi.
refine(Yc64 input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia)Ha Fit Spa ltac:(lia)U P ltac:(lia)Nib _ Read).
change(w2n Yy)with scratchStart in Lim;lia. }
refine(YBb o a b ev rec Fr Gap _ _(proj1 Ia)(proj2 Ia)).
- intros name In;assert(Cases:List.In name Yb9I \/name=strlit "scratch_ptr").
{ unfold frame_keys in In;unfold Yb9I;cbn[List.map List.In]in In|-*;intuition congruence. }
destruct Cases as[InK| ->].
+ pose proof root_keys_check as All;rewrite List.forallb_forall in All.
exact(YbD _ _(@Yms _ name) (Yh guestFn_ws_storage_root_of) (All name InK)a b _(proj1 Ma)Read).
+ rewrite Spa;exact(Ye9G a b sp q Ma Spa Read).
- intros addr Hi;refine(Yc64 input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia)Ha Fit Spa ltac:(lia)U P ltac:(lia)Nib _ Read).
change(w2n Yy)with scratchStart in Lim;lia.
Qed.
End QdFK.

Module QbPE.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qa07 QT QU QaRi QaQI Qcb5 QbAd QdFK QaK Qap Qbu Qsb QsK QQ QbZ QeV Qab QXQ Qai Qa8I Qaf Qao QJ QfY Qis QxF Qe4 Qnu Qaa QN QkW Qa3 QG Qam.
Import QbY3.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem Yiqx saved input ctxt s0 k(en z o:S)ev rec ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_account_deployable)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YG ev ->w2n rec+104<=w2n ev ->deploy_seed en ->YapJ saved o ev rec en ->YapJ saved o ev rec z.
Proof.
intros D start Visit U P Run Low Fr Gap
(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & target & Sponge & RM & Tk & Bk & Addr) (I & Fits).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.

pose proof(Ya4 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Ycd en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)as Re.
pose proof(Ynf en e _ _ _ _ eq_refl Tk)as Te.
pose proof(Ye0s input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first target
D Root U P ltac:(lia)Sponge Re Te(Ynf en e _ _ _ _ eq_refl Bk)eq_refl Get)as Rm.
destruct(YeK en ev rec(proj1(proj1 I)))as(sp & Sp & Floor & Cap).
pose proof(Ya7T input ctxt s0 k e mid o ev rec value sp lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Fr Gap Re target(or_intror Te)eq_refl Sp Floor Cap(YgC o en e ev rec eq_refl I))as Im.
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
assert(Fit:parent_watch saved mid ev).
{ refine(Ybmy saved en mid ev Fr Fits _);intros addr H.
exact(YHS input ctxt s0 k e mid value addr sp lower bs pl rows n bo arr tx log builder msg fence first
D Root Re target(or_intror Te)eq_refl Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia)). }
apply(YcwV saved o last z ev rec Frame).
pose proof(Ya4 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
exact(YiqB saved input ctxt s0 k x last o ev rec target ret lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Fr Gap Key
(Ycd mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rm)(YcwV saved o mid x ev rec eq_refl(conj Im Fit))).
Qed.

Lemma YgYf saved input ctxt s0 k lower(a u h o:S)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "account_deployable")args ->
YRN(before_mark mark body)h(strlit "account_deployable")deploy_seed ->
Yha(before_mark mark body)h(YapJ saved o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrB a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.

pose proof(Yn _ _ _ _ _ _ Site Rp)as Re.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yiqx saved input ctxt s0 k _ z o ev rec rv lower D Re U P Body Low Fe Gap
(Seeds site args x _ ls rt Here Route Enter)(Yfio saved o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
Qed.
End QbPE.

Module QdFL.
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
Import SourceSemantics.

Import Base.
Import Qbe Qxl QeL Qke QaaD QbAd QAZ Qamf Qap QbV Qbu QFp Qbr Qqw QxX QQ Qab Qao Qag Qis QN Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Ye2K(writers:funname->bool)f:=bool_decide(f=strlit "u256_lt") ||
bool_decide(f=strlit "charge_state_gas") ||writers f.
Definition Ye2O(p:prog 64):=Yc6h p ||match p with panLang.Store a e=>YuS[64;72;184]a e |_=>false end.
Definition YaZx writers:=Yj7 Ye2O(Ye2K writers).
Example room_segments:
YaZx YXj(before_mark gc_m1 Yby)=true /\
YaZx YL5(before_mark gc_m2 Ygs)=true /\
YaZx YRf(before_mark YrQ YcN)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition YdTu {F}(o:state 64 F)ev rec(q:panLang.prog 64)(s:state 64 F)(writers:funname->bool):=
forall site f args,writers f=true ->YJ site f args ->
Yha q s(qroom o ev rec)site f args.

Lemma Ye2L {F}(s t o:state 64 F)ev rec stmt r writers:
YaZx writers stmt=true ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
YdTu o ev rec stmt s writers ->qroom o ev rec s ->evaluate(stmt,s)=(r,t) ->YaU r ->qroom o ev rec t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=qroom o ev rec).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _;exact(Yb7r o x y ev rec E)).

assert(Calls:forall site f args,YDL(Ye2K writers)f=true ->YJ site f args ->Yha stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply YsG;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold Ye2K in B;rewrite !Bool.orb_true_iff in B;destruct B as[[Lt|Cg]|Wg].
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply YsG;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply YsG;exact(YhYI stmt s o ev rec site args M Fr Gap Here).
- exact(W site f args Wg Here). }

refine(Yawx stmt s Q(fun x y=>Yb7r o x y ev rec) (fun p=>Ye2O p || arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Yb7r o x z ev rec(Ydf _(YbP 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold Ye2O in Sp;apply orb_true_iff in Sp as[Rc|Sp].
- apply Ya8C in Rc;subst q.
exact(YkMM x z o ev rec r0 Mx Fr Gap Ix Body Fl).
- destruct q;try discriminate Sp.
exact(YloP x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl).
Qed.
End QdFL.

Module QdFM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaVk QZi QaPZ QbzG Qci Q44 Qke QbPy Qarq Qbu QaM QQ Qbp QJ Qag QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.

Import ListNotations.
Lemma YgBW(s w:S)k sh f args b:
caller_path Yazk Ygs w(DecCall k sh f args b)s ->
exists pc ls rt v mid,QJ.entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\shape_of v=sh /\shape_of v=rt /\
caller_path Yazk Ygs w b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path;inversion Path;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|split;[reflexivity|eassumption]]]]. Qed.

Lemma Yigr(en w:S):
mapped en ->reached Yby en Ygs w ->
exists pre,evaluate(before_mark gc_m1 Yby,en)=(None,pre) /\Yx pre=Yx w.
Proof.
intros M At.
pose proof(sequence_spine_path Yazk YbA7 warming_closed Yby warming_spine en w Ygs(proj1 M)At eq_refl)as Path.
rewrite YbyT in Path.
destruct(Qarq.path_seq _ _ _ _ _ _ Path eq_refl)as(u & Guard & Rest).
destruct(YaMJ _ _ _ _ _ _ _ _ Rest eq_refl)as(cd & E1 & S1 & P1).
destruct(YaMJ _ _ _ _ _ _ _ _ P1 eq_refl)as(empty & E2 & S2 & P2).
destruct(Qarq.path_seq _ _ _ _ _ _ P2 eq_refl)as(y & Clear & P3).
destruct(YaMJ _ _ _ _ _ _ _ _ P3 eq_refl)as(m & E3 & S3 & P4).
destruct(YaMJ _ _ _ _ _ _ _ _ P4 eq_refl)as(v & E4 & S4 & Last).

set(x:=set_var(strlit "sender_address")v(set_var(strlit "msg")m y))in *.
rewrite sender_binding in Last.
destruct(YgBW _ _ _ _ _ _ _ Last)as(p & ls & rt & rv & z & Enter & Run & Sh & Ty & Next).
rewrite YdnY in Next.
destruct(YgBW _ _ _ _ _ _ _ Next)as(b & l & ty & val & t & E & Call & Sh2 & Ty2 & Tail).
set(post:=set_var(strlit "sender")rv(set_locals(locals x)z))in *.
rewrite(proj2 gc_cut1)in Tail.
destruct(Qarq.path_seq _ _ _ _ _ _ Tail eq_refl)as(q & Branch & End).
pose proof(Qarq.YTA _ _ _ _ End eq_refl)as ->.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval _ gc_c1)as[[[word0]| |]|]in Branch;try discriminate Branch.
destruct(negb _)in Branch;[exact(False_rect _(YeZk _ _ Branch))|].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as <-.
refine(YfW gc_m1 gc_t1(set_var(strlit "insufficient")val(set_locals(locals post)t))_ _ _).
rewrite YbyT;unfold post,x.
eapply after_seq;[reflexivity|exact Guard|].
eapply after_dec;[reflexivity|exact E1|exact S1|].
eapply after_dec;[reflexivity|exact E2|exact S2|].
eapply after_seq;[reflexivity|exact Clear|].
unfold sender_read.
eapply after_dec;[reflexivity|exact E3|exact S3|].
eapply after_dec;[reflexivity|exact E4|exact S4|].
rewrite sender_binding.
eapply after_bind;[reflexivity|exact Enter|exact Run|exact Sh|exact Ty|].
rewrite YdnY.
eapply after_bind;[reflexivity|exact E|exact Call|exact Sh2|exact Ty2|].
apply at_mark;reflexivity.
Qed.
End QdFM.

Module QdFN.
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
Import SourceSemantics.

Import Base.
Import HostMemory.
Import Qci Qke QaaD QbY5 QbAd QdFL QXR QAZ Qamf QdFM Qap Qbu QQ Qab QJ QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yiix(en h w o:S)ev rec:
mapped en ->YG ev ->w2n rec+104<=w2n ev ->qroom o ev rec en ->
reached Yby en YcN h ->reached YcN h Yhr w ->
YdTu o ev rec(before_mark gc_m1 Yby)en YXj ->
(forall x,reached Yby en Ygs x ->YdTu o ev rec(before_mark gc_m2 Ygs)x YL5) ->
YdTu o ev rec(before_mark YrQ YcN)h YRf ->
qroom o ev rec w.
Proof.
intros M Fe Gap I Reach Site First Middle Last.
destruct room_segments as(K1 & K2 & K3).
destruct(Yb4o en h YcN(proj1 M)Reach(or_intror eq_refl))as(x & Enter & Path).
destruct(Yigr en x M Enter)as(pre & Run & Data).
pose proof(Yb7r o pre x ev rec(eq_sym Data)
(Ye2L en pre o ev rec _ None YXj K1 M Fe Gap First I Run Logic.I))as Ix.
destruct(YfW _ _ _ _ _ Path)as(mid & Run2 & Data2).
pose proof(Yb7r o mid h ev rec(eq_sym Data2)
(Ye2L x mid o ev rec _ None YL5 K2(path_mapped _ _ _ _ M Enter)
Fe Gap(Middle x Enter)Ix Run2 Logic.I))as Ih.
pose proof(path_mapped _ _ _ _ M Reach)as Mh.
destruct(YfW _ _ _ _ _(Ye98 _ _ _ start_spine_checked(proj1 Mh)Site))as(stop & Run3 & Data3).
exact(Yb7r o stop w ev rec(eq_sym Data3)
(Ye2L h stop o ev rec _ None YRf K3 Mh Fe Gap Last Ih Run3 Logic.I)).
Qed.
End QdFN.

Module Qc6y.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QT QaQI QbAd Qm7 QaK Qap Qbu Qj9 Qsb QsK QQ Qab QXQ Qai Qa8I Qao QJ Qis Qaa QN QkW Qa3 QG Qam QblW.
Import QbY3.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YgYk saved input ctxt s0 k lower(a u h o:S)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "get_account")args ->
YRN(before_mark mark body)h(strlit "get_account")Y4d ->
Yha(before_mark mark body)h(YapJ saved o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route(Ix & Fits)Enter Body Fl.
split;[exact(Ydr8 input ctxt s0 k lower a u h o ev rec mark body site args
D U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl)|].
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrB a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(YoF o x _ ev rec eq_refl Ix).
destruct(YeK _ ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- apply(Ybmy saved x z ev Fe Fits);intros addr A.
exact(YHS input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first
D Re RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Low).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Yos(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End Qc6y.

Module Qc6z.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QXp QbL QaB QY QT QU Qke QbAd QacO QcK Qap Qbu QaiY Qj9 Qsb QsK QQ Qbq QjK Qa8I Qao Qac QbA Qis QxF Qbs QxQ Qi8 QaG QN QkW Qar Qa3 QcZ Qhz Qad Q7j Qae.
Import QbY3.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

 
Theorem YlKB {F} saved(s t o:state 64 F)ev rec r hp addr ret:
YG ev ->w2n rec+104<=w2n ev ->w2n Yy<=w2n rec ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yv r) ->
Ybb s hp r ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->
qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->parent_watch saved s ev ->parent_watch saved t ev.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs & Ps)Run.
set(tab:=Yv r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Yca s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Y8(memory s)ev 168))by apply Ybo.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaB warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(YcW s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[Yf3 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeC s ev 168(Y8(memory s)ev 168)Ev D(Ybo s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
pose proof(YJ9 en fin hp r addr(n2w 1)rv(YGK s en hp r eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
pose proof(YUD en fin _(proj1 Men)SetCall)as G.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
destruct(YBb o s fin ev rec Fr Gap G(fun a A=>High a ltac:(lia))Bs Ps)as(Bf & Pf).
intros Fit;apply(Ybmy saved s t ev Fr Fit).
intros a A;rewrite(f_equal memory FrT:memory t=memory fin);apply High;lia.
Qed.

Lemma YfLp saved(s o:S)ev rec site args:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->YamA s ev ->
YJ site(strlit "warm_address")args ->
Yha(before_mark gc_m2 Ygs)s(YapJ saved o ev rec)site(strlit "warm_address")args.
Proof.
intros M Fe Gap(hp & row & Cell & Ready & Hp & Lim)Here x p ls rt r z Route(Ix & Fits)Enter Body Fl.
split;[exact(YdpZ s o ev rec site args M Fe Gap
(ex_intro _ hp(ex_intro _ row(conj Cell(conj Ready(conj Hp Lim)))))Here x p ls rt r z Route Ix Enter Body Fl)|].
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "warm_address")
[Var Local(strlit "contract_address")])YUb)s site x)in Route.
assert(E:x=s).
{ destruct(Yew _ _ _ _ _ Route)as[[_ E]|[L|(u & _ & L)]];[exact E| |].
- destruct(Ybg4 _ _ _ _ _ _ L)as[[_ E]|(dst & tag & key & h & body & ls' & rt' & exn & u & sh & Eq & _)];[exact E|discriminate Eq].
- exfalso;exact(Yg5 _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
subst x.
destruct Enter as(vs & _ & Look & _).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & _ & Addr & ->).
set(en:=set_locals ls(dec_clock s))in *.
pose proof(proj1(proj1 Ix))as Ex.
destruct(YeK s ev rec Ex)as(sp & _ & Low & High).
assert(HL:w2n Yy<=w2n rec)by(change(w2n Yy)with scratchStart;lia).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YlKB saved en z o ev rec row hp addr rv Fe Gap HL M(proj1(proj1 Ex))Cell
(YGK s en hp row eq_refl Ready)Hp Lim Addr(YoF o s en ev rec eq_refl Ix)Body Fits).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y0x en z ex(proj1 M)Body).
Qed.
End Qc6z.

Module Qcwi.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qke QaaD Qbp0 QbAd QAZ Qamf Qc6x QbPE Qcla QdFN Qc6y Qc6z QaK Qap Qaj QQ Qab Qai QJ Qaa QN QG Qv7 Qbp1.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Lemma YfKV input ctxt s0 k lower(a u e:RunState)ev rec d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->reached Yz a(Ye1 d)e ->
inputs92 d e ev rec ->
(forall en,reached(Ye1 d)e Yby en ->qroom e ev rec en) ->
forall h w,reached(Ye1 d)e YcN h ->reached YcN h Yhr w ->qroom e ev rec w.
Proof.
intros D start U P Site Body Low Fr Gap Rd(G & T).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros Seed h w Rh Rw.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Rd))as Map.
destruct(YaVP d e h(proj1 Map)Rh)as(en & At & Path).
destruct(G en At)as(Get & Inc & Others).
pose proof(Yn _ _ _ _ _ _ Rd At)as R.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site R))as Me.
refine(Yiix en h w e ev rec Me Fr Gap(Seed en At)Path Rw _ _ _).
- intros site f args Name Here;unfold YXj in Name;apply bool_decide_spec in Name;subst f.
exact(YgYk None input ctxt s0 k lower a u en e ev rec gc_m1 Yby site args
D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm & Alive & Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold YL5 in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+ apply bool_decide_spec in W;subst f.
exact(YfLp None s e ev rec site args Ms Fr Gap Warm Here).
+ apply bool_decide_spec in A;subst f.
exact(YgYh None input ctxt s0 k lower a u s e ev rec gc_m2 Ygs site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Alive).
+ apply bool_decide_spec in B;subst f.
exact(YgYf None input ctxt s0 k lower a u s e ev rec gc_m2 Ygs site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Deploy).
- intros site f args Name Here;unfold YRf,YNR in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
+ exact(YhgS None input ctxt s0 k lower a u h e ev rec site args D U P Site
(Yn _ _ _ _ _ _ Rd Rh)Body Low(path_mapped _ _ _ _ Map Rh)Fr Gap Here(proj1(T h Rh))).
+ exact(YgYj None input ctxt s0 k lower a u h e ev rec YrQ YcN site args D U P Site
(Yn _ _ _ _ _ _ Rd Rh)Body Low Fr Gap Here).
Qed.
End Qcwi.

Module QdFO.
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
Import alist.
Import extra.
Import Qa61 QLy QbpH QPl QbjO Qbdw Qaxv QbuE Qan QZ Qap QbY QpV QQ Qab QxF QN Qad Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>YbY x Yc3 Yc2 YF).

Lemma YiSi(x y o:S)ev rec hp stop:
YG ev ->w2n rec+104<=w2n ev ->fresh_output x y hp stop ->
rjbL o ev rec x /\Yh3 x ev ->rjbL o ev rec y /\Yh3 y ev.
Proof.
intros Fe Gap H(I & Fits).
split;[exact(YbZy x y o ev rec hp stop Fe Gap H I)|].
refine(YXB x y ev Fits _).
intros i[-> | ->];apply(fresh_high _ _ _ _ H);
destruct Fe as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof;
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YihG(h:S)ev rec second:
mapped h ->Scratch h ->YG ev ->w2n rec+104<=w2n ev ->
Y1H(creation_prefix second)h(fun x=>rjbL h ev rec x /\Yh3 x ev).
Proof.
intros M Layout Fe Gap.
apply Yasn;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yaa hp size)).
{ destruct I as((_ & _ & h0 & fp & sp & (Hp & _) & _ & Top & _) & _).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
refine(YiSi x z h ev rec hp(Yaa hp size)Fe Gap _ I).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YaUu h en second _ M Layout Visit)as ScratchE.
destruct(YaLU en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind & Dest).
set(e:=set_locals ls(dec_clock en))in *.
refine(YaSR x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo e(Yaa hp size)).
{ change(Yo en(Yaa hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> & _ & ->)|(-> & [(_ & ->)|(_ & ->)])].
- refine(YaRu e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Ya3l e z hp(Yaa hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yaa;apply aligned_align)Room Cap Dest Run).
- exact(Ya3k e z hp(Yaa hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yaa;apply aligned_align)Room Cap Dest Run).
Qed.
End QdFO.

Module QdFP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe Qbih Qc2J QbpH Qaxv QHj Qxl QahJ Qap QpV Qclq QxX QQ Qer Qab Qao QJ Qbv QxF Qaa QN.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Prefix.
Context {F:Type}(o:state 64 F)(ev rec:word 64).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev).
Local Abbreviation Entry:=(rjbL o ev rec).
Local Abbreviation Inv:=(fun x=>Entry x /\Yh3 x ev).

Lemma Yig0(h y:state 64 F)early second:
mapped h ->
(forall site f args,(f=strlit "extend_memory" \/second=false /\f=strlit "get_account") ->YJ site f args ->
YcC(creation_cut early second)h Inv site f args) ->
Y1H(creation_cut early second)h Inv ->
Entry h ->evaluate(creation_cut early second,h)=(None,y) ->Inv y.
Proof.
intros M Writers Pair Seed Run.
assert(Scan:forall n q,Yj7(pair_store second n)(effect_function(YadJ second)5)q=true ->
YdX(creation_cut early second)h Inv q).
{ intros n;induction n as[|n IH].
all:intros q Check.
all:refine(Ygiu o ev rec Fr Gap h(creation_cut early second) (YadJ second)
(fun f=>negb second &&bool_decide(f=strlit "get_account"))_ _ Check _ M _ _).
all:try solve[
intros f B;unfold YadJ in B;rewrite !orb_true_iff in B;
destruct B as[[Core|Rd]|[Ex|Wr]];
[left;apply andb_true_iff in Core;exact(proj1 Core)
|right;left;unfold Yacu in Rd;rewrite !orb_true_iff in Rd;
destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity
|apply bool_decide_spec in Ex;subst f;left;reflexivity
|now right;right]].
all:try solve[
intros site f args B W Here x p ls rt v z Visit;
refine(Writers site f args _ Here x p ls rt v z Visit);
unfold YadJ in B;destruct W as[W|Extra];
[rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B;
apply orb_true_iff in B as[R|R];
[unfold Yacu in R;rewrite !orb_true_iff in R;
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W
|apply orb_true_iff in R as[Ex|Extra];[left;now apply bool_decide_spec in Ex|]]
|];right;apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;auto].
- intros p Sp Off;destruct(YbLL _ _ _ Sp Off)as(fuel & k & size & f & args & tail & Bad & _);discriminate Bad.
- intros p Sp Off Same x v z Visit.
destruct(YbLL _ _ _ Sp Off)as(fuel & k & size & f & args & tail & E & -> & Fill & Next).
injection E as <-.
exact(Pair k size f args tail Fill Same(IH tail Next)x v z Visit). }
destruct(YfKv early second)as(key & sh & es & tail & Shape & Check).
rewrite Shape in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YdaI,h))as[[err|]e]eqn:Guard in Run;[discriminate Run|].
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in *.
assert(Visit:reached(creation_cut early second)h stmt e).
{ rewrite Shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Guard)]. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ydf _(YbP 8)YdaI ltac:(vm_compute;reflexivity)h e _(proj1 M)Guard)as G.
destruct(evaluate_invariants _ _ _ _ Guard)as(D & _ & Bt & _).
pose proof(Qclq.entry_transfer o ev rec)as Tr.
pose proof(Tr h e G D Bt Seed)as Ie.
pose proof(proj1(proj1 Ie))as St.
refine(YdY1 e y key sh es tail ev rec Entry Me Fr St Tr _ _ Ie Run).
2:{ intros u r z At;exact(Scan 2%nat tail Check u r z(Yn _ _ _ _ _ _ Visit At)). }
assert(Here:YJ stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At Ix Enter Body Fl.
pose proof Ix as((Sx & Ox) & Bf & Ga).
split.
- exact(YjI _ e o ev rec stmt(strlit "stack_pop")es Me Fr Gap eq_refl Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(YuX _ e ev rec Me Fr stmt _ es(or_introl eq_refl)Here x p ls rt r z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
Qed.

End Prefix.
End QdFP.

Module Qcwj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbTz QT QaRj Qke Qamg QaKl QdFO Qkb Qan QaK Qap QbY QUu QdFP QpV QQ Qa6 Qab QbHr Qai QJ Qac QxF Qaa QN QG Qv7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Yf5y input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->w2n YF<=w2n bs ->Yah bs tx ->
YbY e Yc3 Yc2 YF ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall en,reached(Ye1 d)e Yby en ->Yh3 en ev.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed en At.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
destruct(YVX d e en(proj1 M)At)as(pre & Run & Frame).
assert(Full:rjbL e ev rec pre /\Yh3 pre ev).
{ refine(Yig0 e ev rec Fr Gap e pre false d M _(YihG e ev rec d M Scratch Fr Gap) (proj1 Seed)Run).
intros site f args[-> | (-> & ->)]Here.
- intros x p ls rt r z At0(Ix & Fits)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At0)as Mx.
destruct(YgN YiY _ _ _ _ _ _ _ _ Root At0 Here)as(site' & Root' & Here').
split;[exact(YEE start x z e site' ev rec args p ls rt r C Root' Here' Mx Fr Gap Ix Enter Body Fl)|].
exact(YbrK start x z site' ev rec args p ls rt r C Root' Here' Mx Fr Gap
(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits).
- refine(YdPH input ctxt s0 k lower a u e e ev rec YiY(Yh guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt Hit Enter.
destruct Seed as(I & (Idx & Target) & _).
exact(Yaje start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap I Idx Target Hit Here Enter). }
change(Yh3(Yl en)ev);rewrite Frame;exact(proj2 Full).
Qed.
End Qcwj.

Module QaCR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe Qh1 QbpH Qcj2 QHj Qxl QY QT Qnv QcK QZ Qap QbV Qp1 QpV QxX QQ QjR QeV Qer Qab QCg Qao Qbv Qag QbA Qj6 QkZ QxF QN Qam Qa7.
Import Qkb QWa Qsb Qbr Qxp QjM QhS Qom QaF QJ QU Qk5 QVO QG Qac Qfq QaV.
Import Qbu QUk Qel Qb8 QhE.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

 
Definition launch_cell {F}(o:state 64 F)ev rec base off(x:state 64 F):=
rjbL o ev rec x /\Yj x base off=Yj o base off.
Definition YPq(ev base:word 64)off :=
(base=ev /\off=112) \/w2n(base+n2w off)%w+8<=scratchStart.

Lemma YbI8 {F}(x:state 64 F)ev rec base off:
YG ev ->w2n rec+104<=w2n ev ->Yaw x ev rec ->
YPq ev base off ->
let a:=(base+n2w off)%w in
Yls ev rec a /\Yen ev rec a /\cellP x ev rec a(memory x a).
Proof.
intros Fe Gap Live[(-> & ->)|Low].
- exact(Y4A x ev rec Fe Gap Live).
- exact(YSY x ev rec _ Fe Gap Live Low).
Qed.

Lemma YiGp {F} base off(start x z o:state 64 F)site ev rec args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->
YG ev ->w2n rec+104<=w2n ev ->YPq ev base off ->rjbL o ev rec x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Yj z base off=Yj x base off.
Proof.
intros Cs Root Here Mx Fe Gap Loc((Sx & Ox) & Bf & Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & Heap).
destruct Loc as[(-> & ->)|Low];[|exact(Heap _ Low)].
unfold Yj;apply Hz;
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;
change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);
rewrite !Yq in * by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma Yjqf {F} base off(x z o:state 64 F)ev rec a e r:
YuS[72;184]a e=true ->YG ev ->w2n rec+104<=w2n ev ->YPq ev base off ->
rjbL o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaU r ->Yj z base off=Yj x base off.
Proof.
intros Sq Fe Gap Loc Ix Run Flow.
pose proof Ix as((Sx & _) & _);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
unfold Yj;apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run))).
change(scratchStart<=w2n ev)in Pf.
intro Same;apply(f_equal(@w2n 64))in Same.
destruct Loc as[(-> & ->)|Low];rewrite !Off in Same by(cbn in In;intuition lia);cbn in In;intuition lia.
Qed.

Theorem YgnF base off(start e o:state 64 HostMemory.HostMemory)f0 ev rec mark bound special q:
Yj7 special(effect_function bound 5)q=true ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->YPq ev base off ->
(forall site f args,bound f=true ->Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(before_mark mark(Yh f0))e(launch_cell o ev rec base off)site f args) ->
(forall site f args,bound f=true ->Yx1 f=false ->YJ site f args ->
YcC(before_mark mark(Yh f0))e(launch_cell o ev rec base off)site f args) ->
(forall p,special p=true ->YqI p=false ->
(forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->launch_cell o ev rec base off x ->launch_cell o ev rec base off z) ->
YdX(before_mark mark(Yh f0))e(launch_cell o ev rec base off)p) ->
YdX(before_mark mark(Yh f0))e(launch_cell o ev rec base off)q.
Proof.
intros Check Cs Root M Fe Gap Loc Writers Other Extra.
set(Q:=launch_cell o ev rec base off).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _(H & Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
refine(Yzp _ e Q T _(Yoq _ _ Q T bound _ M 5)M special _ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct(Yx1 f)eqn:BaseCase.
2:{ exact(Other site f args B BaseCase Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Registered;rename BaseCase into B.
pose proof Full as(Ix & Slot).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold Yx1 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Full Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(YjI _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
split;[exact(conj Bz0(conj Bz Az))|].
destruct(YbI8 x ev rec base off Fe Gap Sx Loc)as(Clear & _ & S).
exact(eq_trans(proj2(proj2(YBk _ e ev rec _ _ M Fe Gap Clear site(strlit "charge_gas")args eq_refl Here x p ls rt r0 z At S Enter Body Fl)))Slot).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YS9(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybo _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
pose proof(YjI _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
split;[exact(conj Bz0(conj Bz Az))|].
destruct(YbI8 x ev rec base off Fe Gap Sx Loc)as(Clear & _ & S).
exact(eq_trans(proj2(proj2(YBk _ e ev rec _ _ M Fe Gap Clear site(strlit "stack_pop")args eq_refl Here x p ls rt r0 z At S Enter Body Fl)))Slot).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
split.
2:{ rewrite <-Slot;unfold Yj;apply Mem;left;change(scratchStart<=w2n ev)in Pf.
destruct Loc as[(-> & ->)|Low];[rewrite Yq by lia;lia|lia]. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+ destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args Registered Wr Ne Here x p ls rt r0 z At Full Enter Body Fl)].
destruct(YgN mark _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
split.
2:{ exact(eq_trans(YiGp base off start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Loc Ix Enter Body Fl)Slot). }
exact(YEE start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
- intros part CheckPart;destruct(YqI part)eqn:Sp;[|exact(Extra part CheckPart Sp T)].
intros x r0 z At(Ix & Slot)Body Fl;destruct part;try discriminate Sp.
split;[|exact(eq_trans(Yjqf base off x z o ev rec _ _ r0 Sp Fe Gap Loc Ix Body Fl)Slot)].
exact(YarP x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.

Theorem Ygny base off(start e y o:state 64 HostMemory.HostMemory)f0 ev rec r mark bound:
Yj7 YqI(effect_function bound 5)(before_mark mark(Yh f0))=true ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->YPq ev base off ->
(forall site f args,bound f=true ->Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(before_mark mark(Yh f0))e(launch_cell o ev rec base off)site f args) ->
(forall site f args,bound f=true ->Yx1 f=false ->YJ site f args ->
YcC(before_mark mark(Yh f0))e(launch_cell o ev rec base off)site f args) ->
launch_cell o ev rec base off e ->evaluate(before_mark mark(Yh f0),e)=(r,y) ->YaU r ->
launch_cell o ev rec base off y.
Proof.
intros Check Cs Root M Fe Gap Loc Writers Other Ie Run Flow.
refine(YgnF base off start e o f0 ev rec mark bound YqI _ Check Cs Root M Fe Gap Loc Writers Other _
e r y(reached_root _ _)Ie Run Flow).
intros part On Off;congruence.
Qed.

Theorem YknN base off(start e y o:state 64 HostMemory.HostMemory)f0 ev rec r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->YPq ev base off ->
(forall site f args,Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(YdN(Yh f0))e(launch_cell o ev rec base off)site f args) ->
launch_cell o ev rec base off e ->evaluate(YdN(Yh f0),e)=(r,y) ->YaU r ->
launch_cell o ev rec base off y.
Proof.
intros Kind Cs Root M Fe Gap Loc Writers Ie Run Flow.
assert(Check:Yj7 YqI(effect_function Yx1 5)(YdN(Yh f0))=true)
by(destruct Kind as[-> | ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
refine(Ygny base off start e y o f0 ev rec r Yhe Yx1 Check Cs Root M Fe Gap Loc(fun site f args _=>Writers site f args)_ Ie Run Flow).
intros site f args Yes No;rewrite Yes in No;discriminate No.
Qed.
End QaCR.

Module QcLq.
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
Import alist.
Import extra.
Import HostMemory.
Import Arith.Wf_nat.
Import Qbe Qa61 Qbih QLy QPl QbjO Qbdw Qaxv Qxl QY QT QbuE QahJ Qan QZ Qap QbY QUu Qbr QWa QpV QxX QQ Qer Qab Qao QJ Qbv QaCR QN QG Qad Qae QUk QaG Qax Qct QcI Qdg QcG Qd8.
Open Scope N_scope.

Definition YbW0(p:prog 64):bool:=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "compute_contract_address") ||bool_decide(f=strlit "compute_create2_contract_address")
|_=>false end.
Lemma YcjY:
forallb(YaE YbW0 Qct.writer_family)(functions guestAst)=true /\
forall second,YBT(creation_prefix second)=true.
Proof. split;[vm_compute;reflexivity|intros[];vm_compute;reflexivity]. Qed.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>YbY x Yc3 Yc2 YF).


Lemma Yihz(h en:S)second msg f args size b(hp:word 64):
mapped h ->Yahh h msg ->output_callee f size b ->
reached(creation_prefix second)h(panLang.Call(Some(None,None))f args)en ->
Yo en(Yaa hp size) ->w2n hp<=w2n Yy ->
w2n YF<=w2n(msg+n2w 32)%w /\w2n(msg+n2w 32)%w+8<=w2n hp.
Proof.
intros M(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & R & Low)Kind Visit Ptr Top.
destruct R as(q & old & fresh & warm & P & _ & Cap & A & B & C & D & E & _).
assert(Init:YjF(Ykk(w2n msg+176))h)by(exists q;split;[exact P|lia]).
assert(Obs:YbW0(panLang.Call(Some(None,None))f args)=true).
{ destruct Kind as[(_ & -> & _)|(_ & [(-> & _)|(-> & _)])];vm_compute;reflexivity. }
destruct(Yo8 YbW0 _ h en _ _(proj1 YcjY)
(proj1 M)(proj2 YcjY second)Init Visit Obs)as(stop & Hp & Floor & _).
unfold Yo in Ptr;rewrite Ptr in Hp;injection Hp as <-.
assert(Sz:w2n size<=32)by(destruct Kind as[(-> & _)|(-> & _)];vm_compute;discriminate).
change(w2n Yy)with 2952790016 in *.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
unfold Yaa in Floor;rewrite w2n_align in Floor.
unfold word_add in Floor;rewrite !w2n_n2w in Floor;change(w2n(n2w 7:word 64))with 7 in Floor;
change(dimword 64)with 18446744073709551616 in Floor.
rewrite !N.mod_small in Floor by lia;change(2^3)with 8 in Floor.
pose proof(N.div_mod(w2n hp+(w2n size+7))8 ltac:(discriminate));lia.
Qed.
End QcLq.

Module QavC.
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
Import alist.
Import extra.
Import HostMemory.
Import Arith.Wf_nat.
Import Qbe Qa61 Qbih QLy QPl QbjO Qbdw Qaxv Qxl QY QT QbuE QahJ Qan QZ Qap QbY QUu Qbr QWa QpV QxX QQ Qer Qab Qao QJ Qbv QaCR QN QG Qad Qae QcLq QUk.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>YbY x Yc3 Yc2 YF).


Definition YjXX(h:S)ev base off :=
(base=ev /\off=112) \/ (Yahh h base /\off=32).

Lemma Yelw(h:S)ev rec second base off:
YjXX h ev base off ->
mapped h ->Scratch h ->YG ev ->w2n rec+104<=w2n ev ->
Y1H(creation_prefix second)h(launch_cell h ev rec base off).
Proof.
intros Loc M Layout Fe Gap.
apply Yasn;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yaa hp size)).
{ destruct I as((_ & _ & h0 & fp & sp & (Hp & _) & _ & Top & _) & _).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YaUu h en second _ M Layout Visit)as ScratchE.
destruct(YaLU en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind & Dest).
set(e:=set_locals ls(dec_clock en))in *.
assert(Ptr:Yo e(Yaa hp size)).
{ change(Yo en(Yaa hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Post:fresh_output x z hp(Yaa hp size)).
{ refine(YaSR x e z hp size b val P Cap Room Mem Gl D B Run _).
destruct Kind as[(-> & _ & ->)|(-> & [(_ & ->)|(_ & ->)])].
- refine(YaRu e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Ya3l e z hp(Yaa hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yaa;apply aligned_align)Room Cap Dest Run).
- exact(Ya3k e z hp(Yaa hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yaa;apply aligned_align)Room Cap Dest Run). }
split;[exact(YbZy x z h ev rec hp(Yaa hp size)Fe Gap Post(proj1 I))|].
rewrite <-(proj2 I);unfold Yj.
destruct Loc as[(-> & ->)|(Root & ->)].
- apply(fresh_high _ _ _ _ Post).
destruct Fe as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(proj1 I)as(_ & _ & h0 & fp & sp & (Hp & _) & _ & Top & _).
unfold Yo in P;rewrite Hp in P;injection P as ->.
destruct(Yihz h en second base f args size b _ M Root Kind Visit Ptr Top)as(Lo & Hi).
exact(fresh_low _ _ _ _ Post _ Lo Hi).
Qed.

Lemma YihH(h:S)ev rec second:
mapped h ->Scratch h ->YG ev ->w2n rec+104<=w2n ev ->
Y1H(creation_prefix second)h(Ya5M h ev rec).
Proof. exact(Yelw h ev rec second ev 112(or_introl(conj eq_refl eq_refl))). Qed.

Lemma YcM6 base off(start e y o:state 64 HostMemory.HostMemory) (second:bool)ev rec r:
YPq ev base off ->panSem.code start=Yi ->
reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,second=false /\f=strlit "get_account" ->YJ site f args ->
YcC(creation_prefix second)e(launch_cell o ev rec base off)site f args) ->
Y1H(creation_prefix second)e(launch_cell o ev rec base off) ->
launch_cell o ev rec base off e ->evaluate(creation_prefix second,e)=(r,y) ->YaU r ->
launch_cell o ev rec base off y.
Proof.
intros Loc Cs Root M Fe Gap Writers Pair Ie Run Flow.
assert(Scan:forall n q,Yj7(pair_store second n)(effect_function(YadJ second)5)q=true ->
YdX(creation_prefix second)e(launch_cell o ev rec base off)q).
{ intros n;induction n using lt_wf_ind;intros q Check.
refine(YgnF base off start e o _ ev rec YiY _ _ _ Check Cs Root M Fe Gap Loc _ _ _).
3:{ intros part Sp Off Same.
destruct(YbLL _ _ _ Sp Off)as(fuel & k & size & f & args & tail & E & -> & Fill & Next).
exact(Pair k size f args tail Fill Same(H fuel ltac:(lia)tail Next)). }
all: intros site f args B;unfold YadJ in B.
- intros W Ne Here;rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B.
apply orb_true_iff in B as[R|R].
+ unfold Yacu in R;rewrite !orb_true_iff in R.
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W.
+ apply orb_true_iff in R as[Ex|Extra];[apply bool_decide_spec in Ex;contradiction|apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;exact(Writers site f args(conj Off Eq)Here)].
- intros No Here;rewrite No in B;cbn[andb]in B;rewrite orb_false_l in B.
apply orb_true_iff in B as[R|R].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold Yacu in R;rewrite !orb_true_iff in R.
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity. }
refine(reader_invocation _ e(launch_cell o ev rec base off)f Ar _ M site args Here).
intros x z E _ _(Live & Slot);split;[exact(rjbL_data o x z ev rec E Live)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot].
+ apply orb_true_iff in R as[Ex|Extra];[apply bool_decide_spec in Ex;subst f;discriminate No|apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;exact(Writers site f args(conj Off Eq)Here)].
}
exact(Scan 2%nat _(YePV second)e r y(reached_root _ _)Ie Run Flow).
Qed.

Lemma YihR(start e y o:state 64 HostMemory.HostMemory) (second:bool)ev rec r:
panSem.code start=Yi ->
reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,second=false /\f=strlit "get_account" ->YJ site f args ->
YcC(creation_prefix second)e(Ya5M o ev rec)site f args) ->
Y1H(creation_prefix second)e(Ya5M o ev rec) ->
Ya5M o ev rec e ->evaluate(creation_prefix second,e)=(r,y) ->YaU r ->
Ya5M o ev rec y.
Proof. exact(YcM6 ev 112 start e y o second ev rec r(or_introl(conj eq_refl eq_refl))). Qed.
End QavC.
