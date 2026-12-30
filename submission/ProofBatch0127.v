From Candidate Require Import ProofBatch0126 ProofBatch0054 ProofBatch0023 ProofBatch0037 ProofBatch0097 ProofBatch0096 ProofBatch0080 ProofBatch0000 ProofBatch0084 ProofBatch0120 ProofBatch0121 ProofBatch0056 ProofBatch0074 ProofBatch0035 ProofBatch0016 ProofBatch0009 ProofBatch0018 ProofBatch0001 ProofBatch0062 ProofBatch0036 ProofBatch0089 ProofBatch0045 ProofBatch0042 ProofBatch0072 ProofBatch0024 ProofBatch0014 ProofBatch0065 ProofBatch0005 ProofBatch0124 ProofBatch0063 ProofBatch0015 ProofBatch0086 ProofBatch0059 ProofBatch0047 ProofBatch0011 ProofBatch0055 ProofBatch0027 ProofBatch0123 ProofBatch0041 ProofBatch0051 ProofBatch0091 ProofBatch0044 ProofBatch0102 ProofBatch0103 ProofBatch0093 ProofBatch0099 ProofBatch0094 ProofBatch0043 ProofBatch0046 ProofBatch0020 ProofBatch0013 ProofBatch0004 ProofBatch0090 ProofBatch0070 ProofBatch0087 ProofBatch0077 ProofBatch0078 ProofBatch0022 ProofBatch0088 ProofBatch0081 ProofBatch0125 ProofBatch0082 ProofBatch0073 ProofBatch0057 ProofBatch0071 ProofBatch0069 ProofBatch0092 ProofBatch0067 ProofBatch0066 ProofBatch0058 ProofBatch0007 ProofBatch0053 ProofBatch0083 ProofBatch0019 ProofBatch0006 ProofBatch0003 ProofBatch0026 ProofBatch0101 ProofBatch0116 ProofBatch0122 ProofBatch0076 ProofBatch0095 ProofBatch0100 ProofBatch0060 ProofBatch0028 ProofBatch0079 ProofBatch0113 ProofBatch0064 ProofBatch0085 ProofBatch0118 ProofBatch0068 ProofBatch0075 ProofBatch0052 ProofBatch0108 ProofBatch0105 ProofBatch0012 ProofBatch0038 ProofBatch0033 ProofBatch0098 ProofBatch0049 ProofBatch0114 ProofBatch0110 ProofBatch0030 ProofBatch0034 ProofBatch0039.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.

Module Qavh.
Import Qatf QdM QTD QaA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbL Qbe QUL QhC Qb9 Qao2 Qas QT QU Qke QaaD QajZ QakI QaiJ QacO Qm7 QmD Qan QaK Qap Qbu Qaj QaD Qhk QaV QvG QsK QQ QbZ Qab Qai QjK Qao QJ Qcn Qac Qas2 QatQ QIs Qaut QauN Qsv QSZ Qof Qis Qi8 Qaa QN QkW Qa3 QG.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem created_alive_rows_placed input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target ws item items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
let builder:=BuilderKeyBuffer buf in
let C:=@YBa HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock z ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yba start ws ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->Yb4 en bs tx msg fence first target ->
C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z /\account_snapshot en z bs tx.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya4 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(Yh2 en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YkJ x bs tx msg fence first target
(Yb2 en x _ _ _ _ _ _(Ya1 en x _ _ _ _ _ eq_refl)Mode)(proj2(proj2 I)))as(Kp & Kb).
destruct(YdPo input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge(proj1 I)target(or_intror(conj Kp Kb))eq_refl)as(Ry & Sxy).
assert(Mid:C y).
{ destruct(YMZ bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After en x eq_refl Live)as(Rows & Place & Cache).
split.
- exact(Yax1 input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge Before After target Kp Kb eq_refl Rows).
- exact(Yclp input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia)Layout Sponge target(or_intror(conj Kp Kb))eq_refl Cache Place). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split.
2:{ refine(Ycb en x _ bs tx
(YdM en en x bs tx eq_refl(Yja en bs tx))_).
refine(Ycb x y _ bs tx Sxy _).
lazymatch goal with |- account_snapshot y ?st bs tx=>refine(YdM y last st bs tx eq_refl _)end.
refine(Y3D y _ bs pl rows n bo arr tx log builder msg fence first
(YR bs pl rows n bo arr tx log builder fence first)Ry(fun _ _ W=>W)Dom Byte _).
intros q _ _ _ _;exact(f_equal(fun g=>fst g q)Data). }
apply(YafG bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After y _);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.

Lemma YfJt sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Ygs s ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Y7y s ev bs tx msg fence first ca ->
YJ site(strlit "is_account_alive")args ->
Yha(before_mark gc_m2 Ygs)s
(YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "is_account_alive")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0 & Bundle & Snap)Enter Body Fl.
split;[exact(YcMP input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0 & Quiet & Words & Ix & Pack).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrB a u s x z gc_m2 Ygs site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq Ys4 YUb)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(Yg5 _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUL.Ynr Y9H)w site x)in L.
destruct(Yhi _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & _ & _ & _ & _ & Rest)].
2:{ exfalso;exact(Yg5 _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(Y5h s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Names & Created & _).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yhw(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock w))in *.
pose proof(Yfh w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb2 w en bs tx msg fence first ca(Ya1 w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
destruct(YeK w ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & Hi).
destruct(YcMQ(fun _ _=>True)input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp
D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass & High).
destruct(pinned_frame cacheTag w en bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Bundle)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
destruct(created_alive_rows_placed input ctxt s0 k a en z e rv lower kb bs pl rows n bo arr tx log buf address msg fence first(Yss tx cacheTag)ca ws item items
D Site Rp U P Lz Floor Before After Work Index Addr Cx(conj Rows Place)Body)as((Next & Post) & Step).
split;[|exact(Ycb a w z bs tx Snap
(Ycb w en z bs tx(YdM w w en bs tx eq_refl(Yja w bs tx))Step))].
split;[exact(proj1(Pass sel RT))|].
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Lemma YkEL sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->Y3S h ev bs tx msg fence first ->
Ya h(strlit "contract_address")ca ->Yb4 h bs tx msg fence first ca ->Yjr h msg 152 ->
YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
(forall m,reached Yby h Ygs m ->
Y7y m ev bs tx msg fence first ca ->
YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel m ->
forall site args,YJ site(strlit "account_deployable")args ->
Yha(before_mark gc_m2 Ygs)m
(YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "account_deployable")args) ->
(forall x,reached Yby h gc_col x ->
forall site args,YJ site(strlit "increment_nonce")args ->
Yha gc_col x
(YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->
evaluate(Yby,h)=(r,t) ->Yaf r ->
let P:=YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached Yby h YcN m /\P m /\evaluate(YcN,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start Work Before After U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & b0 & sp0 & Fr & _ & _ & _ & Target & Floor & Order & _).
refine(Yiif cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(Yb35 input ctxt s0 k lower a u h m ev bs tx msg fence first
D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold YL5 in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1 & rows1 & n1 & bo1 & arr1 & log1 & b1 & _ & _ & Link & T & Arg & C & _).
exact(Ydp1 cacheTag sel ws kb a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
Before After Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(YfJt sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site(Yn _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End TrackCache.
End Qavh.

Module QarU.
Import QZj Qv1 QdM QbgQ.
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
Import QbL QaKI QaV9 QUL QhC Qa07 Qb9 Qas QT QU Qke Qbxo QaY6 QajZ QakI QaiJ QacO QmD Qan QcK QaK Qap QTN Qbu QaE Qaj QaD Qhk QaV QvG QsK QQ QbZ Qa6 QeV Qab Qai Qbq QjK Qaf Qao QJ Qcn Qac Qb4P QbKO QbKQ QIs Qavh Q0T QaUJ Qof Qiv QbA Qis Qe4 Qnu Qi8 Qaa QN QkW Qa3 QG.
Import Qdj Qcs QSM.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem deploy_snapshot sel ws kb main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)YaD=FLOOKUP(globals(YcA start))YaD) ->
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YF<=w2n bs ->Yah bs tx ->Ya en(strlit "addr")target ->
Yb4 en bs tx msg fence first target ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
Yds cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Yds cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel /\QdM.account_snapshot en z bs tx.
Proof.
intros D start builder Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed.
pose proof(Yn _ _ _ _ _ _ Sys Sub)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run,Sub.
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
pose proof(YJO e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya4 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
pose proof(Yfh en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(YkJ e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx & Bl).
destruct(pinned_frame cacheTag en e bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
destruct(Yax9 input ctxt s0 k lower main sys e mid bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)items target value ws item kb
D Origin Map Sys(Yn _ _ _ _ _ _ Sub ReadSite)U P(conj Place Rows)Before After Sponge Work(or_intror(conj Tx Bl))eq_refl Get ltac:(lia))as(Placed & Next).
pose proof(YaoD sel input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie)as P1.
assert(Px:Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel).
2:{ destruct(YfCS cacheTag sel ws kb main sys input ctxt s0 k x last sp target ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Sys(Yn _ _ _ _ _ _ Sub Post)Work Before After U P Tail ltac:(lia)Sx Floor Sponge Key
(Ynf mid x _ _ _ _ eq_refl Bk)Ixx Px)as(Last & Snap).
split;[exact(pinned_frame cacheTag last z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Last)|].
pose proof(Y7O input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Sponge(proj1 Ie)target(or_intror(conj Tx Bl))eq_refl)as Read.
exact(YdM en last z bs tx Frame(Ycb en x last bs tx
(YdM en mid x bs tx eq_refl(Ycb en e mid bs tx
(YdM en en e bs tx eq_refl(Yja en bs tx))Read))Snap)). }
apply(pinned_frame cacheTag mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl).
split;[exact(proj1(P1 sel RT))|].
exists item,address,items;exact(conj Placed(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.

Theorem Ydro sel ws kb main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)YaD=FLOOKUP(globals(YcA start))YaD) ->
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YF<=w2n bs ->Yah bs tx ->Ya en(strlit "addr")target ->
Yb4 en bs tx msg fence first target ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
Yds cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Yds cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D start builder Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed.
exact(proj1(deploy_snapshot sel ws kb main sys input ctxt s0 k en z sp target ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed)).
Qed.

Lemma YfJJ sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Ygs s ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Y7y s ev bs tx msg fence first ca ->
YJ site(strlit "account_deployable")args ->
Yha(before_mark gc_m2 Ygs)s
(YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "account_deployable")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0 & Bundle & Snap)Enter Body Fl.
split;[exact(YcMV input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0 & Quiet & Words & Ix & Pack).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrB a u s x z gc_m2 Ygs site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq Ys4 YUb)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(Yg5 _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUL.Ynr Y9H)w site x)in L.
destruct(Yhi _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & E & Call & _ & _ & Rest)].
+ exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+ rewrite Y9y,Yae2 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(Y5h s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Nw & CreatedW & Iw & _).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YD w ev).
{ destruct(Y92 s w ev(Y8(memory s)ev 168)ca M K0 Ev
(conj(Yca s ev 168 M Fr ltac:(lia)eq_refl)(Ybo s ev 168))Warm)
as(en & endw & rv & Entry & Exit & _ & _ & _ & _ & RunW).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
unfold YD;rewrite(f_equal globals Exit:globals w=globals endw),
(YUD en endw _(proj1 Me)RunW _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YbE1 input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca
D U P(Yn _ _ _ _ _ _ Site Hit)(YP _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))
as(Active & Iq & Cq & Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in *.
assert(Mq:mapped q)by exact(YP _ _ _ _ Call(YP _ _ _ _ Warm M)).
destruct(Ya3H ev q x site args Mq Active Rest Here)as(G & Names & ->).
destruct(YbEZ q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created & K).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Yfh x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb2 x en bs tx msg fence first ca(Ya1 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
destruct(YeK x ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
destruct(deploy_snapshot sel ws kb Yz a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first
D(fun p u=>YafL input ctxt s0 k a p u D Site)Site Rp Work Before After U P Body Lz Sp Lo Floor Order Addr Cx Index
(pinned_frame cacheTag x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin & Step).
exact(conj Pin(Ycb a x z bs tx Snap
(Ycb x en z bs tx(YdM x x en bs tx eq_refl(Yja x bs tx))Step))).
Qed.

Lemma YkEM sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->Y3S h ev bs tx msg fence first ->
Ya h(strlit "contract_address")ca ->Yb4 h bs tx msg fence first ca ->Yjr h msg 152 ->
YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
(forall x,reached Yby h gc_col x ->
forall site args,YJ site(strlit "increment_nonce")args ->
Yha gc_col x
(YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->
evaluate(Yby,h)=(r,t) ->Yaf r ->
let P:=YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached Yby h YcN m /\P m /\evaluate(YcN,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start Work Before After U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & b0 & sp0 & Fr & _).
refine(YkEL cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r
D Work Before After U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(YfJJ sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site(Yn _ _ _ _ _ _ R At)DRun Low(path_mapped _ _ _ _ M At)Fr Gap Seed Here).
Qed.
End TrackCache.
End QarU.

Module Qa5T.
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
Import ListNotations.
Import QhC Qau2 QbYm QJu QcuA QvN QaJT Qaa4 QDP Qas QT QU Qbiw Qap4 QaK Qaj QaD QQ Qab QJ Qiv Qaa QN Qaq QdY QG Qaz.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Ycj3(s t:S)bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:
let builder:=BuilderKeyBuffer buf in
mapped s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Ya s(strlit "addr")addr ->Yb4 s bs tx msg fence first addr ->
evaluate(Yh guestFn_mark_account_created,s)=(Some(panSem.Return ret),t) ->
Yds cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Yds cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder M Before After I A K Run(R & item & address & L & (Placed & Cache) & Gap & J & High & Rows & Sep).
destruct(YQZ s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run)as(_ & Move & _).
split;[exact(Move sel R)|].
destruct(Ycsf s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)L ws item kb addr ret
M Before After I A K Rows Cache Run)as(Next & Post).
exists item,address,L;refine(conj(conj _ Post)(conj Gap(conj J(conj High(conj Next Sep))))).
pose proof(proj1(YkR s ws bs item(proj1 Cache)Placed))as Base.
apply(YgX s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;exact(Ye0y s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run cell ltac:(lia)Top).
Qed.



End TrackCache.
End Qa5T.

Module QRz.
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
Import QhC QeD Qas QT QU Qan Qba QaD Qhk Qdj Qj8 QQ Qa6 Qcs Qai QJ Qcn QaX7 QarU Qa5T Ql0 Qiv Qsh QN QdY QG Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YaaZ(x z:state 64 HostMemory.HostMemory)hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
Yo x hp ->Yo z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
YiP x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
YiP z bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder P T Al Span D B0 Keys Before After Mem Seed.
exact(proj1(YbL4 bs pl rows n bo arr tx log buf msg fence first ws kb X x z Seed
(fun stamp=>YKn stamp x z hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X P T Al Span D B0 Keys Before After Mem))).
Qed.

Lemma YjUK(s t:S)bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:
let builder:=BuilderKeyBuffer buf in
mapped s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Ya s(strlit "addr")addr ->Yb4 s bs tx msg fence first addr ->
evaluate(Yh guestFn_mark_account_created,s)=(Some(panSem.Return ret),t) ->
YiP s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
YiP t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder M Before After I A K Run Seed.
exact(proj1(YbL4 bs pl rows n bo arr tx log buf msg fence first ws kb sel s t Seed
(fun stamp=>Ycj3 stamp s t bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel M Before After I A K Run))).
Qed.

Lemma YjUy sel ws kb input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log buf msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot Yec d ->reached Yec d(Yh guestFn_increment_nonce)s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YF<=w2n bs ->evaluate(Yh guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YiP s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
YiP t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D boot builder Tables Key R T U P Map Tbl Addr Ke Jo Sp Run End Seed.
exact(proj1(YbL4 bs pl rows n bo arr tx log buf msg fence first ws kb sel s t Seed
(fun stamp=>Ydin stamp sel ws kb input ctxt initial k d s t ca lower bs pl rows n bo arr tx log buf msg fence first ret D R T U P Map Tbl Addr Ke Jo Sp Run End))).
Qed.

Lemma YjUM sel ws kb main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)YaD=FLOOKUP(globals(YcA start))YaD) ->
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YF<=w2n bs ->Yah bs tx ->Ya en(strlit "addr")target ->
Yb4 en bs tx msg fence first target ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
YiP en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
YiP z bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D start builder Nib Src Reach Work B L U P Run Time Hp Low Front Order Addr Created Look Seed.
exact(proj1(YbL4 bs pl rows n bo arr tx log buf msg fence first ws kb sel en z Seed
(fun stamp=>Ydro stamp sel ws kb main sys input ctxt s0 k en z sp target ret lower bs pl rows n bo arr tx log buf msg fence first D Nib Src Reach Work B L U P Run Time Hp Low Front Order Addr Created Look))).
Qed.
End QRz.

Module Qavm.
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
Import Q8w QT Qcc QaD Qj8 QQ Qcy QP4 QeG Qac Qof QaVy QGU Qi0 Qiv Qsh QHV QcY QN Qbo.
Import QRz.
Import Ql0.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 
Lemma YczL(head:T)bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YmQ(YcY head) ->YHx head ->
YiP head bs pl rows n bo arr tx log buf msg fence first ws kb X ->
forall ev rec tail,YaK(YcY head)ev rec tail ->
Yfm bs pl rows n bo arr tx log buf msg fence first(YcY head) ((ev,rec)::tail).
Proof.
intros Before After Root Fields B ev rec tail Chain.
refine(Ydbs(YcY head)bs pl rows n bo arr tx log buf msg fence first((ev,rec)::tail)ws kb X(Y9l head(YcY head)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl B)_).
intros p r I b len Alloc.
pose proof(YbNq head b Root Fields ev rec tail Chain p r I b len Alloc);lia.
Qed.

Lemma Ylft(post launch en:T)hp bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
table_heap_frame post launch hp hp ->YcBT post launch ->
Yl en=Yl launch ->
YiP post bs pl rows n bo arr tx log buf msg fence first ws kb X ->
YiP en bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Before After Frame(Gl & _)In Old.
apply(Y9l launch en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After In).
refine(proj1(YbL4 bs pl rows n bo arr tx log buf msg fence first ws kb X post launch Old _)).
intros tag Seed.
exact(Yboo tag post launch bs pl rows n bo arr tx log buf msg fence first ws kb X hp hp
Before After Frame(fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Seed).
Qed.
End Qavm.

Module Qw5.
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
Import ListNotations.

Import QaA Qfm QcH QjB Qh0 Qf3 Qas QuV QbN5 QaD QaQ Qcy Qai Qaoq Qe6 Qfg Qeo QJ Qv0 QgK QcbZ Qs3 Qje Qi0 Qcws QaG QaaO Qaq Qar QG Qad QcX.
Import Qavm Qiv.
Open Scope N_scope.
Local Opaque evaluate guestAst.

 
Theorem YllW {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first address ws item frames:
YcR s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
YFl s tx log address ->
YbR s bs ws item ->sourceBase<=w2n ws ->Yb7 s ws bs ->
w2n bs+80<=w2n log ->
Yfm bs pl rows n bo arr tx log buf msg fence first s frames.
Proof.
intros Active Seed W Low Place Before.
pose proof(Ykw s bs ws item Low W)as Fit.
pose proof(Fit ws 40(or_introl(conj eq_refl eq_refl)))as(_ & _ & Bound).
destruct(YdVR s bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf)msg fence first Active ltac:(lia) (N.le_refl _)Seed)
as(hp & os & fs & ws0 & J & Cap & Dir & Targets & Layout & Owners & Ext & Reg).
assert(Rt:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by(exists hp,os,fs,ws0;exact Layout).
pose proof(YeXu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item W Low Place Rt)as Cache.
split;[exact Cache|].
assert(Old:forall u r,YaA s u r ->forall c k,YV r c k ->w2n c+k<=w2n bs).
{ intros u r C c k Seg.
pose proof Layout as(H & Al & Max & BT & TF & FM & MF & FH & _).
assert(Live:YaA s ws item).
{ exists hp;refine(conj H(conj Al(conj Max(conj Low _)))).
exact(Yh4 s s bs hp ws item W ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
pose proof(proj2(live_cache_unique s ws item u r Live C))as E.
subst r;exact(proj2(proj2(Fit c k(or_intror Seg)))). }
split;[intros u r C c k Seg;right;specialize(Old u r C c k Seg);lia|split].
- intros _ u r C p v I b len Rel c k Seg High.
pose proof Layout as(_ & _ & _ & BT & TF & FM & _).
specialize(Old u r C c k Seg);lia.
- exists address,(w2n tx),nil;split;[lia|split].
+ exists(n2w 0),nil;exact(conj J(conj Cap(conj Dir(conj Targets(conj Rt(conj Owners(conj Ext Reg))))))).
+ split;[apply Yb6u|intros h r H R(src & [] & _)].
Qed.

 
Definition storage_entry {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first :=
let s:=YcY head in
(exists address ws item,
YcR s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
YFl s tx log address /\
YbR s bs ws item /\sourceBase<=w2n ws /\Yb7 s ws bs) \/
(exists(old:state 64 F)ws item kb hp oldTx oldMsg address,
YaA old ws item /\Yo old hp /\w2n hp<=w2n tx /\
YbB s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
Yb7 s ws bs /\YsB bs oldTx oldMsg item /\
(forall b len,YV item b len ->YS log YH b len) /\
YjE s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)) \/
(exists ws kb X,YiP head bs pl rows n bo arr tx log buf msg fence first ws kb X) \/
Yhu bs pl rows n bo arr tx log buf msg fence first s.
End Qw5.

Module QcL6.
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
Import QQB QaYQ Qbt6 Qig Qakg Qos QDP Qas QY Qah Qqa QaK Qap QuH QaD QdL QQ Qab Qcf QJ Qi0 QaH9 QeX QjA QaR QN Qaq QG Qad.
Import QoU.
Import QcH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YhMi input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first frames next:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 64)) ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->
evaluate(Yz,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yfm bs pl rows n bo arr tx log buf msg fence first s frames ->
(Ycn t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,YcJ t p b len ->
Ycn s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\YcJ s u b len) ->
(exists ws item,YaA s ws item /\YaA t ws item) /\
Yfm bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns).
Proof.
intros D start M0 Site Fetch Fr Lo Gap Stack Call Before After Head Step.
pose proof Head as(_ & _ & _ & ad & low & prior & _ & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
destruct(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(Key & _).
change(w2n hp<=scratchStart)in Max.
destruct(Yauy start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia)Call)
as(St & G & Mem).
pose proof(YQp s t _ M Fetch YdhV Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(W:forall a,YNi bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a B Below;apply Mem;[exact B|lia]).
assert(Pt:Yo t hp)by(unfold Yo;rewrite G by(cbn;tauto);exact H).

assert(Keep:forall h os fs hot,Yf5 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first h os fs hot ->
Yf5 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first h os fs hot).
{ intros h os fs hot R;pose proof(Yc7 s hp h H(proj1 R))as Eq;subst h.
exact(Ycfz s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp os fs hot
R Pt A(conj(N.le_refl _)Max)ltac:(apply G;cbn;tauto)ltac:(apply G;cbn;tauto)Dom Byte W). }
refine(YhcG s t bs pl rows n bo arr tx log buf msg fence first frames next Head _ Keep _ Step).
- intros ws item Cache Place Gaps.
pose proof(YkR s ws bs item Cache Place)as(_ & Span).
destruct Cache as(h & H0 & A0 & Cap & L0 & R).
pose proof(Yc7 s hp h H H0)as Eq;subst h.
split.
+ exists hp;refine(conj Pt(conj A(conj Cap(conj L0 _)))).
refine(Yh4 s t hp hp ws item R(N.le_refl _)_ Dom Byte _).
* exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,s) (proj1 M)eq_refl _ _ Call).
* intros c len q Seg Fit;apply W.
-- unfold YA,YNi in *;destruct Seg as[(-> & ->)|Seg];[lia|].
destruct(proj1(Gaps c len Seg));lia.
-- pose proof(Ykw s hp ws item L0 R c len Seg)as(_ & _ & End).
unfold YA in Fit;lia.
+ destruct Place as(l & u & Min & P).
pose proof P as(tab & b & i & v & c & S & Bound & _).
pose proof R as(_ & (_ & Slot) & _ & Room & _).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(Yrp s t ws bs l u tab P S);[now rewrite E|].
intros;apply W;[left|];lia.
- intros address lo inner Rows.
exact(YdhW s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner hp old fresh warm
Before After G J Dom Byte W Lay(Keep hp old fresh warm Lay)Rows).
Qed.
End QcL6.

Module QcL7.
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
Import Qadj QcH Qos Qf3 Qas QY QcX3 QaOF QzN Qa8k Qqa QuV Qr3 QaD Qj8 QlC QbW Qi0 QeX QjA QpP Qbf QaG QaR Qar Qad Qae.
Import QoU.
Open Scope N_scope.

 
Theorem Yjia {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first address prior hp stop:
YqY s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->
memaddrs t=memaddrs s ->be t=be s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YqY t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior /\
forall h r,Yo t h ->Ybb t h r ->YfM prior(Yv r) ->
Ybb s hp r.
Proof.
intros(rn & L & N & Cap & Dir & Targets & (h & old & fresh & warm & Lay) & Hist & Ext & Cover)
Ptr Top Al Span Bs Ts J Log C Dom Byte Before After Keep.
pose proof(Yc7 s hp h Ptr(proj1 Lay))as E;subst h.
assert(W:Yax8 s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first rn prior L hp old fresh warm)
by exact(conj N(conj Cap(conj Dir(conj Targets(conj Lay(conj Hist(conj Ext Cover))))))).
assert(Post:Yax8 t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first rn prior L stop old fresh warm).
{ apply(YkTF s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first rn prior L hp old fresh warm stop
Before After W Top Al Span Bs Ts J Log C Dom Byte).
intros b len x R(Low & End).
destruct(YlQj s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first rn prior L hp old fresh warm W b len R)as(_ & _ & Bound).
apply Keep;[|lia].
pose proof Lay as(_ & _ & _ & BT & TF & _).
destruct R as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & S)]]]];try lia.
pose proof(YaA2 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm L q b len Lay Ext I S);lia. }
destruct Post as(Nt & Ct & Dt & Tt & Lt & Ht & Et & Vt).
split.
- exists rn,L;refine(conj Nt(conj Ct(conj Dt(conj Tt(conj _(conj Ht(conj Et Vt))))))).
exists stop,old,fresh,warm;exact Lt.
- intros h r P R Reg.
destruct(Cover _ Reg)as(q & I & Eq).
destruct(YBL t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L q Et I stop old fresh warm Lt)as(Q & _).
assert(q=r)by exact(Ya6 t stop h q r Q R Eq);subst q.
exact(proj1(YBL s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L r Ext I hp old fresh warm Lay)).
Qed.

Theorem Ylmb {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next hp base:
Yfm bs pl rows n bo arr tx log buf msg fence first s frames ->
Yo s hp ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
base<=w2n bs ->(forall ws item,YaA s ws item ->base<=w2n ws) ->
(forall a,base<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(Ycn t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,YcJ t p b len ->
(Ycn s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\YcJ s u b len) \/
w2n hp<=w2n b) ->
(exists ws item,YaA s ws item /\YaA t ws item) /\
Yfm bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns).
Proof.
intros((ws & item & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & R & Fl & Apart)
Ptr Kh Bs Ts Dom Byte Front Work Words Ws J L C Before After Step.
pose proof Cache as(h & H & Al & Max & BaseWs & W).
pose proof(Yc7 s hp h Ptr H)as Same;subst h.
assert(Top:Yo t hp)by(unfold Yo;rewrite Kh;exact Ptr).
pose proof(Work ws item Cache)as Bottom.
assert(Runtime:forall owns,YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns).
{ intros owns Own.
apply(YaFq s t bs tx msg fence first owns _ base Own Tables
(or_introl(Ykg bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first))Front Kh Bs Ts Dom Byte).
intros q P;pose proof(Yc7 s hp q Ptr P)as Eq;subst q;exact Words. }
pose proof(Ykw s hp ws item BaseWs W)as Fit.
assert(Live:YaA t ws item).
{ exists hp;refine(conj Top(conj Al(conj Max(conj BaseWs _)))).
apply(Yh4 s t hp hp ws item W(N.le_refl _)Ws Dom Byte).
intros b len a Seg(Begin & End);specialize(Fit b len Seg);apply Words;[|lia].
destruct Seg as[(-> & ->)|Seg];[lia|].
pose proof W as(_ & _ & _ & Span & Ready).
pose proof(Ytb s hp item Ready b len Seg);lia. }
split;[exists ws,item;auto|split;[|exact Runtime]].
split.
{ exists ws,item;refine(conj Gaps(conj _(conj Live(Runtime _ Tables)))).
destruct Place as(l & u & Min & P).
pose proof P as(tab & b & k & v & c & S & Bound & _).
pose proof W as(_ & (_ & Slot) & _ & Span & _).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(Yrp s t ws bs l u tab P S);[now rewrite E|].
subst tab;destruct(Fit(Yv item)88(or_intror(or_introl(conj eq_refl eq_refl))))as(_ & _ & End).
intros;apply Words;lia. }
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact(Loc ws item Cache). }
split.
{ intros Res w q Curr p r I b len Rel c k Seg New.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
destruct(Step Res p r I b len Rel)as[(Old & u & v & Hit & Prev)|Above].
- exact(High Old ws item Cache u v Hit b len Prev c k Seg New).
- right;pose proof(Fit c k(or_intror Seg));lia. }
destruct(Yjia s t bs pl rows n bo arr tx log buf msg fence first address prior hp hp
R Ptr Top Al(conj(N.le_refl _)Max)Bs Ts J L C Dom Byte Before After ltac:(intros;apply Words;lia))as(Rt & Back).
exists address,lo,prior;refine(conj Low(conj Rt(conj Fl _))).
intros h r Ht Ready Registered b len c k Alloc Seg.
pose proof(Back h r Ht Ready Registered)as Rq.
pose proof Rq as(Base & Width & Wide & Contents).
pose proof(Ycu s hp _ _ _ _ Contents Base Wide)as Bounds.
destruct Alloc as[(Res & p0 & v & Hit & Rel)|(Above & w & it & Curr & S)].
- destruct(Step Res p0 v Hit b len Rel)as[Old|New].
+ exact(Apart hp r Ptr Rq Registered b len c k(or_introl Old)Seg).
+ right;destruct(Bounds c k Seg)as(_ & _ & Bound);lia.
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
apply(Apart hp r Ptr Rq Registered b len c k);[right;split;[exact Above|exists ws,item;auto]|exact Seg].
Qed.
End QcL7.

Module QcL8.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa6Z Qig QcH Qakg QbJ3 Qf3 Qj2 QjJ QY Qah Qau Qfq Qb8 Qqa QaK Qap QbQ Qawa Qqd QQ Qbp QJ QbTR Qi0 QN Qih QdO QG Qad Qaw Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.

Theorem YlRw input ctxt s0 k(s t:state 64 HostMemory.HostMemory) (op:word 8)ev rec hp
bs pl rows n bo arr tx log buf msg fence first frames:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz s ->
(YjQ op \/Yl4 s(w2n op)) ->
mapped s ->Y7 s ->Yaw s ev rec ->(Yl4 s(w2n op) ->Yab s ev) ->
eval s Yan=Some(ValWord(w2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(Yz,s)=(None,t) ->
Yfm bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall key,List.In key Ylu ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") /\
(forall key,List.In key Qakg.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
exists base,base<=w2n bs /\(forall ws item,YaA s ws item ->base<=w2n ws) /\
(forall a,base<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
Proof.
intros D start Ms Site Kind M Arena X Buffer Fetch Fr Gap Ptr Lim Call((ws & item & _ & (lo & hi & _ & tab & b & i & v & c & Gas & Bound & _) & Cache & _) & _).
pose proof Cache as(_ & _ & _ & _ & _ & Name & (_ & Slot) & _ & Span & _).
unfold Yj in Slot;rewrite Gas in Slot;injection Slot as Eq;subst tab.
destruct(YJf input ctxt s0 k s D Site)as(block & kb & _ & _ & Key & _).
destruct(YbFT input ctxt s0 k s ws kb D Site Name Key)as((Front & _ & (digits & Origin & Room) & _) & _).
assert(Each:forall w q,YaA s w q ->w2n ws<=w2n w).
{ intros w q Curr;destruct(live_cache_unique s ws item w q Cache Curr)as(-> & ->);lia. }
pose proof(Yao _ _(proj1 ws_pointer_after_init) (Yz,s) (proj1 M)eq_refl _ _ Call)as Ws.
assert(Small:w2n ws<=w2n bs)by lia.
pose proof(Ycz s ev rec X)as Floor.
destruct Kind as[Ar|Mem].
- assert(Low:Yho start ws).
{ intros d H;pose proof(Yc7 _ digits d Origin H)as Eq;subst d;exact Room. }
destruct(YazI input ctxt s0 k s t op ws D Ms Site Ar Fetch Call Low
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Floor(conj Gap(proj1 X)))))))as(_ & Keys & _ & J & W).
split;[intros key I;apply Keys,in_or_app;now left|].
refine(conj Ws(conj J(ex_intro _(w2n ws)(conj Small(conj Each _))))).
change(w2n Yy)with scratchStart in Lim;intros;apply W;lia.
- pose proof(YQB start s Ms(Yad guestAst _ s0 D)Site)as Rdy.
destruct(Yadz input ctxt s0 k s t _ ev rec hp D Site Mem Rdy M Arena X(Buffer Mem)Fetch Fr Floor Gap Ptr Lim Call)as(_ & Keys & W).
pose proof(YQp s t _ M Fetch(YdGf s _ Mem)Call)as J.
refine(conj Keys(conj Ws(conj J(ex_intro _(w2n ws)(conj Small(conj Each _)))))).
intros;apply W;lia.
Qed.
End QcL8.

Module Qacv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjM Qfm Qj2 QjJ Qas Qau Qgw Qia Qfq QeJ Qan QaK QZ Qdi Qa1 Qbj Qca Qf7 Qak Qcc QaE QbQ Qaj Qc6 QaD Qj8 QbE Qa5 QQ QaQ QbS Qab Qkv Qai QcL QaH QcO Qsl Qe6 Qfg Qeo QJ Qac Qag Qv0 QA1 QcL6 QaGh Q3O Qs3 QV4 QqV Qmz Qje Qw5 Qi0 QcL7 QcL8 QeX QjA Qaa QaR QN QG Qay Qbh QnQ Qaw.
Import QiS.
Import QB7 QoU.
Import QcH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YeTU input ctxt s0 k(x a u y:S)bs pl rows n bo arr tx log buf msg fence first(op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->
Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->
((YjQ op \/Yl4 a(w2n op)) \/w2n op=64 \/w2n op=92) ->w2n YF<=w2n bs ->
Y7 a ->(forall ev,YD a ev ->Yl4 a(w2n op) ->Yab a ev) ->
eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,u) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YqW start bs pl rows n bo arr tx log buf msg fence first x ->
(exists ws item,YaA x ws item /\YaA y ws item) /\
Yhu bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros D start Site Entry End Time Kind Front Arena Buffer Fetch Call Before After(Full & Old & Owned & Order & Store).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof Full as((ev & rec & tail & root & stack & Exec & Nest & Spill & Launch & _) & Pack).
pose proof(proj1 Exec)as(E & Cur & _).
assert(Cx:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(Pack ev rec tail Cx)as((l & X) & _).
assert(Ca:YaK a ev rec tail).
{ pose proof(f_equal(@globals 64 _)Entry:globals a=globals x)as G.
unfold YaK;rewrite G;exact(conj E(conj Cur(Yim x a ev rec _(f_equal(@memory 64 _)Entry)Spill))). }
pose proof(Yhz x a root stack ev rec tail l Nest(f_equal(@Yx _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj2(proj1(Yir start x bs tx msg fence first Full Old Owned))ev rec tail Cx)as R.
pose proof(Yk0 x a bs tx msg fence first _(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)R)as Ra.
destruct(Yz0 x a bs tx msg fence first Entry Owned)as(owns & Rt & _).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & _).
pose proof(YD6 x a Entry Order)as Ord.
destruct(YaJ _ _ _ Nest)as((Fe & Gap & _) & _).
pose proof(proj1 Xa)as Sx.
specialize(Buffer ev(proj1 Ca)).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x a _ Entry(Store ev rec tail Cx))as Sa.
assert(Class:(((YjQ op \/w2n op=64) \/w2n op=92) \/Yl4 a(w2n op)))by tauto.
pose proof(YxI x a msg Entry Old)as Floor.
pose proof(fun Q=>YeOQ input ctxt s0 k a u root stack ev rec tail l op bs tx msg fence first owns Q
D Site Class Front Buffer Arena Fetch Ma Nest Xa Ca Rt Call Floor)as Step.
destruct(Step _(conj(YbDS a ev rec tail Ca)Ord))as(Keep & Xu & Obs & Backward & _).
pose proof(YaMS a u ev rec tail root stack Ca Nest(proj1(proj1 Xu))Obs)as Cu.
assert(Back:Ycn u bs tx msg fence first((ev,rec)::tail) ->
forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcJ u p b len ->
Ycn a bs tx msg fence first((ev,rec)::tail) /\
exists x0 y0,List.In(x0,y0)((ev,rec)::tail) /\YcJ a x0 b len).
{ intros _ p r I b len Rs;exact(conj Ra(Backward ev rec tail Cu p r I b len Rs)). }
assert(Both:(exists ws item,YaA a ws item /\YaA u ws item) /\
Yfm bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\
(forall region,YZ a bs tx msg fence first region ->YZ u bs tx msg fence first region)).
{ destruct Kind as[Kind|[Block|Transient]].
2:{ change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Block in Fetch.
exact(YhMi input ctxt s0 k a u ev rec bs pl rows n bo arr tx log buf msg fence first _ _
D M Site Fetch Fe(Ycz a ev rec Sx)Gap(proj1 Sx)Call Before After Sa Back). }
2:{ change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Transient in Fetch.
exact(YlyW input ctxt s0 k a u ev rec bs pl rows n bo arr tx log buf msg fence first _ _
D M Site Fetch Fe(Ycz a ev rec Sx)Gap(proj1 Sx)Call Before After Sa Back). }
destruct(YlRw input ctxt s0 k a u op ev rec hp bs pl rows n bo arr tx log buf msg fence first _ D M Site Kind Ma Arena Sx Buffer Fetch Fe Gap Hp Hi Call Sa)
as(Keys & Ws & J & base & Low & Work & Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
refine(Ylmb a u bs pl rows n bo arr tx log buf msg fence first _ _ hp base Sa Hp
(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))
Dom Byte Low Work Words Ws
(J journal_key ltac:(cbn;tauto)) (J(strlit "journal")ltac:(cbn;tauto)) (J(strlit "journal_cap")ltac:(cbn;tauto))
Before After _).
intros C p r I b len Rs;left;exact(Back C p r I b len Rs). }
destruct Both as((ws & item & LiveA & LiveU) & Both).
split.
{ exists ws,item;change(YaA(Yl x)ws item /\YaA(Yl y)ws item).
rewrite <-Entry,End;exact(conj LiveA LiveU). }
exact(Ybll start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End Time Nest Spill Launch Xu Obs(proj1 Both)).
Qed.

Lemma Ykjr start(x y:S)bs pl rows n bo arr tx log buf msg fence first:
Yl y=Yl x ->clock y<=clock x ->
YqW start bs pl rows n bo arr tx log buf msg fence first x ->
Yhu bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros Same Time(Full & Old & Owned & Order & Store).
intros e r rest(A & B & Ch).
rewrite(f_equal(@globals 64 _)Same:globals y=globals x)in A,B.
exact(YiB bs pl rows n bo arr tx log buf msg fence first x y _ Same
(Store e r rest(conj A(conj B(Yim y x e r _(eq_sym(f_equal(@memory 64 _)Same))Ch))))).
Qed.

Definition Ybio(a:S)(op:word 8):=
YjQ op \/w2n op=64 \/w2n op=92 \/
(Yl4 a(w2n op) /\forall ev,YD a ev ->Yab a ev).

Lemma YhrC a op:Ybio a op ->
((YjQ op \/Yl4 a(w2n op)) \/w2n op=64 \/w2n op=92) /\
(forall ev,YD a ev ->Yl4 a(w2n op) ->Yab a ev).
Proof.
unfold Ybio;intro H;split;[tauto|].
intros ev Act Mem.
destruct H as[Ar|[B|[T|(_ & Ready)]]];[| | |exact(Ready ev Act)].
- assert(Fit:w2n op<=9 \/w2n op=74).
{ destruct Ar as[[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]];lia. }
destruct Mem as[Eq|[(Eq & _)|[Eq|[([|] & Eq)|(Eq & _)]]]];cbn in Eq;lia.
- destruct Mem as[Eq|[(Eq & _)|[Eq|[([|] & Eq)|(Eq & _)]]]];cbn in Eq;lia.
- destruct Mem as[Eq|[(Eq & _)|[Eq|[([|] & Eq)|(Eq & _)]]]];cbn in Eq;lia.
Qed.

Section Prefix.
Context(start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=YqW start bs pl rows n bo arr tx log buf msg fence first.
Definition YdZT(Live:S->Prop):=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
lower<=clock y ->source_work YI YU(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->Yl y<>Yl x ->
(YbM(dec_clock x)y j ->Yhu bs pl rows n bo arr tx log buf msg fence first y) /\
(forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
~YbM(dec_clock x)y j ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,u) ->Yl y=Yl u ->
~Yer a op ->~Ybio a op ->Yhu bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.

Theorem Yb3D input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YdZT start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
Yah3 start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start At U P Front Before After Rest x y j Past On Run Next Low W Lx History Ly Old.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(classic(Yl y=Yl x))as[Same|Diff].
{ pose proof(Ykjr start x y bs pl rows n bo arr tx log buf msg fence first Same ltac:(lia)Old)as Done.
split;intros;exact Done. }
destruct(Rest x y j Past On Run Next Low W Lx History Ly Old Diff)as(Clean & Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No.
destruct(classic(Ybio a op))as[Placed|R].
- destruct(YhrC a op Placed)as(Kind & Buffer).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Visit.
pose proof(YlZ start x Ycc lower M(Yad _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
exact(proj2(YeTU input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op
D Site eq_refl End ltac:(lia)Kind Front Arena Buffer Fetch Call Before After Old)).
- exact(Other pc u op NC Pc Site Fetch Call End No R).
Qed.
End Qacv.

Module Qvw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfm Qj2 Qho Qas Qan QaK Qdi Qa1 Qbj Qca Qak QaE QbQ Qaj QaN Qc6 QaD QbE Qa5 QQ QaQ Qcy Qab Qai QaH QcO Qe6 Qfg Qeo Qor QJ Qac Qv0 Qp8 QiS Qs3 QV4 Qje Qw5 Qacv Qcx QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prefix.
Context {F:Type}(start head:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=YqW start bs pl rows n bo arr tx log buf msg fence first.
Definition Ydbp(Live:state 64 F->Prop):=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
lower<=clock y ->source_work YI YU(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->Yl y<>Yl x ->
(YbM(dec_clock x)y j ->Yhu bs pl rows n bo arr tx log buf msg fence first y) /\
(forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
~YbM(dec_clock x)y j ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,u) ->Yl y=Yl u ->
~Yer a op ->reached driver head Yz a ->List.In(w2n op)Yfi ->Yhu bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.

 
Definition Yblo(head:S)lower(Live:S->Prop):=
forall x,QbE.driver_prefix head x ->Yal Yap x=true ->
lower<=clock x ->Live x ->live_history Live head x ->
forall a(op:word 8),Yl a=Yl x ->
reached driver head Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->Yl4 a(w2n op) ->
forall ev,YD a ev ->Yab a ev.

Theorem YcyG(start head:S)cut bs pl rows n bo arr tx log buf msg fence first Live:
mapped start ->YjL head cut Live ->
Yblo head(cut+1+1)Live ->
Ydbp start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live ->
YdZT start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros M Fuel Buff Writers x y j Past On Run Next Low W Lx History Ly Old Diff.
destruct(Writers x y j Past On Run Next Low W Lx History Ly Old Diff)as(Clean & Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No Rest.
assert(Time:cut+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia).
destruct(Qcy.YeF x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _(Ycf head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(proj1(path_mapped _ _ _ _ M Site))as Code.
assert(LocalSite:reached driver head Yz a)
by exact(YlC _ head(dec_clock x)y j pc Code Inside Run W NC Pc).
apply(Other pc u op NC Pc Site Fetch Call End No LocalSite).
apply(YbLD a op);[|exact No|].
- intros[[[Ar|B]|T]|Mem];apply Rest;unfold Ybio.
+ now left.
+ right;now left.
+ right;right;now left.
+ right;right;right;split;[exact Mem|exact(Buff x Past On ltac:(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia)Lx History a op eq_refl LocalSite Fetch No Mem)].
- intros Range;exact(YFs start a x(proj1 M)Site eq_refl
(Fuel x Past On Time History a op eq_refl LocalSite Fetch(or_introl Range))).
Qed.




 
End Qvw.

Module QbnX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QiD QapH Qkm QbrF Qcj QY QbaW QmD QcK Qbj QaE QaN Q6W Qc6 Qaam QbE Qa5 QaQ Qab QJ Qaa QaG QN Qxj QG Qayz Qbb9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma Ykzm(head:S)bs pl rows n bo arr tx log builder msg fence first :
Yak head bs pl rows n bo arr tx log builder msg fence first ->
(forall child,YD head child ->Ybf head child msg) ->
forall bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
YlD bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head ->
YlD bs pl rows n bo arr tx log builder msg fence first head.
Proof.
intros R Links bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(ev & rec & a & b & Fr & Lo & Gap & Stack & _ & Rows & _).
exists ev,rec,a,b;exact(conj Fr(conj Lo(conj Gap(conj Stack(conj R(conj Rows(Links ev(proj1 Stack)))))))).
Qed.

Theorem Ykzl input ctxt s0 k lower head bs pl rows n bo arr tx log builder msg fence first :
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ymi start lower ->Yhau start lower ->reached QG.entry_call start driver head ->
Yak head bs pl rows n bo arr tx log builder msg fence first ->
(forall child,YD head child ->Ybf head child msg) ->
forall pre,QbE.driver_prefix head pre ->Yal Yap pre=true ->lower<=clock pre ->
YlD bs pl rows n bo arr tx log builder msg fence first pre.
Proof.
intros D start Awh CB At R Links pre Past On Time.
assert(Th:lower<=clock head)by(pose proof(YaH _ _ _ _(Ycf head pre Past));lia).
destruct(Awh head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & Seed & _).
pose proof(Ykzm head _ _ _ _ _ _ _ _ _ _ _ _ R Links _ _ _ _ _ _ _ _ _ _ _ _ Seed)as Root.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YhhR start head C0 At)as(x & y & _ & Cy & Rx & Sy & Fr).
pose proof(Yqp bs pl rows n bo arr tx log builder msg fence first head y(eq_sym Fr)Root)as Ly.
destruct(CB x y Rx Sy ltac:(lia)bs pl rows n bo arr tx log builder msg fence first Ly head At Fr Th)as(Fin & Oth).
apply(Yqp bs pl rows n bo arr tx log builder msg fence first(dec_clock pre)pre eq_refl).
refine(YIg bs pl rows n bo arr tx log builder msg fence first head lower Mh Root Fin _ pre Past On Time).
intros s t op At' Fetch Res Run Low L.
pose proof(Yn _ _ _ _ _ _ At At')as Site.
destruct(classic(w2n op=231 \/w2n op=232))as[Sw|Nsw].
{ exact(YfWD s t(w2n op)_ _ _ _ _ _ _ _ _ _ _ _ Sw Fetch(path_mapped _ _ _ _ Mh At')L Run). }
destruct(classic(List.In(w2n op)YcfP))as[Ar|Nar].
{ exact(Ygaq input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site Ar Fetch L Run). }
destruct(N.eq_dec(w2n op)92)as[E|N92].
{ exact(Ygbh input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)64)as[E|N64].
{ exact(leaf64 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)74)as[E|N74].
{ exact(leaf74 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)8)as[E|N8].
{ exact(leaf8 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
apply(Oth s t op At' Fetch);[|exact Res|exact Run|exact Low|exact L].
pose proof(YlKx s op Res)as R0.
apply Yi79;[exact R0| | |rewrite N2Nat.id;exact Nar|rewrite N2Nat.id;exact N92|rewrite N2Nat.id;exact N64|rewrite N2Nat.id;exact N74|rewrite N2Nat.id;exact N8];
intro E;apply Nsw;apply(f_equal N.of_nat)in E;rewrite N2Nat.id in E;cbn in E;tauto.
Qed.
End QbnX.

Module QwT.
Import Qlr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QaA QiD QapH Qkm Qkh Qj2 Qho QeD QfR QdA QY Qau Qb8 QaK Qdi Qa1 Qbj Qca Qak Qaj QaN Qc6 QvG QbE Qa5 QQ QaQ QbS QiT Qai QcL QaH QcO QJ QaNA QaFk Qlc QPM QtC QP7 Qaa QaG QaR QN QdY QG Qay Qaz Qa15 QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qb2V QbnX Qxj Qcj QdI QhC Qnl.
Import Qot QkL Qcc.
Definition YaJO {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->
YbM(dec_clock x)y j ->YbRe x ->YeG x y bs tx msg fence first.
End QwT.

Module Qa0o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkh QbeI Qb9 QY QeJ QoU Qcc Qp1 QbS Qkv Qxg Qac Qag Q3O QV4 QqV Qmz QGU QaR QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma Yjkd(s t:S)ev rec tail l bs tx msg fence first hp more:
YaK s ev rec tail ->YLx s more ->
YZ t bs tx msg fence first more ->
xinv ev rec tail l t ->
YaUR s t bs tx msg fence first ev hp ->
exists X,YZ t bs tx msg fence first X /\
(forall b len,more b len ->X b len) /\
forall h d c,Yj t ev 88=panSem.Word h ->Yj t h 0=panSem.Word d ->
Yj t h 16=panSem.Word(n2w c) ->c<dimword 64 ->w2n d<scratchStart ->X d(8*c).
Proof.
intros C Old Rt(_ & ((tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(q & data & n & cap & Slot & (Data & _ & Cap) & _ & _ & _ & _ & Room & _) & _) & _) & _)
(_ & Vector).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt q);lia).
destruct(Vector q data cap Slot Data Cap Small)as[(A & D & K)|(_ & _ & fresh & Post & Yes)].
- exists more;split;[exact Rt|split;[auto|]].
intros h d c Name Word Count Low Heap.
rewrite Slot in Name;injection Name as <-;rewrite Data in Word;injection Word as <-.
rewrite Cap in Count;injection Count as Eq;rewrite !N.mod_small in Eq by assumption;subst c.
apply(Old ev rec tail C ev rec(or_introl eq_refl));right;exists q,cap;auto 8.
- exists(fun b len=>more b len \/fresh b len);split.
+ exact(YhY t bs tx msg fence first more fresh Rt Post).
+ split;[auto|].
intros h d c Name Word Count Low Heap.
rewrite Slot in Name;injection Name as <-;rewrite Data in Word;injection Word as <-.
rewrite Cap in Count;injection Count as Eq;rewrite !N.mod_small in Eq by assumption;subst c.
now right.
Qed.

Theorem Yeon(s t:S)ev rec tail l root stack bs tx msg fence first hp:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Yo s hp ->
YrE s msg ->Yrv s bs tx msg fence first ->YtQ s ->
YeG s t bs tx msg fence first ->
YaUR s t bs tx msg fence first ev hp ->
rj_inv s ev rec tail l bs tx msg fence first t ->
YrE t msg /\Yrv t bs tx msg fence first /\YtQ t.
Proof.
intros C N(_ & (_ & Tl & _) & _)Ptr Floor(owns & R & Old)Order Move Headers
(Xt & (del & Dt & DC) & Obs).
pose proof Headers as(Del & Log).
pose proof R as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Back:forall b len,YcJ t ev b len ->
YcJ s ev b len \/w2n hp<=w2n b).
{ intros b len[D|(q & c & S0 & Data & Size & Small & Heap & Len)].
- destruct(Del b len D);[left;now left|now right].
- destruct(Log q b c S0 Data Size Small)as[(A & V & Z)|(Above & _)];[left;right;exists q,c;auto 8|now right]. }
pose proof(proj1(proj1 Xt))as St.
split.
- refine(YbvF s t ev rec tail root stack(Yaup msg)C N Tl Floor St Obs _).
intros b len Item;destruct(Back b len Item)as[A|Fresh].
+ exact(Floor ev rec tail C ev rec(or_introl eq_refl)b len A).
+ unfold Yaup;lia.
- split.
+ destruct(Move owns R)as(more & Rt & Sub).
assert(P:YLx s more).
{ intros e c rest K p r I b len Item;exact(Sub b len(Old e c rest K p r I b len Item)). }
destruct(Yjkd s t ev rec tail l bs tx msg fence first hp more C P Rt Xt Headers)
as(X & RX & InX & Vec).
exists(fun b len=>X b len \/del b len);split.
* exact(YhY t bs tx msg fence first X del RX Dt).
* refine(YbvF s t ev rec tail root stack(fun b len=>X b len \/del b len)C N Tl _ St Obs _).
-- intros e c rest K p r I b len Item;left;exact(InX b len(P e c rest K p r I b len Item)).
-- intros b len[D|(q & c & S0 & Data & Cap & Small & Low & ->)].
++ right;exact(proj1(DC ev rec(or_introl eq_refl)b len D)).
++ left;exact(Vec q b c S0 Data Cap Small Low).
+ refine(YdQd s t ev rec tail root stack C N Tl Order St Obs _ _).
* intros Big q d A D Cap.
destruct(Log q d 1 A D Cap ltac:(reflexivity))as[(A0 & D0 & C0)|(_ & Size & _)];[exact(Big q d A0 D0 C0)|lia].
* intros b len Item;destruct(Back b len Item)as[A|Fresh];[now left|right].
intros p r I a n W;pose proof(Bounds a n(Old ev rec tail C p r(or_intror I)a n W));lia.
Qed.

Theorem Yitl(start x a u y:S)root stack ev rec tail l bs tx msg fence first hp:
Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->
YaK x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yt4 start x ->YrE x msg ->Yrv x bs tx msg fence first ->YtQ x ->
xinv ev rec tail l a ->Yo a hp ->
YeG a u bs tx msg fence first ->
YaUR a u bs tx msg fence first ev hp ->
rj_inv a ev rec tail l bs tx msg fence first u ->
Yt4 start y /\YrE y msg /\Yrv y bs tx msg fence first /\YtQ y.
Proof.
intros Begin End Time Chain Nest Full Floor Own Order Xa Ptr Move Headers J.
assert(C:YaK a ev rec tail).
{ destruct Chain as(E & R & Ch).
rewrite <-(f_equal(@globals 64 _)Begin:globals a=globals x)in E,R.
exact(conj E(conj R(Yim x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
destruct(Yeon a u ev rec tail l root stack bs tx msg fence first hp C Nest Xa Ptr
(YxI x a msg Begin Floor)(Yz0 x a bs tx msg fence first Begin Own)
(YD6 x a Begin Order)Move Headers J)as(New & Owned & Ord).
destruct J as(Xu & _ & Obs).
split.
- refine(YdKI start x y ev rec tail l Full Chain Time _
(Yhz u y root stack ev rec tail l Nest(f_equal(@Yx _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros p L;change(memory(Yl y)p=memory(Yl x)p);rewrite End,<-Begin;exact(Obs p L).
- exact(conj(YxI u y msg End New)(conj(Yz0 u y bs tx msg fence first End Owned)
(YD6 u y End Ord))).
Qed.
End Qa0o.

Module QdGB.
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
Import QjY QaLS QaLT QaH2 Qc02 QHw QbeE QaIt QayS QaE7 QcaU QbOY Qax4 QaA9 QaFF QeD Qb9 QGm Qa8w Qiw QY QT Qah Qce Qan QaK QZ Qf7 QaE Qaj QaKk QaD QQ Qa6 QbS Qab Qai Qao QJ QaW Qac QqV Qaa QmP QN QdY Qa3 QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).
Theorem Yhjo input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
Yjs s bs tx msg fence first ev ->Yal3 s ev ->
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "emit_transfer_log")args ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yo s hp ->Ybmq s z ev l hp bs tx msg fence first.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YIK input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvs Trail))Eh)as Ex.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.

pose proof(YacG input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YBH h x site args At Here))as Rel.

destruct(Prefix _(or_introl(or_introl eq_refl)))as(Tables & Cov & _).
destruct(Cov hp Hp)as(cursor & Ptr & Grow & _).
assert(Big:Yj s l 16<>panSem.Word(n2w 1)).
{ pose proof Packet as(tab & keys & nodes & ord & oc & size & stride & _ & _ & _ &
(q & data & count & cap & S & (V0 & V8 & V16) & _) & _).
rewrite Slot in S;injection S as <-;exact(Ample l data Slot V0). }
destruct(YfSR input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log builder msg fence first cursor
D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ev Ex Packet Slot Header After
Log Big
(fun owns Rt=>Ya1 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt)))
(proj1(Yeb x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables))
Ptr Call)as(SlotT & Origin).
split;[exact SlotT|].
intros data cap Data Size Small.
destruct(Origin data cap Data Size Small)as[Prev|(Above & Rest)];[now left|right;split;[lia|exact Rest]].
Qed.

Theorem YlBL input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
Yjs s bs tx msg fence first ev ->Yal3 s ev ->
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "emit_transfer_log")args ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yo s hp ->YaHG s ev l hp bs tx msg fence first z.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).

pose proof(YBH h x site args At Here)as Path.
pose proof(YIK input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(top & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
assert(hp=top)by(unfold Yo in Hp;rewrite Ptr in Hp;now injection Hp);subst top.
pose proof(YbOk s ev rec bs tx msg fence first hp Fr Packet Log Hp Hi ltac:(lia)ltac:(lia))as Seed.
assert(Pre:YaUI s x ev tx msg).
{ split;[exact(proj1(proj2(Prefix _(or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(YcNW s ev rec l hp tab p Packet Fr Hp Slot Pub Cell)as[Watch|(base & len & Seg & Cell0)].
- exact(proj2(proj2(Prefix p Watch))).
- exact(YYt input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path base len Seg p Cell0). }
destruct(YcNX input ctxt initial k s h x z hp ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Hp ltac:(lia)ltac:(lia)Packet Seed Header
(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Floor)
(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call Pre)as(_ & _ & Keep).
split;[|split].
- destruct Packet as(tab & keys & nodes & ord & max & size & stride & Pub & _).
exact(Keep tab Pub _(or_intror(or_introl eq_refl))).
- intros base len(d & keys & nodes & ord & c & S0 & K & N & O & C & Rest).
destruct Packet as(tab & ok & on & oo & oc & size & stride & Pub & _ & (_ & _ & _ & _ & Roof) & _).
assert(Sz:Yj z ev 136=Word tab)by exact(eq_trans(Keep tab Pub _(or_intror(or_introl eq_refl)))Pub).
rewrite Sz in S0;injection S0 as <-.
assert(Copy:forall i,i<=80 ->Yj z tab i=Yj s tab i).
{ intros i Small;apply(Keep tab Pub);right;right;left.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,keys,nodes,ord,c;auto 8.
- exact(Yhjo input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp).
Qed.

Theorem YlBK input ctxt initial k main cursor start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
Yjs s bs tx msg fence first ev ->Yal3 s ev ->
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yo s cursor ->YaHG s ev l cursor bs tx msg fence first z.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).

pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb1 s x bs tx msg fence first).
{ refine(YazO h x site args(fun u=>Yb1 s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yiz u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+ intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+ intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(YacG input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YIK input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).

pose proof(Yac _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvs Trail))Eh)as Ex.
destruct Ent as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in * end.

exact(Yayg input ctxt initial k s y w ev rec bs tx msg fence first val D M0
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header
(YeA s u y _ _ _ _ _ Pre(Ya1 u y _ _ _ _ _ eq_refl))R). }
destruct(Yav9 input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>YYt input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).

pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.

assert(cursor=hp)by(unfold Yo in Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
refine(YfNT s h x z l ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call Slot Prev _).
refine(YazO h x site args(fun u=>Ybmq s u ev l hp bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre.
refine(Ydeb s u w ev l hp bs tx msg fence first Pre _ _).
+ unfold Yadw,Yj;rewrite(f_equal fst Data:memory w=memory u);auto.
+ intros owns Rt;refine(Yiz u w bs tx msg fence first owns Rt Dm By _ _).
* intros name _;now rewrite(f_equal snd Data:globals w=globals u).
* intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path.
pose proof(YIK input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
destruct(YE1 s mid ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as(Pub & Fields).
split;[exact(eq_trans Pub Slot)|].
intros data cap Data Size Small;rewrite(Fields l Slot)in Data,Size by(cbn;auto);now left.
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
refine(Yhjo input ctxt initial k main hp start s h q argv u p ls0 rt0 val w root stack ev rec tail l
bs pl rows n bo arr tx log builder msg fence first a b lower D Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq A C Ent R _ Ptr).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ A)C Ent)as Into.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Path.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Path))as Cut;rewrite R in Cut;exact Cut.
Qed.
End QdGB.

Module Qbcu.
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
Import QjY QbeI QcH6 QcH7 QbOY QeD QGm Qcj Qfq QeJ QaK Qcc QbQ Qaj QaKk QaD Qp1 Qk4 Qte QQ QbS Qab Qai QJ QqV QdGB QeX QN QdY QG Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YcOl input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
evaluate(Yz,s)=(None,t) ->lower<=clock t ->
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->
Ybf s ev msg ->Ycx bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yvt s ev rec ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Yo s hp ->Yab s ev ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yjs s bs tx msg fence first ev ->YtQ s ->
YaUR s t bs tx msg fence first ev hp /\rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros D start U P Site Fetch Run Time(Floor & Order & Handles)Links Target Journal
(rt & sk & rest & ll & bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & lg & tag & old & f & low & a & b &
(_ & _ & (Startup & _ & Access & _) & _) &
_ & (R0 & Reads & Fields & Linked) & _)Before After Chain Nest X Hp Buf C Log O.
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct R0 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
rewrite Bs in Bs0;injection Bs0 as <-.
rewrite Ts in Ts0;injection Ts0 as <-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(B:Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybu s bs pl rows n bo arr tx log builder msg fence first)by
exact(conj Tables(conj Reads(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
pose proof(proj1(O ev rec tail Chain))as Big.
split.
2:{ exact(proj1(Yf9m input ctxt s0 k Yz s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P Ms(reached_root _ _)Fetch B Target Order Floor Cut Init Journal Log Buf
(proj1(YakX s ev rec tail l O Chain X))t Run)). }
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof X as(Live & (Packet & _) & _ & Slot).
refine(YexU s ev l hp bs tx msg fence first t Slot _).
refine(YexL s ev rec l hp bs tx msg fence first Yz s t lower
Ms(proj1 Live) (reached_root _ _)Fetch Fr Gap(Ycz s ev rec Live)Slot Packet Cut _ Run).
intros h site name args x body ls ret v z Hit Eq Name At Here Pre En Call Bound.
change(List.In name(List.map strlit["warm_address";"is_account_alive";"get_account";"move_ether"] ++
[strlit "emit_transfer_log";strlit "htab_set"]))%list in Name.
apply in_app_or in Name as[Prefix|[<-|[<-|[]]]].
- exact(Yeop input ctxt s0 k Yz s hp s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P Ms(reached_root _ _)Fetch B Target Floor Order Cut Init Journal h site name args x body ls ret v z Hit Eq Prefix At Here En Call Bound Pre).
- exact(YlBL input ctxt s0 k Yz hp s s h site args x body ls ret v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Log Big Site U P Before After Ms(reached_root _ _)Fetch B Target Order Floor Cut Init Journal Hit Eq At Here En Call Bound Hp).
- exact(YlBK input ctxt s0 k Yz hp s s h site args x body ls ret v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Log Big Site U P Before After Ms(reached_root _ _)Fetch B Target Order Floor Cut Init Journal Hit Eq At Here En Call Bound Hp).
Qed.
End Qbcu.

Module QbKS.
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
Import list.
Import Qbe QaKG Qaqw Qiw Qxl QeL QY QT QaaD Qfq Qt5 QZ Qap QaF QbV QFC QaiY Qij QaV QhE Qnf QTs Qbr Qqw QatO Qj9 Qsb QaE8 QxX QQ QbZ QeV Qab Q3J Qd7 Qao QJ Qag Qis QN Qa3 Qk5 Qaz Qby Qa9U Qam.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Definition YbQ5(ev p:word 64):=
forall i,List.In i[64;72;96;192] ->p<>(ev+n2w i)%w.

Definition store_scratch {F}(s:state 64 F)ev rec l(x:state 64 F):=
qbb s ev rec x /\placeP x ev rec l /\
forall p,Yls ev rec p ->w2n rec<=w2n p ->YbQ5 ev p ->
cellP s ev rec p(memory s p) ->cellP x ev rec p(memory s p).

Lemma Yd0f {F}(s x z:state 64 F)ev rec l:
YG ev ->w2n rec+104<=w2n ev ->store_scratch s ev rec l x ->
qbb s ev rec z ->
(forall p,w2n rec<=w2n p ->YbQ5 ev p ->memory z p=memory x p) ->
store_scratch s ev rec l z.
Proof.
intros Fr Gap(_ & (_ & Bank & Handle) & Cells)Q Keep.
pose proof(proj1(proj1 Q))as St.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)
by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Symbol:forall i,List.In i[8;88;232] ->Yj z ev i=Yj x ev i).
{ intros i K;unfold Yj;apply Keep.
- rewrite Off by(cbn in K;intuition lia);cbn in K;intuition lia.
- intros j J Eq;apply(f_equal(@w2n 64))in Eq.
rewrite !Off in Eq by(cbn in K,J;intuition lia);cbn in K,J;intuition lia. }
split;[exact Q|];split.
- split;[exact St|];split.
+ intros base cap B C;rewrite Symbol in B,C by(cbn;auto);exact(Bank base cap B C).
+ rewrite Symbol by(cbn;auto);exact Handle.
- intros p Cl Hi Clear Init.
destruct(Cells p Cl Hi Clear Init)as(_ & Away & Eq).
split;[exact St|split].
+ intros base cap B C;rewrite Symbol in B,C by(cbn;auto);exact(Away base cap B C).
+ exact(eq_trans(Keep p Hi Clear)Eq).
Qed.

Lemma YfbF {F}(s x z:state 64 F)ev rec l:
YG ev ->w2n rec+104<=w2n ev ->store_scratch s ev rec l x ->
(forall k,List.In k QFC.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall p,w2n rec<=w2n p ->memory z p=memory x p) ->
store_scratch s ev rec l z.
Proof.
intros Fr Gap X Keys Words.
exact(Yd0f s x z ev rec l Fr Gap X
(YBb s x z ev rec Fr Gap Keys Words(proj1(proj1 X))(proj2(proj1 X)))
(fun p H _=>Words p H)).
Qed.

Lemma YloQ {F}(s t o:state 64 F)ev rec stmt r writers l:
Yj7 refund96(YEw writers)stmt=true ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,writers f=true ->YJ site f args ->
Yha stmt s(store_scratch o ev rec l)site f args) ->
store_scratch o ev rec l s ->evaluate(stmt,s)=(r,t) ->YaU r ->store_scratch o ev rec l t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=store_scratch o ev rec l).
assert(Data:forall x y,Yx y=Yx x ->Q x ->Q y).
{ intros x y Eq(B & Pl & Cells).
split;[exact(YoF o x y ev rec Eq B)|split;[exact(placeP_data x y ev rec l Eq Pl)|]].
intros p Cl Hi Clear Init;exact(cellP_data x y ev rec p _ Eq(Cells p Cl Hi Clear Init)). }
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _;exact(Data x y E)).

assert(Calls:forall site f args,YDL(YEw writers)f=true ->YJ site f args ->Yha stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply YsG;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold YEw in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- apply YsG;intros x b ls rt r0 z At(Ix & Ptr)En Body Fl.
split;[exact(YTY stmt s o ev rec site f args M Fr Gap Se Here x b ls rt r0 z At Ix En Body Fl)|].
destruct Ptr as(Pl & Cells).
split;[exact(Y1I stmt s ev rec l M Fr Gap site f args Se Here x b ls rt r0 z At Pl En Body Fl)|].
intros p Cl Hi Clear Init.
exact(YBk stmt s ev rec p _ M Fr Gap Cl site f args Se Here x b ls rt r0 z At(Cells p Cl Hi Clear Init)En Body Fl).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply YsG;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply YsG;intros x b ls rt r0 z At(Ix & Ptr)En Body Fl.
refine(Yd0f o x z ev rec l Fr Gap(conj Ix Ptr) (YaAb stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)_).
intros addr _ Clear.
assert(Away:forall i,List.In i[64;72;192] ->addr<>(ev+n2w i)%w)by(intros i I;apply Clear;cbn in I|-*;tauto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QTs.charge_lookup Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
exact(YF7(set_locals ls(dec_clock x))z ev _ YabE r0(proj1 Mx)Ev
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body _ Away).
- apply bool_decide_spec in Cr;subst f;apply YsG;intros x b ls rt r0 z At(Ix & Ptr)En Body Fl.
refine(Yd0f o x z ev rec l Fr Gap(conj Ix Ptr) (Yau6 stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)_).
intros addr _ Clear.
assert(Away:forall i,List.In i[64;72;192] ->addr<>(ev+n2w i)%w)by(intros i I;apply Clear;cbn in I|-*;tauto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QTs.YamB Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
exact(YF7(set_locals ls(dec_clock x))z ev _[strlit "min"]r0(proj1 Mx)Ev
(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw Body _ Away).
- exact(W site f args Wg Here). }

refine(Yawx stmt s Q Data(fun p=>refund96 p || arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Data x z(Ydf _(YbP 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold refund96 in Sp;destruct q;try discriminate Sp.
refine(Yd0f o x z ev rec l Fr Gap Ix
(proj1(Ycyp x z o ev rec _ _ r0(ev+n2w 112)%w(or_introl eq_refl)Sp Fr Gap(proj1 Ix)Body Fl))_).
intros addr _ Clear.
pose proof(proj1(proj1(proj1(proj1(proj1 Ix)))))as Ev.
lazymatch type of Body with evaluate(panLang.Store ?a ?e,x)=_ =>
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as <- <-;cbn in Fl;contradiction)
end.
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev dst v Sp Ev A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(YbE _ _ _ _ _ _ A V Body))).
apply Clear;cbn in In|-*;tauto.
Qed.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YbQ6 {F}(s h t:state 64 F)ev rec kb bs lower r l:
mapped h ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart ->
(forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbRu s h ev rec lower ->
store_scratch s ev rec l h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->store_scratch s ev rec l t.
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
refine(YloQ h t s ev rec _ r Ycb6 l store_checked M Fr Gap _ Live Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold Ycb6 in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(W & Ptr)En Body Flow.
pose proof(Ycz x ev rec(proj1(proj1 W)))as Floor.
destruct(Ywn guestFn_op_sstore h x z site args b ls rt o kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
refine(YfbF s x z ev rec l Fr Gap(conj W Ptr)_ _);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At(W & Ptr)En Body Flow.
pose proof(Ycz x ev rec(proj1(proj1 W)))as Floor.
pose proof(YcV _ _ _ _(proj1 M)At)as C.
assert(Quiet:Yeu f=true)by(destruct Ch as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YJT)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YKH(set_locals ls(dec_clock x))z v(YE bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)
as(G & _ & _ & _ & Words & _).
refine(YfbF s x z ev rec l Fr Gap(conj W Ptr)_ _);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits(N.le_trans _ _ _ Floor A)))).
+ pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Enter.
pose proof(Ya4 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(In:List.In f Yah2)by(unfold Yah2;cbn[List.map List.In];intuition congruence).
destruct(Frames site f args x b ls rt v z In At Here W En Body ltac:(lia))as(G & Words).
exact(YfbF s x z ev rec l Fr Gap(conj W Ptr)G Words).
Qed.
End QbKS.

Module QaLs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qkh Qart QbjZ QL4 QT QlJ QRi Qgw Qfq QeJ QaK QZ Qap Qf7 QbQ Qaj QuH QGB QaV QhE Qsb QaE8 QdN QQ QbZ QbS QqM Qab Qai QJ Qac Qag QaHD QbY1 QaL2 QavB Qck7 QbKS QW4 QeX QjA Qaa QN Qaq QG Qaz Qby Qsq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem Ygy3 input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 85)) ->
evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->
YG ev ->w2n rec+104<=w2n ev ->YcZ s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->Ywo lower s ev rec ->
nested_frames root stack((ev,rec)::tail) ->Yab s ev ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->YeG s t bs tx msg fence first ->
Yd0j start lower s ev rec msg ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,Yef s p base len ->
forall watch,YA base len watch ->YeO7 s lower ev rec msg watch) ->
xinv ev rec tail l t /\YdV s t ev rec /\
(forall p,YdW s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Memory Nest Buf C Move Tables Extra.
pose proof X as(St & (Act & _) & Place).
pose proof(Yat1 input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(Yfb input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left & Right).
change(w2n hp<=scratchStart)in Lim.
assert(Handler:forall h y r,reached Yz s(Yh guestFn_op_sstore)h ->
Yl h=Yl s ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->
Yaf r ->store_scratch s ev rec l y).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yh guestFn_op_sstore)h p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u Here;pose proof(Yn _ _ _ _ _ _ At Here)as Path.
destruct(Ylm input ctxt s0 k s p u D Site Path)as(b & Hb & Sk).
rewrite(YDW s u _(proj1 Ms)Path),Bs in Hb;injection Hb as <-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
refine(YbQ6 s h z ev rec kb bs lower r l Mh Fr Gap K ltac:(lia)ltac:(lia)All(Frames h At E)_ Body Flow ltac:(lia)).
split;[exact(YgC s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
split;[exact(placeP_data s h ev rec l(f_equal(@Yx _)E)(conj St Place))|].
intros p _ _ _ Cell;exact(cellP_data s h ev rec p _(f_equal(@Yx _)E)Cell). }
destruct(Ydbu s t ev rec Fetch Ms Fr Gap St Buf
(fun h At E _ _ y r Body Flow=>proj1(Handler h y r At E Body Flow))Run)as((_ & Obs) & _).
pose proof(YdTM s t ev rec l 85 _ _ sstore_route sstore_fn Fetch Ms Fr Gap
(fun h y r At E Body Flow=>proj1(proj2(Handler h y r At E Body Flow)))Run)as Post.
assert(Keep:forall p,YdW s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(YDs s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear & Hand & _ & Above & Live).
assert(Safe:YbQ5 ev addr).
{ intros i I Eq;apply(f_equal(@w2n 64))in Eq.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
rewrite Off in Eq by(cbn in I;intuition lia).
destruct(YxU s ev rec hp addr(Yev s ev rec Act)Fr Hp A)as[Low|[Mid|[->| ->]]];
rewrite ?Off in Eq by lia;cbn in I;intuition lia. }
refine(Yb9O Yz s s t ev rec 85 _ _ _ sstore_route sstore_fn
(reached_root _ _)Fetch Ms Fr Gap(Ycz s ev rec St)Hand _ Run).
intros h y r At E Body Flow;exact(proj2(proj2(Handler h y r At E Body Flow))addr Clear Above Safe Live). }
assert(Heap:forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,Yef s p base len ->
forall addr,YA base len addr ->memory t addr=memory s addr).
{ intros p r Member base len Seg addr Cell.
refine(Yloh input ctxt s0 k s t ev rec tail lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Site Fetch Run Time St Buf Fr Gap L C Memory p r Member base len Seg addr Cell _).
refine(Yj06 input ctxt s0 k lower s ev rec msg addr D Site U P _
(Yj1g start s lower ev rec msg addr Tables(Extra p r Member base len Seg addr Cell))).
rewrite Run;exact Time. }
pose proof(Yb7e s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New & _).
exact(conj New(conj Obs Keep)).
Qed.
End QaLs.

Module Qbe2.
Import Qp7 QCE Qh5 QaBp Qar.
Import Qj9 QaGz QT Qao Qa3.
Import Qarv.
Import Qa0o Qbcu QqV Quj QvZ QlB QpW Qkv QiD Qte.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy QeD Qb9 QaK Qbj Qcc QaE QbQ Qaj QbE Qa5 QQ QaQ QbS Qab Qai QJ Qac QaAr Qlc QiS Quk Qgd Qao3 Qs3 QaLs QaHD Qot Qatd QuO QkL Qlr Qavf Qapf QeX QjA QaR QN Qaq QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Ygy4 input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->Yp0 start lower ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<=clock x ->Live x ->forall a,Yl a=Yl x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) ->
(forall x,Live x ->exists owns,YZ x bs tx msg fence first owns /\YiM head msg owns) ->
YcDv start head lower bs tx msg fence first(payment_history Live head)pl rows n bo arr log builder ->
let Aux:=fun x=>Ym4 bs tx msg fence first x /\Yob head bs msg x in
YeO8 start head lower bs tx msg fence first Live Aux.
Proof.
intros D start U P At Sites RootAt Heap Edges Aux x y j Past On Run Next Lx H Ly Cut W Bank Full Floor Own Res Logs
(Keys & Targets)pc u b a Pc Site Fetch Other Body End Here Bound NC EndFull No Writer Move Copy root stack ev rec tail l Nest Chain X Buf Order.
pose proof(history_next Live head x y H Past On Run Lx(fun _=>Ly))as Hy.
assert(Test:Ya0O a b).
{ split;[split;[exact No|unfold YakB;tauto]|exact Writer]. }
pose proof(Edges x y j Past On Run Next(conj Lx H)(conj Ly Hy)Cut W Bank Keys Targets
pc u b(conj NC(conj Pc EndFull))Here Fetch Test Body ev rec tail Chain)as StoreCalls.
pose proof(YAn(dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(YwX _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\YdU(dec_clock x)))by(intros[I _];contradiction).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Entry.
assert(TimeX:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock y<=clock x-1)in Tk;lia).
destruct(RootAt x Past On TimeX Lx a eq_refl)as(Tables & FloorR & LeftJ & RightJ & ActWarm & IxLive & CallerLinks & Jname & Jcap).
destruct(Heap x Lx)as(owns & RuntimeAtX & RootQuery).
assert(Target:Yl5 bs tx msg fence first x ev).
{ destruct(classic(Ysu x ev rec tail))as[Saved|Missing].
- exact(YtE x bs tx msg fence first ev rec tail Chain Keys Saved).
- refine(YtR head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(YtT head bs msg x ev rec tail Targets Chain Missing). }
pose proof ActWarm as(e & r & aa & ak & _ & _ & _ & L).
pose proof L as((E & R & _) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YD in E,A;rewrite A in E;injection E as <-.
pose proof(proj1(proj1 X))as(_ & R0 & _).
rewrite R0 in R;injection R as <-.
assert(Eq:Yl a=Yl x)by reflexivity.
assert(C:Ycn a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(region & Rt & All).
exists region;split;[exact(Ya1 x a bs tx msg fence first Eq region Rt)|].
intros p rr I base len Item;apply(All p rr I base len).
change(Yef(Yl x)p base len);rewrite <-Eq;exact Item. }
assert(Ba:Yab a ev)by(change(Yab(Yl a)ev);rewrite Eq;exact Buf).

split.
2:{ intro Byte.
pose proof(proj1(proj2(proj2 Sites)))as Destruct.
pose proof(Destruct head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body EndFull Fetch Byte ev rec Entry Fr Gap)as Fields255.
assert(Fa:eval a Yan=Some(ValWord(n2w 255)))by(rewrite Fetch;unfold w2w;now rewrite Byte).
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first
D Site(Yiw a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as CallLayout.
pose proof(Yqp bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YUj x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Entry)
as(_ & Links & W1 & W2).
pose proof Tables as(hp & _ & _ & _ & Ptr & _).
assert(Ca:YaK a ev rec tail).
{ destruct Chain as(Ev & Cur & Ch);exact(conj Ev(conj Cur(Yim x a ev rec _ eq_refl Ch))). }
destruct(YcOl input ctxt s0 k a u ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp
D U P Site Fa Body Bound CallLayout Links(YfS bs tx msg fence first x a ev eq_refl Target)
Jname Fields255 LeftJ RightJ Ca Nest X Ptr Ba C
(Ysf x a bs tx msg fence first ev Eq(Logs ev rec tail Chain ev rec(or_introl eq_refl)))
(YD6 x a Eq Order))as(Headers & J).
refine(Yitl start x a u y root stack ev rec tail l bs tx msg fence first hp Eq End _
Chain Nest Full Floor Own Order X Ptr Move Headers J).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock y<=clock x-1)in Tk;lia. }
intro WriteOp.
destruct(StoreCalls WriteOp)as(Source & Protect).
pose proof(Protect C)as Clear.
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Sites))))))as Writes.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body EndFull Fetch WriteOp ev rec Entry Fr Gap)as Cells.
assert(Fa:eval a Yan=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite WriteOp).
pose proof(YdsB input ctxt s0 k lower a ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))
D Site(proj1(proj1 Entry))ActWarm IxLive
(YfS bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)
FloorR LeftJ RightJ
(YdZ5 input ctxt s0 k lower a ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))
D Site(proj1(proj1 Entry))ActWarm IxLive CallerLinks
(YfS bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)
Jname ltac:(rewrite Body;exact Bound)Source))as Duties.

refine(Ygy3 input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak
D Site Fa Body X Fr Gap(proj2 L)U P Bound Cells Nest Ba C Move
(Ydyk input ctxt s0 k lower a ev rec msg D Site U P ltac:(rewrite Body;exact Bound)
(path_mapped _ _ _ _ M Site) (YdJl start lower a ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))Duties))
_).
intros p r I base len Rel watch Cell.
refine(YhdC a lower ev rec msg watch
(Ygyz input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first((ev,rec)::tail)
D Site ActWarm(proj1 Source)C Clear p r I base len Rel watch Cell)
_ _).
2:{ intros h AtH EqH site args x' body ls rt v z Lex Call Q En Run' Time'.
apply(proj2(proj2(Duties h AtH EqH)site args x' body ls rt v z Lex Call Q En Run' Time')watch).
intros kb Kb Pass prior address lo items Guard Rows.
pose proof(Guard C p r I base len Rel)as Away.
destruct C as(owns0 & RT & Above).
destruct(Above p r I base len Rel)as(Own0 & High).
exists(Y6Z base len),base,len,prior,address,lo,items.
split.
- apply Pass;refine(Yd4 a bs tx msg fence first owns0 _ _ RT).
intros b0 n0(-> & ->);exact Own0.
- refine(conj(conj eq_refl eq_refl)(conj High(conj Cell(conj Away _)))).
exact(YcK x' (set_locals ls(dec_clock x'))bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
LeftJ RightJ eq_refl Rows). }
intros h AtH EqH site args x' body ls rt v z Lex Call En Run' Time'.
pose proof(YfS bs tx msg fence first x a ev eq_refl Target)as Ta.
destruct(YbFR input ctxt s0 k a h ev bs pl rows n bo arr tx log builder msg fence first
D Site AtH EqH(proj1(proj1 Entry))ActWarm IxLive Ta(proj1 Source))
as(_ & kb & cm & target & _ & _ & Kb & _ & _ & PtrH & CellH & _).
exact(proj2(YaLh input ctxt s0 k lower a ev bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))
D Site(proj1(proj1 Entry))ActWarm IxLive CallerLinks Ta U P ltac:(rewrite Body;exact Bound)
(path_mapped _ _ _ _ M Site)Jname Source
h AtH EqH kb cm target Kb PtrH CellH site(strlit "get_storage")args x' body ls rt v z
(or_intror(or_intror eq_refl))Lex Call En Run' Time')eq_refl watch).
Qed.
End Qbe2.

Module QbnY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD QJf Qb9 QaK Qbj Qcc QaE QbQ QbE Qa5 Qai QJ Qac QgK QaAs QaKM Qs3 QcLb QeX QjA QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YdKB input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<=clock x ->Live x ->
forall a,Yl a=Yl x ->
YlD bs pl rows n bo arr tx log builder msg fence first a) ->
YcWy start head lower bs pl rows n bo arr tx log builder msg fence first Live ->
YaI3 start head lower bs tx msg fence first Live(fun v=>v=84).
Proof.
intros D start U P Tables LoadAt x Prefix On TimeX LiveX a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x Prefix On TimeX LiveX a Eq)as(e & r & aa & ak & Fr & _ & Gap & L).
pose proof L as((E & R & _) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YD in E,A;rewrite A in E;injection E as <-.

pose proof(proj1(proj1 X))as(_ & R0 & _).
rewrite R0 in R;injection R as <-.
unfold w2w in Fetch;change(w2n op=84)in Byte;rewrite Byte in Fetch.
assert(C:Ycn a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns & Rt & All).
exists owns;split;[exact(Ya1 x a bs tx msg fence first Eq owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(Yef(Yl x)p b len);rewrite <-Eq;exact Item. }
assert(Ba:Yab a ev)by(change(Yab(Yl a)ev);rewrite Eq;exact Buf).

destruct(LoadAt x Prefix On TimeX LiveX a u Eq Site Fetch Run Time ev rec tail Chain C)as(Owner & Apart).
destruct(YaDx input ctxt s0 k a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D Site(proj2 L)Owner)as(Head & Recipient).
refine(Yj1M input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak
D Site Fetch Run X Fr Gap(proj2 L)U P Time Head Nest Ba C Move _).
refine(Yiwv input ctxt s0 k lower a ev rec tail bs pl rows n bo arr tx log builder msg fence first aa ak
D Site U P _(proj1 X)Fr(proj2 L)_ Recipient C Apart).
- rewrite Run;exact Time.
- intros kb K.
destruct(YnJ input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site Owner K)
as(_ & ws & item & _ & Work & _ & _ & _ & Pre & Sep).
exists ws,item;exact(conj Work(conj Sep(YcD a(Yl a)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pre))).
Qed.
End QbnY.

Module Qb4Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QuN Qd6 Qbe Qxu Qaqw Qa9E QaGx QaWQ QHj QaQ7 QT Qjf Qfq Qb8 FirstDirectRows QFB Qy3 QEK QaK QZ Qap QFC QaD QaV Qsg Qnf QQ Qa6 QEi Qbp Qis QaG QN Qa3 Qaz Que Qby Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

 
Lemma Yf7b {F}(h x z:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->
Ydo h x ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->
Ydo h z ev rec.
Proof.
intros Fr Gap(Live & Obs)Keys Words.
pose proof(Ycz x ev rec Live)as Lo.
split;[exact(YIs x z ev rec Fr Gap Keys(fun a A=>Words a(N.le_trans _ _ _ Lo A))Live)|].
intros a A;rewrite Words;[exact(Obs a A)|].
pose proof(Ycz x ev rec Live)as Floor.
destruct A as[[(off & Small & ->)|Hi]_];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Theorem YlDB {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
Yaw h ev rec ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
Ydo h t ev rec.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(YaAd(Yh guestFn_op_tstore)h(fun x=>Ydo h x ev rec)
(fun x y H _ _ W=>YqN h x y ev rec H W)YJD _ M tstore_checked r t
(conj Live(fun _ _=>eq_refl))Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold YJD in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply YsG;intros x b ls rt o z At Bank En Body Flow.
exact(YjI _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At Bank En Body Flow).
- intros x b ls rt o z At W(vs & A & L & _)Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(YbP 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(YqN h x z ev rec D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(Ywn guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(Yf7b h x z ev rec Fr Gap W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
apply(Yf7b h x z ev rec Fr Gap W).
+ exact(YaeK x z args b ls rt o(YcV _ _ _ _(proj1 M)At)En Body).
+ assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(YaeM h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.

Theorem Yd2Y {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first kb:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->
Ydo s t ev rec.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Before After J Cap Sk Order Fetch Run.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & _).
change(w2n Yy)with scratchStart in Top.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fn:FLOOKUP Yi(strlit "op_tstore")=Some([],(Yh guestFn_op_tstore,One)))by(vm_compute;reflexivity).
set(h:=set_locals FEMPTY(dec_clock(YaY s(n2w 93)))).
pose proof(Yhy s h _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rh.
pose proof(YR5 h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YR7 h bs pl rows n bo arr tx log builder msg fence first ev kb
(YR6 h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(Action:forall z r,evaluate(dispatcher,YaY s(n2w 93))=(r,z) ->Yaf r ->
Ydo s z ev rec).
{ intros z r Step Good.
refine(Yx6(YaY s(n2w 93))z _ _ _
(fun x=>Ydo s x ev rec)r tstore_route
(YwS _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq B;exact(YqN s x y ev rec Eq B).
- intros y o Body Flow.
exact(YlDB h y bs pl rows n bo arr tx log builder msg fence first ev rec kb o
Ms Ready(proj1(proj1 Live))Fr Gap Kb Fit Before After J Cap Sk Order Live Body Flow). }
exact(Y3o s t ev rec _ Fetch Ms Fr Gap Action Run).
Qed.
End Qb4Q.

Module QcL9.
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
Import Qkh Qart QbjZ QbYP QlJ Qgw Qfq Qb8 QeJ QFB Qy3 QEK QaK Qap QbQ Qaj QuH QGB QaD QhE QQ QbS Qbp QqM Qab QJ QfY Qag QW4 Qb4Q QeX QjA QaG QN Qaq QG Qae.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

 
Theorem Yj1T input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->
YG ev ->w2n rec+104<=w2n ev ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
nested_frames root stack((ev,rec)::tail) ->Yab s ev ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->YeG s t bs tx msg fence first ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,Yef s p b len ->
forall x,YA b len x ->memory t x=memory s x) ->
xinv ev rec tail l t /\YdV s t ev rec /\
(forall p,YdW s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move Heap.
pose proof X as(St & _ & Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof R as(hp & old & fresh & warm & Hp & _ & Lim & BFit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(Ylm input ctxt s0 k s _ _ D Site(reached_root _ _))as(b & B & Sk).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Ycz s ev rec St)as Low.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
destruct(Yd2Z s t ev rec l bs pl rows n bo arr tx log builder msg fence first kb
Ms Fr Gap(conj(conj St Place)Buf)R Key LoK Hi Before After J Cap Sk Order Fetch Run)as(Post & _).
destruct(Yd2Y s t ev rec bs pl rows n bo arr tx log builder msg fence first kb
Ms Fr Gap St R Key LoK Hi Before After J Cap Sk Order Fetch Run)as(_ & Obs).
assert(Keep:forall p,YdW s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(YDs s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear & Hand & _ & Above & Live).
refine(YTS _ start s t ev rec 93 _ ltac:(cbn;tauto)Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(Ycd s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(YR5 h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(YR7 h bs pl rows n bo arr tx log builder msg fence first ev kb
(YR6 h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Hst:Yaw h ev rec)by exact(Yei s h ev rec(f_equal(@Yx _)E)St).
rewrite <-(f_equal(@memory _ _)E:memory h=memory s).
refine(Yd2D h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr
(path_mapped _ _ _ _ M Hit)Ready(proj1(proj1 Hst))Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia)Clear _ _);try now rewrite G.
- rewrite(f_equal(@memory _ _)E:memory h=memory s);exact(cellP_data s h ev rec addr _(f_equal(@Yx _)E)Live).
- now left. }
pose proof(Yb7e s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New & _).
exact(conj New(conj Obs Keep)).
Qed.
End QcL9.

Module QcMa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import alignment.
Import QaA Qf8 QbL Qbe QaB Qb9 Qa6V QaQ8 QdP QT QX0 Qro QaBE Qdl FirstDirectRows QGT Qqa Qt5 Qy3 Qap QlZ Qij QaD QaV QQ Qa6 QeV Qat QsS Qd7 QDh Qh7 Qao QJ Qac Qalx QaG QaR QN Qaq QtW Qa3 Qaz Qby QaO Qad Qav Qaeo Qae.
Import QxD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Local Example journal_parameters:
sget(Qh7.params(strlit "jset"))(strlit "key")=Some One /\
sget(Qh7.params(strlit "jset"))(strlit "value")=Some One /\
sget(Qh7.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma packet_word_frame {F}(x y:state 64 F)bs tx log msg fence first addr:
Yl y=Yl x ->journal_word x bs tx log msg fence first addr ->journal_word y bs tx log msg fence first addr.
Proof.
intros Eq(owns & b & n & R & Rest).
exists owns,b,n;exact(conj(Ya1 x y bs tx msg fence first Eq owns R)Rest).
Qed.

Theorem owner_jcall_packet {F}(u t:state 64 F)g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr:
Yb5v u args bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
g=strlit "jset" \/g=strlit "jdel" ->
QJ.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->
journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros(M & Ru & _ & J & Cap & Ts & row & rest & Row & ->)Before After Hg En Run Item.
destruct(YaB0 u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab & T & Slot).
pose proof(QtW.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
set(s:=set_locals ls(dec_clock u))in *.
assert(Ms:mapped s)by(destruct M as(C & D);split;[exact C|exact D]).
pose proof(Yhy u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk & Sv & Dk).
destruct Hg as[->| ->].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QGT.Yawp)as ->.
destruct(So _ _ Sk)as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] & V & Shv);try discriminate Shv.
exact(packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value addr
Ms Rs Before After J Cap Row Slot T K V(reached_root _ s)Run(packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QGT.Yawn)as ->.
destruct(So _ _ Dk)as([[key]| |] & K & Sh);try discriminate Sh.
exact(packet_jdel _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret addr
Ms Rs Before After J Cap Row Slot T K(reached_root _ s)Run(packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
Qed.
Theorem transient_journal_packet {F}(e u:state 64 F)q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t addr:
mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
sok(params(strlit "set_transient_storage"))e ->
lreach(Yh guestFn_set_transient_storage)e q u ->YJ q g args ->g=strlit "jset" \/g=strlit "jdel" ->
QJ.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->
journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow Item.
pose proof(Yc9a e u q g args bs pl rows n bo arr tx log builder msg fence first
M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:Yeu g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(YcG u t g args b ls rt r(proj1(proj1 Owner))Quiet Enter Run Flow)
as(ret & ->).
exact(owner_jcall_packet u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr
Owner Before After Kind Enter Run Item).
Qed.
Definition journal_tail_packet {F}(e:state 64 F)bs tx log msg fence first addr:=
forall u t g args ret,
lreach Yzj e(panLang.Call(Some(None,None))g args)u ->
g=strlit "jset" \/g=strlit "jdel" ->
evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.

Lemma transient_packet_tail {F}(e:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
sok(params(strlit "set_transient_storage"))e ->journal_tail_packet e bs tx log msg fence first addr.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run Item.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(YbI _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:QJ.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(Y0O _ _ _ _ _ Call))). }
exact(transient_journal_packet e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z addr
M R Before After J Cap Sk Order So L(conj eq_refl eq_refl)Kind En Body Logic.I Item).
Qed.

Theorem transient_packet_word {F}(e t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:
mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
sok(params(strlit "set_transient_storage"))e ->
evaluate(Yzj,e)=(Some(panSem.Return ret),t) ->
journal_word e bs tx log msg fence first a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run Item.
change(memory t a=memory e a).
pose proof(transient_packet_tail e bs pl rows n bo arr tx log builder msg fence first a M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & _ & Hi & _ & TxF & FM & MF & FH & _).
destruct Item as(owns & base & len & Rt & O & High & Cell).
pose proof Rt as(hh & _ & _ & _ & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(E:hh=h)by(unfold Yo in Hp,Ph;rewrite Hp in Ph;now injection Ph);subst hh.
assert(Off:w2n(YE bs)+52<=w2n a /\w2n a+8<=w2n h).
{ pose proof(proj2(proj2(Bnd base len O)))as End;unfold YA in Cell;destruct High as[H|[H _]];destruct Order;lia. }
assert(Past:w2n(YE bs)+52<=w2n a)by(destruct Order;lia).
assert(Fit:w2n(YE bs)+52<=scratchStart)by
(destruct Order;change scratchStart with 2952790016;rewrite YD0 in Hi;lia).
cbn[Yzj Yh guestFn_set_transient_storage body]in Run.
destruct(YvS Yzj e e t _ _ _ _ _ ret(lr0 _ _)Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qij.lookup_body e _ _ _ _ _ _ _ _ C En1 YatL)as ->.
destruct(Yjn(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1 & W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(YvS _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(YcV _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(YbP 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_intror Past)). }
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & Be2 & _).
pose proof(Yp6 e bs tx msg fence first owns _ Rt R)as Both.
set(wide:=fun p k=>owns p k \/YR bs pl rows n bo arr tx log builder fence first p k).
assert(R2:YZ x2 bs tx msg fence first wide).
{ refine(YaI1 e x2 bs tx msg fence first wide Both _(proj1 Order)(proj2 Order)_ _ _ _).
- right;left;apply Qf8.active_key_region.
- change(globals z2=globals e);rewrite G2;exact G1.
- change(memaddrs z2=memaddrs e);rewrite Dom2;exact D1.
- change(be z2=be e);rewrite Be2;exact B1.
- intros p A;change(memory z2 p=memory e p);rewrite W2;exact(W1 p A). }
assert(Item2:journal_word x2 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R2(conj(or_introl O)(conj High Cell))). }
rewrite <-Same.
destruct(YaLE _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- exact(Tail x2 t2 _ _ ret(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey Item2).
- pose proof(YcV _ _ _ _ C Ln)as C2.
destruct(YvS _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(YdY _ _ _ _ _ _ _ _ Yet D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(YdK(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & Gl).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(YaB(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
destruct(Y6N _ _ _ _ E5)as(_ & G5 & _ & Writes).
assert(Keep:forall p,w2n p+8<=w2n h ->memory x5 p=memory x2 p).
{ intros p Old;rewrite Writes;[change(memory z4 p=memory x2 p);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite Yni in D.
injection D as <-;injection E as <-;apply YaaM;[lia|].
change(w2n h+8*4<dimword 64);rewrite YD0 in Lim;change(dimword 64)with 18446744073709551616;lia. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4' & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:YZ x5 bs tx msg fence first wide).
{ refine(YEO x2 x5 bs tx msg fence first h(Yaa h(n2w 32))wide R2 _ _ _ _ _ _ _ _ Keep).
- change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
- unfold Yo;rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- unfold Yaa;apply aligned_align.
- split;[lia|exact Lim].
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite D5;exact D4'.
- rewrite B5;exact B4'. }
assert(Item5:journal_word x5 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R5(conj(or_introl O)(conj High Cell))). }
exact(eq_trans(Tail _ _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl)Rest Item5)(Keep a(proj2 Off))).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem tstore_site_packet {F}(h y t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
lreach(Yh guestFn_op_tstore)h p y ->YJ p(strlit "set_transient_storage")args ->
QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(r,t) ->Yaf r ->
journal_word y bs tx log msg fence first addr ->memory t addr=memory y addr.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow Item.
destruct(YaEO h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq & Mc & Gc).
pose proof(YcV _ _ _ _(proj1 M)L)as C.
assert(Quiet:Yeu(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret & ->).
pose proof(QtW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YayD)as ->.
exact(transient_packet_word _ t bs pl rows n bo arr tx log builder msg fence first ret addr
Mc(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq)Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk)Order So Run(packet_word_frame y(set_locals ls(dec_clock y))bs tx log msg fence first addr eq_refl Item)).
Qed.
End QcMa.

Module QcMb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA Qata QT QxC Qy3 QZ Qap QkV QQ QjK Qao QJ Qalx Qi8 QN Qa3 Qad.
Import QxD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Theorem tstore_packet_entry {F}(h y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
lreach(Yh guestFn_op_tstore)h p y ->YJ p(strlit "set_transient_storage")args ->
QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->
w2n kb+32<=w2n bs ->journal_word h bs tx log msg fence first addr ->
journal_word y bs tx log msg fence first addr.
Proof.
intros M Rh Ev Fr Kb Fit L Hc En KeyFit(owns & base & len & R & Item & Floor & Cell).
pose proof(proj1 M)as C;pose proof(YsU ev Fr)as(EvHi & EvLo);change scratchEnd with 2965299200 in EvHi.
assert(Off:forall k a,k<=184 ->YEn ev kb a ->a<>(ev+n2w k)%w).
{ intros k a K(S & _)Q;subst a;rewrite Yq in S by(change(dimword 64)with 18446744073709551616;lia);lia. }
cbn[Yh guestFn_op_tstore body]in L.
Ltac nc E0 Hc:=rewrite E0 in Hc;cbn[YJ]in Hc;first[(destruct Hc as[Q _];vm_compute in Q;discriminate Q)|destruct Hc].
apply Yew in L;destruct L as[[E0 _]|[L|(x1 & E1 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(reader_call h x1(strlit "require_not_static")[]C ltac:(vm_compute;reflexivity)E1)as(M1 & G1 & D1 & B1 & C1 & _).
assert(C1':code x1=Yi)by(rewrite C1;exact C).
apply Yhi in L;destruct L as[[E0 _]|(b2 & ls2 & rt2 & v2 & z2 & En2 & Run2 & _ & _ & L)];[nc E0 Hc|].
destruct(Yasw x1 b2 ls2 rt2 v2 z2 ev C1' ltac:(rewrite G1;exact Ev)En2 Run2)as(G2 & D2 & B2 & C2 & M2).
set(x2:=set_var(strlit "kv")v2(set_locals(locals x1)z2))in L.
assert(Cx2:code x2=Yi)by exact(eq_trans C2 C1').
assert(Gx2:globals x2=globals h)by exact(eq_trans G2 G1).
apply Yhi in L;destruct L as[[E0 _]|(b3 & ls3 & rt3 & v3 & z3 & En3 & Run3 & _ & _ & L)];[nc E0 Hc|].
destruct(Yasw x2 b3 ls3 rt3 v3 z3 ev Cx2 ltac:(rewrite Gx2;exact Ev)En3 Run3)as(G3 & D3 & B3 & C3 & M3).
set(x3:=set_var(strlit "v")v3(set_locals(locals x2)z3))in L.
assert(Cx3:code x3=Yi)by exact(eq_trans C3 Cx2).
assert(Gx3:globals x3=globals h)by exact(eq_trans G3 Gx2).
apply Yew in L;destruct L as[[E0 _]|[L|(x4 & E4 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(Ybcr x3 x4 _ ev Cx3 ltac:(rewrite Gx3;exact Ev)E4)as(G4 & D4 & B4 & C4 & L4 & M4).
assert(Cx4:code x4=Yi)by(rewrite C4;exact Cx3).
assert(Gx4:globals x4=globals h)by(rewrite G4;exact Gx3).
apply Yl1 in L;destruct L as[[E0 _]|(v5 & Ev5 & _ & L)];[nc E0 Hc|].
cbn[eval]in Ev5;rewrite Gx4,Kb in Ev5;injection Ev5 as <-.
set(x5:=set_var(strlit "key")(ValWord kb)x4)in L.
apply Yew in L;destruct L as[[E0 _]|[L|(x6 & E6 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(YbaI x5 x6 _ _ kb Cx4 ltac:(unfold x5;lk;reflexivity)Fit E6)as(G6 & D6 & B6 & C6 & L6 & M6).
assert(Cx6:code x6=Yi)by(rewrite C6;exact Cx4).
assert(Gx6:globals x6=globals h)by(rewrite G6;exact Gx4).
apply Yl1 in L;destruct L as[[E0 _]|(v7 & _ & _ & L)];[nc E0 Hc|].
set(x7:=set_var(strlit "target")v7 x6)in L.
apply Yew in L;destruct L as[[E0 _]|[L|(x8 & _ & L)]];[nc E0 Hc| |exfalso;refine(YnX _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity].
destruct(call_leaf _ _ _ _ _ L)as(_ & ->).
exists owns,base,len;split;[|exact(conj Item(conj Floor Cell))].
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as Tables.
assert(Prefix:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
refine(YbTX h x7 bs tx msg fence first owns _(w2n bs)R Tables Prefix(N.le_refl _)_ _ _ _ _ _).
- exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))Gx6).
- exact(eq_trans D6(eq_trans D4(eq_trans D3(eq_trans D2 D1)))).
- exact(eq_trans B6(eq_trans B4(eq_trans B3(eq_trans B2 B1)))).
- intros hp Hp a Lo Hi.
pose proof R as(top & _ & _ & _ & H & _ & Cap & _).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
change(w2n hp<=scratchStart)in Cap.
assert(Side:YEn ev kb a)by(split;[lia|right;lia]).
change(memory x6 a=memory h a).
rewrite(M6 a(proj2 Side));change(memory x4 a=memory h a).
rewrite(M4 a(Off 64 a ltac:(lia)Side)(Off 184 a ltac:(lia)Side)).
change(memory z3 a=memory h a);rewrite(M3 a(Off 16 a ltac:(lia)Side)).
change(memory z2 a=memory h a);rewrite(M2 a(Off 16 a ltac:(lia)Side)).
rewrite M1;reflexivity.
Qed.
End QcMb.

Module QayV.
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
Import Qd6 Qbe Qkh Qxu QaVh Qaqw QaGx QaWQ QT QlJ Qel Qgw Qfq Qb8 QeJ QFB Qy3 QEK QaK Qap QFC QbQ Qaj QuH QGB QaD QaV QhE Qnf QQ Qa6 QbS QEi Qbp QqM Qab QJ QfY Qag Qalx QcL9 QUk QW4 QcMa QcMb Qis QeX QaG QN Qaq Qa3 QG Qk5 Qaz Qby Qae.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Theorem transient_packet_body {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
scratchStart<=w2n rec ->Yaw h ev rec ->
evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
w2n kb+32<=w2n bs ->
Yls ev rec addr ->cellP h ev rec addr(memory h addr) ->
journal_word h bs tx log msg fence first addr ->
cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp & _ & _ & _ & _ & _ & _ & BT & TF & FM & Top & FitM & _).
assert(Bounds:w2n bs<=w2n addr /\w2n addr+8<=scratchStart).
{ destruct Mode as(owns & base & len & (top & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) & O & High & Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Lim;unfold YA in Cell;destruct High as[H|[H _]];destruct Order;lia. }
destruct Bounds as(AfterMsg & LowWord).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(YZa(Yh guestFn_op_tstore)h P Move YJD _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold YJD in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply YsG;intros x b ls rt o z At Current En Body Flow.
exact(YBk _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W(vs & VsArgs & Lk & _)Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbP 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(Ywn guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(YIs x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))as Stack.
assert(Away:w2n kb+32<=w2n addr)by lia.
exact(YVx z ev rec _ _ LowWord Stack
(eq_trans(Words addr(or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(YaeM h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a(N.le_trans _ _ _ Lo Addr)). }
pose proof(YIs x z ev rec Fr Gap
(YaeK x z args b ls rt o(YcV _ _ _ _(proj1 M)At)En Body)High(proj1 Current))as Stack.
exact(YVx z ev rec _ _ LowWord Stack
(eq_trans(tstore_site_packet h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o addr
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow
(tstore_packet_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt addr M Rh Ev Fr Kb Fit64 At Here En Kgap Mode))(proj2(proj2 Current)))).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem transient_packet_observe input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->Yaw s ev rec ->
YG ev ->w2n rec+104<=w2n ev ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros D start Site Fetch Run St Fr Gap R Before After J Cap Mode.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof R as(hp & old & fresh & warm & _ & _ & Lim & BFit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(Ylm input ctxt s0 k s _ _ D Site(reached_root _ _))as(b & B & Sk).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Ycz s ev rec St)as Low.
assert(Cells:Yls ev rec addr /\Yen ev rec addr /\cellP s ev rec addr(memory s addr)).
{ apply YSY;[exact Fr|exact Gap|exact St|].
destruct Mode as(owns & base & len & (top & _ & _ & _ & _ & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) & O & High & Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Bound;unfold YA in Cell;lia. }
destruct Cells as(Clear & Hand & Live).
refine(YTS _ start s t ev rec 93 _ ltac:(cbn;tauto)Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(Ycd s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(YR5 h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(YR7 h bs pl rows n bo arr tx log builder msg fence first ev kb
(YR6 h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Hst:Yaw h ev rec)by exact(Yei s h ev rec(f_equal(@Yx _)E)St).
rewrite <-(f_equal(@memory _ _)E:memory h=memory s).
refine(transient_packet_body h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr
(path_mapped _ _ _ _ M Hit)Ready(proj1(proj1 Hst))Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia)Clear _ _);try now rewrite G.
- rewrite(f_equal(@memory _ _)E:memory h=memory s);exact(cellP_data s h ev rec addr _(f_equal(@Yx _)E)Live).
- exact(packet_word_frame s h bs tx log msg fence first addr E Mode).
Qed.
Theorem Yj1U input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->
YG ev ->w2n rec+104<=w2n ev ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
nested_frames root stack((ev,rec)::tail) ->Yab s ev ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->YeG s t bs tx msg fence first ->
xinv ev rec tail l t /\YdV s t ev rec /\
(forall p,YdW s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move.
refine(Yj1T input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l
D Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move _).
intros p r I b len Dseg addr Cell.
destruct C as(owns & Rt & All).
destruct(All p r I b len Dseg)as(O & Floor).
refine(transient_packet_observe input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first addr
D Site Fetch Run(proj1 X)Fr Gap R Before After J Cap _).
exists owns,b,len;exact(conj Rt(conj O(conj(or_introl Floor)Cell))).
Qed.
End QayV.

Module QbPK.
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

Import QLW Qart QbJW QT Qel Qgw Qfq QeJ QaK QbQ QaV QhE Qp1 QQ QbZ QbS QqM QJ Qac QW4 Qaa QN QEZ Qk5 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem Ygy2 {F} main(start a u:state 64 F)lower root stack ev rec tail l op bs tx msg fence first hp:
List.In op Yz4 ->reached main start Yz a ->
eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Yo a hp ->w2n hp<=scratchStart ->
(forall h y r,reached main start(Yh(Ytm op))h ->
reached Yz a(Yh(Ytm op))h ->
Yl h=Yl a ->evaluate(Yh(Ytm op),h)=(r,y) ->
Yaf r ->lower<=clock y ->
(rj_inv h ev rec tail l bs tx msg fence first y /\Yab y ev) /\
forall p,YdW a ev p ->scratchStart<=w2n p ->Yls ev rec p ->Yen ev rec p ->YKO ev p ->
w2n rec<=w2n p ->cellP a ev rec p(memory a p) ->cellP y ev rec p(memory a p)) ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
xinv ev rec tail l u /\YdV a u ev rec /\
(forall p,YdW a ev p ->scratchStart<=w2n p ->memory u p=memory a p).
Proof.
intros Byte Site Fetch M Nest X Hp Hi Body Run Low.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Ycz a ev rec(proj1 X))as Floor.
assert(Post:forall h y r,reached Yz a(Yh(Ytm op))h ->
Yl h=Yl a ->evaluate(Yh(Ytm op),h)=(r,y) ->Yaf r ->
(rj_inv h ev rec tail l bs tx msg fence first y /\Yab y ev) /\
forall p,YdW a ev p ->scratchStart<=w2n p ->Yls ev rec p ->Yen ev rec p ->YKO ev p ->
w2n rec<=w2n p ->cellP a ev rec p(memory a p) ->cellP y ev rec p(memory a p)).
{ intros h y r Path Eq Eval Good.
exact(Body h y r(Yn _ _ _ _ _ _ Site Path)Path Eq Eval Good
(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Path Run Eval))). }
destruct(Yc9F Yz a a u root stack ev rec tail l op bs tx msg fence first
Byte(reached_root _ _)Fetch M Nest
(fun h y r Path Eq Eval Good=>proj1(Post h y r Path Eq Eval Good))Run)as((Xu & _ & Obs) & _).
split;[exact Xu|split;[exact Obs|]].
intros p Own High.
destruct(YDs a root stack ev rec tail l hp Nest X Hp Hi p Own High)as(C & H & U & L & Cell).
exact(YTS Yz a a u ev rec op p Byte(reached_root _ _)Fetch M Fr Gap Floor H
(fun h y r Path Eq Eval Good=>proj2(Post h y r Path Eq Eval Good)p Own High C H U L Cell)Run).
Qed.
End QbPK.

Module QbT7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import QjY Qa1V QaVi Qgw Qfq QVG QeJ Qan QaK QbQ Qaj QhE Q2D QMB QbAh QdN QQ Qa6 QbS Qbp Qgf QqM Qab Qai QJ Qac Qag QbPK QeX QN QEZ QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.

Theorem Yc0L input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n bs ->Yah bs tx ->
nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
Yab s ev ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->lower<=clock t ->
xinv ev rec tail l t /\YdV s t ev rec /\
(forall p,YdW s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Kind At U V Floor Order N X0 R0 Ix L Buf Fetch Call Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1 X0)as St.
pose proof(Ycz s ev rec St)as Lo.
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & _).
assert(Byte:List.In op Yz4)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(Ygy2 _ start s t lower root stack ev rec tail l op bs tx msg fence first hp
Byte At Fetch Ms N X0 Hp Lim _ Call Time).
intros h y r Visit Site Eq Run Good Ty.
destruct(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_ & (X & R & _) & LF & Ih).
assert(Bh:Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
split.
- split.
+ destruct Kind as[->|[->| ->]].
* exact(YcIe input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
* exact(YcPX input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
* exact(YcPY input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Order Visit Bh Floor U V Run Good Ty).
+ assert(BufH:Yab h ev)by(change(Yab(Yl h)ev);rewrite Eq;exact Buf).
assert(Light:Yna h ev rec bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj(conj Fr Gap)(conj(conj(conj(proj1 X)(fun _ _=>eq_refl))BufH)(conj LF Ih))).
destruct Kind as[->|[->| ->]].
* exact(proj2(proj1(YceH input ctxt s0 k _ YCA h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked)Visit Light U V Run Good Ty))).
* exact(proj2(proj1(YceH input ctxt s0 k _ QjY.hash_tail h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked)Visit Light U V Run Good Ty))).
* destruct size_checks as(Ct & Cc & Ka & Kc).
exact(proj2(proj1(Yesc input ctxt s0 k _ YBq size_tail h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b D
op_extcodesize_shape Ct Cc Ka Kc Order Visit Light Floor U V Run Good Ty))).
- intros addr _ _ Cls Hand Unt Rx Live.
pose proof(cellP_data s h ev rec addr(memory s addr)(f_equal(@Yx _)Eq)Live)as Ch.
destruct Kind as[->|[->| ->]].
+ destruct YxT as(Cc & Ka & Kc).
exact(YaWV false input ctxt s0 k _ YjM YCA h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_balance_shape(proj1 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit Bh Floor U V Run Good Ty Cls Unt Rx Lo Ch).
+ destruct YxT as(Cc & Ka & Kc).
exact(YaWV false input ctxt s0 k _ YjM QjY.hash_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodehash_shape(proj2 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit Bh Floor U V Run Good Ty Cls Unt Rx Lo Ch).
+ destruct(proj2 size_checks)as(Cc & Ka & Kc).
exact(YaWV true input ctxt s0 k _ YBq size_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodesize_shape(proj1 size_checks)Cc Ka Kc(fun _=>Order)Visit Bh Floor U V Run Good Ty Cls Unt Rx Lo Ch).
Qed.
End QbT7.

Module Qc65.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QjY Qa1V Q0R QDj Q7K Qbnr Qom QoH QeL QY QT Qon Qbex QZ QbQ QaV QhE Qbr Qp1 QQ QbS Qer Qab Qao QJ Qbv Qag QN QkW Qet Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Section Window.
Context {F:Type}(h:state 64 F)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs tx msg fence first addr:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Hypothesis Clear:Yel ev rec addr.
Definition copy_end_inv(x:state 64 F):=
rj_inv h ev rec tail l bs tx msg fence first x /\Yab x ev /\cellP x ev rec addr(memory h addr).

Lemma buffer_end(x z:state 64 F)args p ls rt r:
panSem.code x=Yi ->copy_end_inv x ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->copy_end_inv z.
Proof.
intros Cy(J & Buf & Cell)Span En Body Flow.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(YjP _(Yju 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(Yafh x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Buf as(fp & Fp & Base & Len & Cap).
destruct(YeK x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1(proj1(proj1 J)))as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(Yak8 x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(Yio x z ev _ _ Buf).
+ now rewrite G.
+ intros i I;unfold Yj;apply High;unfold Ymm in I.
pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(YMg x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Cell(proj1(proj1 Jz))High).
Qed.

Lemma copy_end(x z:state 64 F)r:
mapped x ->copy_end_inv x ->
(forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->
Yab u ev ->copy_span u ev args) ->
evaluate(YzS,x)=(r,z) ->Yaf r ->copy_end_inv z.
Proof.
intros M B Span Run Good.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_end_inv).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I & Fp & K);exact(conj(YSt h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(Yej s t ev E Fp)(cellP_data s t ev rec addr _ E K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yd9 Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcC copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
exact(buffer_end u y args p ls rt o(proj1(path_mapped _ _ _ _ M At))
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
pose proof(YtX copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(Ykt _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o & E & ->)|(y & E & S & R)].
- exact(Guard _ _(reached_root _ _)B E Lf).
- destruct(Guard _ _(reached_root _ _)B E Logic.I)as(I & Buf & K).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yd9(effect_function YcE 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(YsC y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Yr8 copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(YZZ copy_pc y z ev rec 3 r addr _ CheckPC My Fr Gap(proj1 Clear)K R Lf).
Qed.
End Window.
End Qc65.

Module Qb4R.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QjY Qa1V Q0R QctH QaVf QaTN Qa4j Qa5u QDj Q7K QbGG Qas QY QT QU Qke Qm7 QhS QVG Qan QZ QbQ Qaj QaV QhE Qp1 Qj9 Qadp QQ QbZ Qa6 QbS Qab Qai Qao QJ Qag Qc65 Qbs Qaa QN QG Qet Qam Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem YeXw input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let fb:=Yh guestFn_op_extcodecopy in
reached QG.entry_call start fb h ->YdU h ->Yah bs tx ->Yab h ev ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yel ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t /\cellP t ev rec addr(memory h addr).
Proof.
intros D start fb Root Ready Order Buf Bh Sponge U P Clear Lo Cell Run Good Low.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct(YfG3 input ctxt s0 k YyH h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Root Buf Bh U P Clear Lo Cell Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & WatchX & Addr & Rx & F)].
{ exact(conj(proj1(proj2(proj1 Done)))(proj2(proj2 Done))). }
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
pose proof(YfHb start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv addr
C Hit M Bx Bf Ba Ent Eval Clear WatchX)as WatchY.
destruct(Y7u start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By & Bfy & Bay).
pose proof(YfT h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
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
pose proof(YfT h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & _ & _ & (RM & CodeCache & Idx) & _).
pose proof(Yn _ _ _ _ _ _ Root In)as CodeSite.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(Yak7 input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(YaVi input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(Yago input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
CodeSite U P ltac:(lia)Sponge Fr Gap Q RM Idx Order Kaddr(or_introl(conj Hi Fit))Body)as((_ & Bz) & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(Code:Yy2 fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;apply HighZ.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
pose proof(watch_frame h y en _ _ _ _ _ _ _ _ Frame WatchY)as WatchEn.
pose proof(YMg en z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear))) (proj2 WatchEn)
(proj1(proj1 Jz))HighZ)as Cz.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YJ site(strlit "buffer_read")args ->
Yab w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y49 h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Ready h eq_refl
(Y6A h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }
destruct(copy_end h root stack ev rec tail l bs tx msg fence first addr N Clear u fin r
(path_mapped _ _ _ _ Mh Next)
(conj(Yi0 z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz Cz))
Span Tail Good)as(Last & _ & Field).
exact(conj(Yi0 fin t h root stack ev rec tail l bs tx msg fence first N(eq_trans F Ft)Last)
(cellP_data fin t ev rec addr _(f_equal(@Yx _) (eq_trans F Ft))Field)).
Qed.
End Qb4R.

Module QclQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import BBCopy QjY Qa4j Qa5u Qart QL4 Qgw Qfq QeJ Qan QaK QZ Qf7 QaE QbQ Qaj QhE Qp1 QMB QbHp QbHq QdN QQ Qa6 QbS Qbp Qgf QqM Qab Qai QJ Qac Qag Qb4R Qbr6 QbPK QeX QN QEZ QG Qet.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.

Theorem Yc0O input ctxt s0 k s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YdU s ->
reached QG.entry_call start Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n bs ->Yah bs tx ->
nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
Yab s ev ->eval s Yan=Some(ValWord(n2w 60)) ->
evaluate(Yz,s)=(None,t) ->lower<=clock t ->
xinv ev rec tail l t /\YdV s t ev rec /\
(forall p,YdW s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Ready At U V Floor Order N X0 R0 Ix L Buf Fetch Call Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1 X0)as St.
pose proof(Ycz s ev rec St)as Lo.
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & _).
assert(Byte:List.In 60 Yz4)by(cbn;auto 8).
refine(Ygy2 _ start s t lower root stack ev rec tail l 60 bs tx msg fence first hp
Byte At Fetch Ms N X0 Hp Lim _ Call Time).
intros h y r Visit Site Eq Run Good Ty.
destruct(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_ & (X & R & _) & LF & Ih).
assert(Bh:Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
assert(BufH:Yab h ev)by(change(Yab(Yl h)ev);rewrite Eq;exact Buf).
assert(Rh:YdU h).
{ intros child A;change(YxD(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YD(Yl s)child);rewrite <-Eq;exact A. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i K;apply Yq;pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
change(dimword 64)with 18446744073709551616;lia. }
pose proof(proj1(proj1(proj2 X0)))as Full.
assert(Keep:forall p,YdW s ev p ->scratchStart<=w2n p ->
rj_inv h ev rec tail l bs tx msg fence first y /\cellP y ev rec p(memory s p)).
{ intros p Own High.
destruct(YDs s root stack ev rec tail l hp N X0 Hp Lim p Own High)as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:p<>(ev+n2w 32)%w /\p<>(ev+n2w 40)%w).
{ destruct(YxU s ev rec hp p(Yev s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Lim;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
rewrite <-(f_equal(@memory _ _)Eq:memory h=memory s).
refine(YeXw input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p
D Visit Rh Order BufH Bh Floor U V(conj Cls(conj Unt(conj Rx Skip)))Lo _ Run Good Ty).
rewrite(f_equal(@memory _ _)Eq:memory h=memory s);exact(cellP_data s h ev rec p _(f_equal(@Yx _)Eq)Cell). }
split;[split|intros p Own High _ _ _ _ _;exact(proj2(Keep p Own High))].
- refine(proj1(Keep(ev+n2w 88)%w _ _)).
+ destruct Full as(tab & keys & nodes & ord & max & size & stride & Name & _).
left;exists tab;split;[exact Name|now left].
+ rewrite Off by lia;lia.
- assert(Light:Yna h ev rec bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj(conj Fr Gap)(conj(conj(conj(proj1 X)(fun _ _=>eq_refl))BufH)(conj LF Ih))).
assert(Watch:YaUa ev msg ev 112)by(left;auto).
destruct(YfHg input ctxt s0 k h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b ev 112 Watch
D Visit Order Light Floor U V Run Good Ty)as[Done|(Warm & Code & x & last & Path & Mx & Jx & Ptr & Tail & Frame)].
+ exact(proj2(proj1 Done)).
+ pose proof(path_mapped _ _ _ _ M Visit)as Mh.
destruct(YfHr x last h ev rec r msg ev 112 Watch Mx Fr Gap Jx Ptr
(Y49 s ev rec Ms Fr Gap St Buf Ready h Eq(Y6A h ev(proj1 Mh)Warm Code)x Path)
Tail Good)as(Q & Slot).
exact(Yej last y ev(f_equal(@Yx _)Frame)(proj2 Q)).
Qed.
End QclQ.

Module QaFp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb9 QdI Qbj QbQ Qc6 QaQ QbS QJ QfY Qac Qs3 QayV QjA QN.
Import QbT7 Qai QlB QiD QuH QbE Qcy Qa5 Qeg QdN Qan QaG QaK QaE Qb8 QQ.
Import QclQ BBCopy QeX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition YalU(v:N):=(v=49 \/v=63 \/v=59) \/v=60.

Lemma Ygyw input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<=clock x ->Live x ->
forall a,Yl a=Yl x ->
w2n YF<=w2n bs /\YlD bs pl rows n bo arr tx log builder msg fence first a /\Yqc a) ->
YaI3 start head lower bs tx msg fence first Live YalU.
Proof.
intros D start U P Tables x Prefix On TimeX LiveX a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x Prefix On TimeX LiveX a Eq)as(Floor & (e & r & aa & ak & _ & _ & _ & L) & Core).
pose proof L as((E & _) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YD in E,A;rewrite A in E;injection E as <-.
pose proof T as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycn a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns & R & All).
exists owns;split;[exact(Ya1 x a bs tx msg fence first Eq owns R)|].
intros p rr I b len Item;apply(All p rr I b len).
change(Yef(Yl x)p b len);rewrite <-Eq;exact Item. }
assert(Ba:Yab a ev)by(change(Yab(Yl a)ev);rewrite Eq;exact Buf).
pose proof(Yiw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
destruct Byte as[Acc|Code].
- exact(Yc0L input ctxt s0 k a u(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Acc Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Run Time).
- rewrite Code in Fetch.
exact(Yc0O input ctxt s0 k a u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D(Copy(or_introl Code))Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Run Time).
Qed.
End QaFp.

Module Qu5.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QajF QaA Qcp QgF QbR Qas QT Qdd QU Qbj0 Q8O QafO Qbr0 Qax QbC Qan Qap QbYX QaU QaE Qaj Qbk QQ Qcs QlO Qbt QQA QsQ Qab Qai Qdp QMG Qcf Qaf QJ QV8 QY4 QcU QhK Qaa QN QG QabN QdZ Qae.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Parameters.
 
Definition Ygo {F}(start:state 64 F)root en:=
exists out,reached QG.entry_call start Yaq out /\reached Yaq out root en.

Lemma YYS input ctxt s0 k root after p en pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start root after ->reached root after p en ->Ya9 start pl ->
exists nib,FLOOKUP(globals en)YaD=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start(out & R & Sub)To Bound.
pose proof(Yn _ _ _ _ _ _ Sub To)as Later.
destruct(YDr input ctxt s0 k out p en D R Later)as(bs & nib & B & N & Fit).
exists nib;split;[exact N|apply(Bound nib);rewrite(YkW input ctxt s0 k out en p D R Later)in N;exact N].
Qed.

Theorem YgwU input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
Ygo start getter en ->reached QG.entry_call start getter en ->
(forall x,reached getter en after_block_read x ->YdS(w2n a)(globals x)) ->scratchStart<=w2n a ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Order High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
assert(Updates:Yahe en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch getter).
{ split.
- exact(Y5g getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
watch(or_intror(or_introl eq_refl))Me Sub(fun _ E=>False_rect _ E) (ex_intro _ key(conj Addr Operand))).
- intros child x z v Kind At Ev Cut Reg.
destruct(YYS input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D(Yn _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut). }
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(Yc3Y en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun x(bad:watch x)=>False_rect _ bad)
getter nonce_getter_checked Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap[Mem|(Site & v & Empty)]Prior;unfold Q in *;[now rewrite Mem|].
rewrite(Ycpw input ctxt s0 k x z v a D(Yn _ _ _ _ _ _ Root Site)High Empty);exact Prior.
- intros site f args x body ls rt r z -> Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in *.
rewrite(Ydgk en x z getter site args body ls rt r bs tx msg fence first owns a(or_intror(or_introl eq_refl))Me Visit Here Enter(proj1 Reg)High Ev Flow);exact Prior.
- intros body x z v[->| ->]Site Ev Cut Reg Prior;unfold Q in *.
+ destruct(Order x Site)as(fp & sp & Fp & Sp & Range).
destruct(proj1 Reg)as(h & os & fs & warm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
destruct(YYS input ctxt s0 k getter en after_block_read x pl D Origin Site Nib)as(nib & Bound & Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(YadZ input ctxt s0 k x z v nib a h sp lower D(Yn _ _ _ _ _ _ Root Site)
High Ptr Max Sp(proj2 Range)U P Cut Bound Above Ev);exact Prior).
change(w2n Yy<=w2n a)in High;lia.
+ destruct ProofBatch0118.Qbr0.pre_read_excludes_storage as(Closed & Base & Mark);pose proof(YaT _ _ Closed _ _ _ _(proj1 Me)Base Site)as Off;congruence.
Qed.

Theorem YjXN input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
Ygo start getter en ->reached QG.entry_call start getter en ->
YG ev ->w2n rec+104<=w2n ev ->Ya0 en ev rec ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Ya0 mid ev rec.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Fr Gap St Run Time Room Sub Addr Operand Init.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Root)as Ce.
pose proof St as(Ev & Cur & Empty & Stack).
pose proof Stack as(b & h & c & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & Fp & Lo & Ord & Hi).
assert(Ord0:YdS(w2n ev)(globals en))by(exists fp,top;auto).
assert(Keys:=fun key I=>Yf3u en mid _ key Ce I Run).
split;[unfold YD in *;rewrite Keys by(now left);exact Ev|split;[rewrite Keys by(right;now left);exact Cur|split]].
- destruct Empty as(w & E);exists w;rewrite Keys by(right;right;now left);exact E.
- apply(YaC0 en mid ev Stack).
+ intros a Field;pose proof(proj2(Yaoa ev rec a Fr Gap Field))as Above.
assert(Order:YdS(w2n a)(globals en))by(exists fp,top;split;[exact Fp|split;[exact Top|lia]]).
refine(YgwU input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin Root(fun x At=>Yewo en x _ Ce Order At)_ Run Time Room Sub Addr Operand Init).
exact(N.le_trans _ _ _(proj1 Fr)Above).
+ destruct(Yf3z en mid _ val Ce Ord0 Run)as(fp1 & sp1 & Fp1 & Sp1 & Range).
rewrite Keys in Fp1 by(right;right;right;now left);rewrite Fp in Fp1;injection Fp1 as <-.
exists fp,sp1;split;[rewrite Keys by(right;right;right;now left);exact Fp|auto].
Qed.

Lemma wrapper_under_output input ctxt s0 k lower root after msg packet:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->Ygo start root after.
Proof.
intros D start(site & ls & ret & At & Enter & Run & Time & Named & Heap & Path).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
assert(Wrapper:reached QG.entry_call start Ybe(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed & Base & Bad & Only & _).
destruct(Yft _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q & out & Mark & R & Sub).
pose proof(Yc9 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R(Yn _ _ _ _ _ _ Sub Path)).
Qed.
End Qu5.

Module QbnZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QajF Qcp QbM QT Qah Qau Qan Qaj QQ Qcs Qai Qaf QJ Qub Qcm QaR QN QG QakR QcC QfN QfW.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem Yc1C body input ctxt s0 k en last lower bs tx msg fence first nib rv(owns:word 64->N->Prop):
(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->
owns(n2w 88)(w2n bs+80-88) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YZ en bs tx msg fence first owns ->
evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Yau en ->Yau last.
Proof.
intros Kind Prefix D start At Nib lo L U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Inv as(hp & os & fs & ws & Hp & Al & Hi & BsFit & TxFit & MF & Fst & Top & _).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(YjH en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia.
- apply(YC4 en last x rv C);[|exact Run].
apply(YDn input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia. }
destruct(Yhk body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)
ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall g,List.In g[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals last)g=FLOOKUP(globals en)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A & S);apply andb_true_iff in A as(G & W).
assert(K:keeps_key g Yq1 body=true)by(destruct Kind as[->| ->];assumption).
exact(Yao _ _ G(body,en)C K _ _ Run).
}
refine(YMx en last bs tx msg fence first hp next owns hp 0 lo Inv Hp H
(proj1 Span)ltac:(left;lia) (or_intror eq_refl)_ _ Dom Byte L(or_intror Prefix) (fun a X Y _=>Old a X Y)).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
Qed.
End QbnZ.

Module QUl.
Import Qu5.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QajF QaA Qas QT QU QafO QbC Qan Qaj QaV QQ Q9P Qab Qai Qdp Qao QJ Qub QbnZ QY4 QcU QhK Qaa QaR QN QG Qbo QdZ QcC.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.
Import Q8O QavA.
Section ReadLinks.
Variable deploy:prog 64.

Definition YeQT {F}(en:state 64 F)lower bs tx msg fence first owns :=
forall site args x body ls rt r z,
reached deploy en site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
lower<=clock z ->YZ call bs tx msg fence first owns ->
Yau call ->Yau z.

Theorem Ya7g(Choice:YTd deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val(watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygo start deploy en ->reached QG.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
Yahe en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch deploy ->
YeQT en lower bs tx msg fence first owns ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Yau en ->Yau mid /\Ybr mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Before Updates Sets Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine(Yabl en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns watch Room(Included _ _(or_intror(conj eq_refl eq_refl)))Before
deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QavA.pre_getter_checked])Yau mid val _ _ _ Me Run Time Updates Init Links).
- intros s t h top Reg Frame Q.
pose proof(proj1 Reg)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(YaJh s t bs tx msg fence first h top owns h 0(proj1 Reg)H T
(proj1 S)ltac:(lia) (or_intror eq_refl)B G Dom Byte(fun a Bound _=>Keep a Bound)Q).
- intros site f args x body ls rt r z -> Site Args Enter call Body Flow Cut Reg Q.
exact(Sets site args x body ls rt r z Site Args Enter Body Flow Cut(proj1 Reg)Q).
- intros child x z v Kind At Ev Cut Reg Q.
destruct(YYS input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
exact(Yc1C child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D
(Yn _ _ _ _ _ _ Root At)Bound ltac:(lia)U P(proj1 Reg)Ev Cut Q).
Qed.

Theorem YaP8(Choice:YTd deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygo start deploy en ->reached QG.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key /\Yb5 20 owns key) ->
YeQT en lower bs tx msg fence first owns ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Yau en ->Ybr mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Sets Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(proj1 result))(Ya7g Choice input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val(fun _=>False)D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included(fun _ E=>False_rect _ E)_ Sets Init Links)).
- split.
+ exact(Y5g deploy en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
(fun _=>False)Choice Me Included(fun _ E=>False_rect _ E)Key).
+ intros child x z v Kind At Ev Cut Reg.
destruct(YYS input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D(Yn _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
Qed.
End ReadLinks.
End QUl.

Module QVf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QfT QcT Qbb QT QU QafO Qc5 QQ Qab Qdp Qd7 QUl QaNm QN QaO Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation setter:=(Yh guestFn_htab_set).

Theorem Y8t {F} deploy(Source:YTd deploy)(en:state 64 F)lower bs tx msg fence first(owns:word 64->N->Prop)arg:
mapped en ->owns bs 80 ->owns tx 72 ->
Ya en(strlit "addr")arg ->Yb5 20 owns arg ->
YeQT deploy en lower bs tx msg fence first owns.
Proof.
intros M B T0 Addr Operand site args x body ls rt r z At Here Enter call Ev Flow Cut Reg Links.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbQ deploy en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(YaJJ deploy en call Source(proj1 M)Inside)as(field & holder & dst & key & Kind & Fields).
pose proof Reg as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct Kind as[->| ->];cbn[YDl YT0]in Fields;destruct Fields as(G & _ & Slot & Dst & Key & Val).
- rewrite Ts in G;injection G as <-;pose proof(Y5f deploy en call arg key Source(proj1 M)Addr Inside Key)as ->.
exact(YbLY call z bs tx msg fence first owns false(Build_record_table 8 20 24 32)
dst arg(n2w 1)v Reg B T0 Links ltac:(intro E;discriminate E)ltac:(left;reflexivity)
Slot Mx Dst Key Val(proj1 Operand) (proj2 Operand)Ev).
- rewrite Bs in G;injection G as <-;pose proof(Y5f deploy en call arg key Source(proj1 M)Addr Inside Key)as ->.
exact(YbLY call z bs tx msg fence first owns true YaC
dst arg(n2w 1)v Reg B T0 Links(fun _=>eq_refl)ltac:(apply in_or_app;right;left;reflexivity)
Slot Mx Dst Key Val(proj1 Operand) (proj2 Operand)Ev).
Qed.
End QVf.

Module Q2b.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qas QY QT QU QSw QdI QMJ Qa9T Q8O Qbbb Qau QbC Qan QZ Qaj QaD QQ Qa0i QCM Qab Qai QajW QbeV Qdp QJ QaW Qac Qag QW1 QaKj QCk QbdD QcU QIr QaH5 QhK Qh5 QamX QavA Qaa QaR Qaq Qih QG Qaz QdZ.
Import QaM Qdy QcQ.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Definition YeQS {F}(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(seen:word 64->Prop):=
let reg:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in
(forall a,seen a ->w2n a+8<=w2n packet) /\
(forall(s t:state 64 F),mapped s ->Yx s=Yx en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,Yj en msg 32=Word key ->Ya s(strlit "target")key) ->
evaluate(YsS(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->
Yar2 t bs tx msg fence first owns /\reg t /\forall a,seen a ->memory t a=memory s a) /\
YcM4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns seen /\ YcjU en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns seen.
Section Creation.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition Yc1B msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop):=forall en mid val packet stop,
let child:=Yh guestFn_process_create_message in
let owns:=Yag base packet stop in
let registered:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
Ya en(strlit "msg")msg ->YCG en bs tx log msg fence first owns ->
wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered en ->
forall target sender(YJh:word 64->N->Prop),let protected:=fun b len=>owns b len \/YJh b len in
Yj en msg 32=Word target ->Yj en msg 16=Word sender ->
YZ en bs tx msg fence first protected ->
Yb5 20 protected target ->Yb5 20 protected sender ->
let seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YO6 msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w in
YeQS en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen /\
(forall st,caller_path(Yoz(strlit "process_message"))YeY st creation_body en ->
lower<=clock st ->commit_rows st tx fence).
End Creation.
Theorem Yj8K input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yho start pl ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
(forall a,watch a ->exists b len,base b len /\YA b len a) ->
YbH bs tx log bo arr floor ->(forall a,watch a ->~(w2n log<=w2n a<w2n log+YH)) ->
w2n(YE bs)+52<=w2n arr+128 ->
(forall a,watch a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
YbXb start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->
Yc1B start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P Digit Nib Sponge Bl Arr Floor Low Included Covered Bounds Away KeyEnd Scratch Sources en mid val packet stop child owns registered Named(Seed & Names & Env & Zero & Loc & SenderSeed)Origin Root Run Time Room Fit Before Init target sender YJh protected TargetCell SenderCell TargetTables TargetQuery SenderQuery seen. unfold child in Root,Origin,Run.
pose proof(Sources en mid val packet stop Origin Root Run Time Room Fit Before Named Zero Env Seed Init
target YJh TargetCell TargetTables TargetQuery)as Published.
assert(Protect:forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len).
{ intros b len[B|I];left;[left;now apply Included|now right]. }
pose proof TargetTables as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YO6 msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->
w2n fence<=w2n a /\w2n a+8<=w2n msg+176).
{ intros a[->|[->|[Field|[->| ->]]]];[lia|lia|exact(YaNL en msg fence a(proj1 Env)Field)|rewrite Yq by(pose proof(w2n_lt packet);lia);lia|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+YH)).
{ intros a[W|Fields];[exact(Away a W)|pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_ & H & BoArr & ArrTx & _);lia]. }
assert(Saved:forall a,seen a ->exists b len,protected b len /\YA b len a).
{ intros a[A|Fields].
- destruct(Covered a A)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R))C).
- exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold YA;lia]. }
assert(BroadKey:YafA en bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(Yd4 en bs tx msg fence first protected _);[intros b len[O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK & Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b & len & O & C);exists b,len;exact(conj(or_introl O)C). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Nonce:YaNg en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(Yn _ _ _ _ _ _ NAt Visit)as Path.
destruct(YlK(Yh guestFn_process_create_message)en _ u log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Path Names)as(J & Cap).
destruct Bounds as(Lo & End & Hi & Tx & Lim).
pose proof(proj1 R)as(h & os & fs & warmRows & Ptr & _).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(YNH u bs tx msg fence first wide fence h(proj1 R)Ptr(proj2 C)))]. }
refine(Ybxo u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Path))(Arg key Key)Query _ Room _ AwaySeen
Lo ltac:(lia)ltac:(lia)ltac:(lia)J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b & len & Rb & FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(Yn _ _ _ _ _ _ NAt GAt)as Path.
pose proof(YaN _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key
D U P Nib Sponge Bl Arr Floor _(Yn _ _ _ _ _ _ Root Path)Ev ltac:(lia)Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _(Arg key Key)Query R ColdG).
- destruct Origin as(site & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Path))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b & len & Rb & C);exists b,len;exact(conj(or_introl Rb)C). }
set(reg:=fun st:state 64 HostMemory.HostMemory=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
assert(Mark:forall s t,mapped s ->Yx s=Yx en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,Yj en msg 32=Word key ->Ya s(strlit "target")key) ->
evaluate(YsS(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
reg s ->Yar2 t bs tx msg fence first protected /\reg t /\forall a,seen a ->memory t a=memory s a).
{ intros s t Ms Data Dom Byte Target Eval R.
destruct(YaIq en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
Protect Ms R BroadKey Data Dom Byte Target Eval)as(Cold & NamedKey & KeptKey & Rt & Keep).
split;[exact(conj NamedKey(conj KeptKey(Cold(proj1 Seed))))|].
split;[exact Rt|intros a W;destruct(Saved a W)as(b & len & O & C);exact(Keep b len a O C)]. }
assert(RouteRows:forall st,caller_path(Yoz(strlit "process_message"))YeY st creation_body en ->
lower<=clock st ->commit_rows st tx fence).
{ exact((fun s Path Cut=>YfKY en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)protected seen s(fun st=>commit_rows st tx fence)
(path_mapped _ _ _ _ M Root)Named(proj1(proj1 Seed))Path Cut(Protect _ _(or_intror(conj eq_refl eq_refl)))Room BeforeSeen
ltac:(intros x y E Q;change(commit_rows(Yl y)tx fence);now rewrite E)
ltac:(intros x y Ms Data Dom Byte Bound Eval Rx;destruct(Mark x y Ms Data Dom Byte Bound Eval Rx)as(K & Ry & _);exact(conj K Ry))
Nonce(conj TargetTables(proj2 Init)))). }
assert(Hashed:Ydpz en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(YgQL en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
(path_mapped _ _ _ _ M Root)_ Names Bounds Room BeforeSeen _ AwaySeen _(fun u V=>wrapper_path_key input ctxt s0 k lower _ en msg packet _ u D Origin V)KeyEnd _(or_intror(or_introl eq_refl)) (ex_intro _ target(conj TargetCell TargetQuery))_).
- exact Protect.
- exact Saved.
- intros extra x out key v Cover Visit Arg Query R Ev Cut.
refine(Ye1M input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop extra seen x out v key
D U P Nib Sponge Bl Arr Floor _(Yn _ _ _ _ _ _ Root Visit)Ev Cut Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _ Arg Query R).
+ destruct Origin as(site & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Visit))))))).
+ intros b len B;apply Cover,Protect;exact B.
+ intros a W;destruct(Saved a W)as(b & len & Rb & C);exists b,len;exact(conj(Cover _ _ Rb)C).
- intros a[W|Fields];[exact(Scratch a W)|right;pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_ & _ & _ & TxEnd & _);lia].
- destruct Published as((Opened & Replay) & Deposit);split;[split;[|exact Replay]|exact Deposit].
exact(YgDl input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
D U P Origin Root(Protect _ _(or_intror(conj eq_refl eq_refl)))Room Fit BeforeSeen Saved Digit Nib Sponge Bl Arr Floor LowSeen Protect(or_intror(or_intror(or_introl eq_refl))) (or_intror(or_introl eq_refl))Zero(ex_intro _ target(conj TargetCell TargetQuery)) (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))) (ex_intro _ sender(conj SenderCell SenderQuery)) (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))Env(fun a W=>or_intror(or_intror(or_intror(or_introl W))))AwaySeen Bounds Names RouteRows Replay Opened). }
assert(Calls:YcjU en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(YgQU en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen start
M(Yad _ _ _ D)Root _(Protect _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)_ Hashed).
- left;left;apply Included;left;left;right;right;right;right;right;auto.
- intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);lia. }
split;[|exact RouteRows].
exact(conj BeforeSeen(conj Mark(conj(YfZN en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)Nonce)Calls))). Qed.
End Q2b.

Module Qbxw.
Import QOH.
Import Base Classical.
Import words.
Import panSem.
Import Qbo QmN QY QZ.
Import alignment.
Open Scope N_scope.

Import QSw Qdp.
Definition YdpI(msg te a:word 64):=
YO6 msg te a \/a=(msg+n2w 24)%w \/a=(msg+n2w 32)%w \/a=(msg+n2w 16)%w.
Definition YaqH {F}(s:state 64 F)msg te owns:=
Yavn s msg te /\Yj s msg 24=Word(n2w 0) /\
(exists key,Yj s msg 32=Word key /\Yb5 20 owns key) /\
Yyg s msg /\(exists sender,Yj s msg 16=Word sender /\Yb5 20 owns sender /\aligned 3 sender /\owns sender 24).
Lemma Yelx {F}(s t:state 64 F)msg te owns:
YaqH s msg te owns ->
(forall a,YdpI msg te a ->memory t a=memory s a) ->
YaqH t msg te owns.
Proof.
intros(E & Zero & (k & Addr & Q) & Loc & src & FromCell & Src)Keep.
split;[apply(YbF4 s t msg te E);intros a W;apply Keep;now left|].
split;[unfold Yj;rewrite(Keep _(or_intror(or_introl eq_refl)));exact Zero|].
split.
- exists k;split;[unfold Yj;rewrite(Keep _(or_intror(or_intror(or_introl eq_refl))));exact Addr|exact Q].
- split;[exact(YKz s t msg(Keep _(or_intror(or_intror(or_introl eq_refl))))Loc)|].
exists src;split;[unfold Yj;rewrite(Keep _(or_intror(or_intror(or_intror eq_refl))));exact FromCell|exact Src].
Qed.

Lemma YfKt {F}(s:state 64 F)msg te owns a:
YaqH s msg te owns ->YdpI msg te a ->
w2n te<=w2n a /\w2n a+8<=w2n msg+176.
Proof.
intros Seed[Env|Rest];[exact(YaNL s msg te a(proj1(proj1 Seed))Env)|].
destruct(proj1(proj1 Seed))as(Cap & Gap & _).
change(w2n msg+176<=2952790016)in Cap.
destruct Rest as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YihJ {F}(s t:state 64 F)msg te owns h:
YaqH s msg te owns ->w2n msg+176<=w2n h ->
table_heap_frame s t h h ->YaqH t msg te owns.
Proof.
intros Seed Room Frame;apply(Yelx s t msg te owns Seed).
intros a W;apply(table_older_words _ _ _ _ Frame).
pose proof(YfKt s msg te owns a Seed W);lia.
Qed.
End Qbxw.

Module Qcwz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD Qan3 QY QT QU Qc5 Qap QbK QaV QaM QQ Qa0i QcQ QaQ Qdy Qab QajW Qa9S Qao QJ QaW Qac Qag QAv QcU Qic QbXR Qaa Qad Qbo QcC QrE Qae.
Import QaH5 Q2b.
Import Qbxw.
Import Qpa.
Open Scope N_scope.

Local Example finish_body:Ym9(strlit "create_finish")=Yh guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation linked s:=(reg s /\Yau s).
Definition YgCn :=
(forall(s t:state 64 F),mapped s ->Yx s=Yx entry ->memaddrs s=memaddrs entry ->be s=be entry ->
(forall key,Yj entry msg 32=Word key ->Ya s(strlit "target")key) ->
evaluate(YsS(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->linked s ->
Yar2 t bs tx msg fence first owns /\linked t).
Definition YgCo :=
(forall s t,reached creation_body entry(YsS(strlit "increment_nonce")[Var Local(strlit "target")])s ->
Yar2 s bs tx msg fence first owns ->linked s ->
evaluate(YsS(strlit "increment_nonce")[Var Local(strlit "target")],s)=(None,t) ->lower<=clock t ->linked t).
Definition YdLE :=
(forall q args s child ls rt r z,
reached creation_body entry q s ->YJ q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args child ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(child,call)=(r,z) ->Yaf r ->lower<=clock z ->
linked call ->Yau z /\YjD call z).
Definition Yj8s :=
(forall s ls rt child z,
caller_path(Yoz(strlit "process_message"))YeY s creation_body entry ->
reached creation_body entry YeY s ->
QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycl ls rt ->
let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->
evaluate(Ycl,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->
linked call ->reg z ->YaqH call msg fence owns ->linked z).
Variable watch:word 64->Prop.
Definition Yj7N :=
(forall site fin hp len value,reached creation_body entry(Yh guestFn_set_code)site ->
YcjX entry msg watch site hp ->Ya site(strlit "code")hp ->Ya site(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->
evaluate(Yh guestFn_set_code,site)=(Some(panSem.Return value),fin) ->
lower<=clock fin ->linked site ->linked fin).

Theorem Yj7L last val:mapped entry ->evaluate(creation_body,entry)=(Some(panSem.Return val),last) ->
lower<=clock last ->owns packet bytes ->w2n msg+176<=w2n packet ->
Yhq entry(strlit "evm_empty") ->
(forall s t fr,reached creation_body entry QaQ.Ycl s ->
evaluate(QaQ.Ycl,s)=(Some(panSem.Return(ValWord fr)),t) ->YG fr) ->
Ya entry(strlit "msg")msg ->storage_before entry tx fence ->
YaqH entry msg fence owns ->(forall a,YdpI msg fence a ->watch a) ->
YeQS entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->
YgCn ->YgCo ->YdLE ->Yj8s ->Yj7N ->linked entry ->linked last.
Proof.
intros M Run Time Owned Room Empty Place Msg Storage Fields Observed(Before & SavedMark & SavedNonce & (SavedProcess & SavedRestore) & SavedInstall)Mark Nonce Restore Process Install Init.
set(P:=fun s:state 64 F=>linked s /\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s t,Yl t=Yl s ->P s ->P t).
{ intros s t E((R & W) & Old);split;[split|intros a K;exact(eq_trans(f_equal(fun z=>memory z a)E)(Old a K))];[exact(YfV s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yb8 s t E W). }
assert(Heap:forall s,P s ->exists h,Yo s h /\alignment.aligned 3 h /\w2n h<=w2n Yy).
{ intros s(((G & _) & _) & _);destruct G as(h & old & fresh & warm & Ptr & Al & Max & _);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I((R & W) & Old);split;[split|];[exact(YgJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)| |].
exact(YsY s t bs tx msg fence first owns _ _(proj1 R)Fr W).
pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as <-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(Old a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h & Ptr & Al & Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
refine(proj1(YgDm entry last val P M Run Same Move _ Empty Heap Transfer _ _ Place msg tx fence(fun s=>Yar2 s bs tx msg fence first owns)Msg Storage _ _ _(conj Init(fun _ _=>eq_refl)))).
- intros s v Ms Ps.
destruct(Heap s Ps)as(h & Ptr & A & Lim).
assert(Names:forall k,k<>strlit "ev" ->
FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(Transfer s _ h Ms);[|apply Names;discriminate|apply Names;discriminate|exact Ps].
constructor;[exact Ptr|unfold Yo;rewrite Names by discriminate;exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
- intros q args Here s child ls rt r z At(L & Old)Enter E Flow.
pose proof(YbQ creation_body entry q s(strlit "state_restore")args child ls rt At Here Enter)as Visit.
pose proof(YaN _ _ _ _ Visit)as T;rewrite Run,E in T;cbn[snd]in T.
pose proof(Same s(set_locals ls(dec_clock s))eq_refl(conj L Old))as(Lc & Oc).
destruct(SavedRestore q args s child ls rt r z At Here Enter E Flow ltac:(lia)(proj1 Lc))as(Rz & Keep).
exact(conj(conj Rz(proj1(Restore q args s child ls rt r z At Here Enter E Flow ltac:(lia)Lc)))(fun a K=>eq_trans(Keep a K)(Oc a K))).
- intros q args s body ls rt r z child message Original BoundMsg Here At Ps Active Fr Enter E Flow.
unfold Ya in Original,Msg;rewrite Msg in Original;injection Original as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:body=Yh guestFn_create_finish).
{ rewrite(YCH _ _ _ _ _ _(proj1 Ms)Enter).
exact finish_body. }
subst body;set(call:=set_locals ls(dec_clock s))in *.
pose proof(YbQ creation_body entry q s _ args _ ls rt At Here Enter)as Visit.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
+ destruct(Ye1O P child Fr Move Heap Transfer call z ret Ms Active(Same s call eq_refl Ps)E)
as(len & site & done_ & Path & Narg & Small & MsgSlot & Act & ExecInit & Exec & Close).
apply Close;pose proof(Yn _ _ _ _ _ _ Visit Path)as To.
assert(Result:reg done_ /\Yau done_ /\forall a,watch a ->memory done_ a=memory site a).
{ refine(Yj78 site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _(path_mapped _ _ _ _ M To)
Owned Room Before Narg Small _ Exec I(proj1(proj1 ExecInit))(proj2(proj1 ExecInit))).
intros x fin hp v Step Code Len Range Ptr Addr Rx Ex Link.
pose proof(Yn _ _ _ _ _ _ To Step)as AtSet.
pose proof(YaN _ _ _ _ AtSet)as T;rewrite Run,Ex in T;cbn[snd]in T.
assert(Bound:w2n msg+176<=w2n hp).
{ pose proof(proj1(proj1(proj1 ExecInit)))as(h & os & fs & ws0 & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym H)Ptr)as Equal;injection Equal as <-;pose proof(Bounds packet bytes Owned);lia. }
assert(Origin:YcjX entry msg watch x hp).
{ exists call,site,done_,ret;refine(conj Visit(conj Path(conj Exec(conj Step(conj Ptr(conj Addr(conj _(conj Bound(proj2 ExecInit))))))))).
unfold Ya;rewrite MsgSlot;exact BoundMsg. }
destruct(Install x fin hp len v AtSet Origin Code Len Small Range Ex ltac:(lia)(conj Rx Link))as(G & C).
exact(conj G(conj C(proj2(SavedInstall x fin hp len v AtSet Origin Code Len Small Range Ex ltac:(lia)Rx)))). }
exact(conj(conj(proj1 Result)(proj1(proj2 Result)))(fun a K=>eq_trans(proj2(proj2 Result)a K)(proj2 ExecInit a K))).
+ change(tag=strlit "EvmErr")in Flow;subst tag.
exact(YcKU P child Fr Move Heap Transfer call z err Ms(conj(Same s call eq_refl Ps)Active)E).
- intros s t Ms Data Dom Byte Named Eval(Ps & Old).
destruct(SavedMark s t Ms Data Dom Byte Named Eval(proj1 Ps))as(_ & _ & Keep).
destruct(Mark s t Ms Data Dom Byte Named Eval Ps)as(Key & Pt);exact(conj(conj Pt(fun a K=>eq_trans(Keep a K)(Old a K)))Key).
- intros s t At Key(Ps & Old)Eval;pose proof(YaN _ _ _ _ At)as T;rewrite Run,Eval in T;cbn[snd]in T.
destruct(Ygnv entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t
(path_mapped _ _ _ _ M At)At ltac:(lia)Key(proj1 Ps)Owned Room Before SavedNonce Eval)as(Rt & Keep).
exact(conj(Nonce s t At Key Ps Eval ltac:(lia))(fun a K=>eq_trans(Keep a K)(Old a K))).
- intros s ls rt fr z Path At Enter Name(R & W)Ev.
pose proof(YbQ creation_body entry YeY s(strlit "process_message") [Var Local(strlit "msg")]Ycl ls rt At ltac:(split;reflexivity)Enter)as Inside.
pose proof(YaN _ _ _ _ Inside)as Cut;rewrite Run,Ev in Cut;cbn[snd]in Cut.
pose proof(Same s(set_locals ls(dec_clock s))eq_refl(conj R W))as(Lc & Oc).
destruct(SavedProcess s ls rt fr z Path At Enter Name Ev ltac:(lia)(proj1 Lc)Oc)as(Final & Cells).
exact(conj(Process s ls rt fr z Path At Enter Name Ev ltac:(lia)Lc Final
(Yelx entry(set_locals ls(dec_clock s))msg fence owns Fields(fun a K=>Oc a(Observed a K))))(fun a K=>eq_trans(Cells a K)(Oc a K))).
Qed.
End Registration.
End Qcwz.

Module QcMc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QgD Qah Qadz Qoc QbF QaE QQ QaQ QaH QcO Qac QnF QAv Qni Qady QcU Qic QqQ QN Qay Qad Qbo QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Lemma YdLU(s t:state 64 F):
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
evaluate(YoH,s)=(None,t) ->G s ->G t.
Proof.
intros M Owned Room Run(Reg & Links);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,keeps_key k(fun _=>false)YoH=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(Yao k(fun _=>false)_(YoH,s)(proj1 M)Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(YMG _ _ Run)as Mem.
pose proof(proj1 Reg)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[|exact(YsY s t bs tx msg fence first owns hp hp(proj1 Reg)Heap Links)].
apply(YgJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
Qed.

Theorem Yj7Y(s t:state 64 F)rv lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->L s ->
(~Yy1 s ->~YzB s ->
YYj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t.
Proof.
intros M Owned Room Initial Sites Run Cut.
assert(Same:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R & W);split;[exact(YfV x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yb8 x y E W). }
destruct(YaQ YI driver s)as(k & Work).
destruct(classic(Yy1 s))as[Stopped|More].
{ destruct(proj2(YbY8 s t rv k M Stopped Run Work))as[E|(ep & fin & E & Root & Back)].
- exact(Same s t E(proj1 Initial)).
- assert(Me:mapped ep)by(change(mapped(Yl ep));now rewrite E).
exact(Same fin t Back(YdLU ep fin Me Owned Room Root(Same s ep E(proj1 Initial)))). }
destruct(classic(YzB s))as[Ready|Other].
2:{ exact(Ybih bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s t rv lower M Owned Room Initial(Sites More Other)Run Cut). }
refine(proj2(Yb3w s t rv k G M Ready Run Work Same _ _(proj1 Initial))).
- intros x y Mx Root;exact(YdLU x y Mx Owned Room Root).
- intros en last err v Eq Arg Body(Re & W).
destruct Ready as(ev & rec & w & Ev & Fr & Low & Emp & Cur & Gap & Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Eq;exact M).
assert(A:YD en ev)by(change(YD(Yl en)ev);rewrite Eq;exact Ev).
assert(Em:Ybd en)by(change(Ybd(Yl en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eq:globals en=globals s);exact Cur).
destruct(YsT en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(proj1 Re)as(hp & os & fs & warm & Ptr & Al & Max & _);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en last hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split;[|exact(YsY en last bs tx msg fence first owns hp hp(proj1 Re)Frame W)].
refine(YgJ en last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
Qed.
End Driver.
End QcMc.

Module QbHB.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import extra.
Import QgD Qh8 QT QlI QeO QzF Qcz QaV QQ Qab QaC QcO QJ Qac QnF QblX Qni QcU Qic QN QBO Qav QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.
Local Abbreviation move:=(YbLU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns).

Lemma Yj7E s t:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(Ywz,s)=(None,t) ->L s ->L t.
Proof.
intros Ms Owned Room Run(R & ev & rec & Fr & Low & Gap & Ez & Cz & Bz & Sz).
destruct(YbI _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yh guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YahN _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
pose proof(YUx en u ev rec err rv Ms Bz Ez Fr Cz Gap Sz eq_refl Body)as Su.
destruct(YsT en u ev rec err rv Ms Bz Ez Fr Cz Low Gap eq_refl Body)as(Keys & Wu).
pose proof(proj1(proj1 R))as(hp & os & fs & warm & Ptr & Al & Max & _).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
split.
- exact(YadO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s(set_locals(locals s)u)hp
Ms Owned Room Dom Byte Ptr Keys(fun p B=>Wu p ltac:(lia))R).
- exists ev,rec;exact(conj Fr(conj Low(conj Gap Su))).
Qed.

Definition YgCv(ep:state 64 F)lower:=
forall en r z,reached YfB ep finish_body en ->
child_run YGZ(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en ->Yl en=Yl ep ->
evaluate(finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->G en ->L z.

Lemma Yj7D ep t lower:
mapped ep ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(YfB,ep)=(None,t) ->lower<=clock t ->
G ep ->YgCv ep lower ->L t.
Proof.
intros M Own Room Arm Cut(Reg & Links)Body.
destruct(YaR0 _ _ _ _ _ _ _ _(reached_root YfB ep)Arm)as(v & u & [= <-] & Invoke & Run & ->).
destruct(YcZb _ _ _ _(proj1(path_mapped _ _ _ _ M Invoke))Invoke Run)as(en & Here & Edge & Entry & Out).
change(Yl en=Yl ep)in Entry.
assert(Ge:G en).
{ split;[exact(YfV ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Reg)|exact(Yb8 ep en Entry Links)]. }
change(lower<=clock u)in Cut.
destruct Out as[(rv & z & Ret & Exit & Time)|(exn & z & Throw & (h & last & Caught & H & Err & Hand & End) & Time)].
- exact(move z(YcP ep u(strlit "err2"))Exit(Body en _ z Here Edge Entry Ret Logic.I ltac:(lia)Ge)).
- apply(move last(YcP ep u(strlit "err2"))End).
exact(Yj7E h last(path_mapped _ _ _ _ M Caught)Own Room Hand
(move z h H(Body en _ z Here Edge Entry Throw eq_refl ltac:(lia)Ge))).
Qed.
End Driver.
End QbHB.

Module Qbl1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbP QT QU Qm5 Qap QaE QQ Qab QJ QaOL QcU Q7a Qbb4 QakC QN QaxV Qad QcC.
Open Scope N_scope.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).


Local Opaque evaluate Yi guestAst.

Section Merge.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.






End Merge.
End Qbl1.

Module Qbl2.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbb QY QT Qa2 QZ QdL QQ Qbf9 QaH QbW Q63 QcU QakC QN Qaq Qar Qay QaO Qad Qeu Qbm QaT QeE Qcd QcC.
Open Scope N_scope.

Import QaOL.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).


End Rollback.
End Qbl2.

Module Qbl3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qn9 QU Qc5 QbF Qap QbfM QahF Qak QaE QaV QQ QUq QgR QaH Qd7 QbD QJ QaOL Qub Q6u QcU Q9Q Q7k QakC Qbf QN Qaq QtW Qay Qad QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alignment.
Section Retdata.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation reg s:=(@Ybr F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Lemma Yj8z(s t:state 64 F)ev dst cap len rv:
mapped s ->w2n msg+176<=w2n packet ->
YD s ev ->YG ev ->Ya s(strlit "n")len ->
eval s(Ya7(strlit "ev")216)=Some(ValWord cap) ->eval s(Ya7(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->Ya8F bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns s dst(w2n cap) ->
evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
Yau s ->Yau t.
Proof.
intros M Room Ev Fr Arg Cap Dst NZ Fits(After & Bounds & Separated & Catalog)Run(Tables & Original)Links.
pose proof Tables as(hp & os & fs & ws0 & Ptr & Al & Max & BsEnd & TxEnd & Fence & Msg & FF & _).
pose proof(Bounds hp Ptr)as Fit.
pose proof(Ya8L s t len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
destruct(YaQ YI(Yh guestFn_set_retdata)s)as(k & Work).
destruct(Ye2h s t ev dst cap len rv k(proj1 M)Ev Arg Cap Dst NZ Fits Small ltac:(pose proof(w2n_lt hp);lia)Run Work)
as(_ & Keys & _ & Keep).
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Outside:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n dst \/w2n dst+w2n cap<=w2n a) ->memory t a=memory s a).
{ intros a Low Sep;apply Keep;[destruct Sep;[left|right];lia|apply(Ypy ev 152 a Fr);[lia|change(w2n hp<=scratchStart)in Max;lia]]. }
destruct Tables as(h & old & fresh & warm & L).
change(YFq s bs tx msg fence first h old fresh warm owns)in L.
pose proof L as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & Tx & Warm & Gr & _).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
refine(YgCj s t bs tx msg fence first hp old fresh warm owns L _ Keys Dom Byte Links).
intros a[B|[T|[MsgCell|(r & b & n0 & I & Seg & Cell)]]];apply Outside;unfold YA in *;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I))))as(Base & Width & Wide & Live).
destruct(Ycu s hp _ _ _ _ Live Base Wide b n0 Seg)as(_ & _ & End);lia.
- pose proof(Separated hp old fresh warm Ptr Block Tx Warm Gr r(in_or_app _ _ _(or_introl I))b n0 Seg)as Far.
unfold YS in Far;destruct Far;[right|left];lia.
Qed.

Theorem Yj72(x z:state 64 F)args body ls rt r ev:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->
YD x ev ->YG ev ->Ybd x ->
QJ.entry_call x(strlit "set_retdata")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
(forall len cap,Ya call(strlit "n")len ->eval call(Ya7(strlit "ev")216)=Some(ValWord cap) ->
len<>n2w 0 ->w2n len<=w2n cap ->exists dst,eval call(Ya7(strlit "ev")144)=Some(ValWord dst) /\
Ya8F bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap)) ->
evaluate(body,call)=(r,z) ->Yaf r ->reg call /\Yau call ->reg z /\Yau z.
Proof.
intros M Owned Room Ev Fr Ew Enter call Reuse Run Flow(Reg & Links).
split.
- exact(proj1(YdQ2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(fun _=>False)x z args body ls rt r ev M Owned Room ltac:(intros a Bad;destruct Bad)Ev Fr Ew Enter Reuse Run Flow Reg)).
- destruct Ew as(empty & Empty).
pose proof(proj1 Reg)as(hp & os & fs & warm & Layout).
change(YFq call bs tx msg fence first hp os fs warm owns)in Layout.
pose proof Layout as(Ptr & Al & Max & BsEnd & TxEnd & Fence & Msg & FF & _ & _ & _ & _ & _ & Gr & _).
pose proof(YCH x _ args body ls rt(proj1 M)Enter)as B.
assert(Decl:Ym9(strlit "set_retdata")=Yh guestFn_set_retdata)by(vm_compute;reflexivity).
rewrite Decl in B;subst body.
destruct(QtW.entry_sok x _ args _ ls rt(proj1 M)Enter(strlit "n")One ltac:(vm_compute;reflexivity))as(val & N & Shape).
destruct(Ye4 val Shape)as(len & ->).
destruct(YcG x z(strlit "set_retdata")args(Yh guestFn_set_retdata)ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv & ->).
assert(Arg:Ya call(strlit "n")len)by exact N.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(Ypy ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(decide(len=n2w 0))as[->|Nonzero].
+ destruct(Y48 call z ev empty rv Arg Ev Empty Run)as(G & W).
refine(YaJh call z bs tx msg fence first hp hp owns packet bytes(proj1 Reg)Ptr _
(N.le_refl _)Room(or_introl Owned)_ _ Dom Byte _ Links).
* unfold Yo;now rewrite G.
* now rewrite G.
* now rewrite G.
* intros a Low _;apply W;apply Away;change(w2n hp<=scratchStart)in Max;lia.
+ destruct(YBw call ev 216 M Fr Ev ltac:(lia)eq_refl)as(cap & Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ destruct(Reuse len cap Arg Cap Nonzero ReuseCase)as(dst & Dst & Area).
exact(Yj8z call z ev dst cap len rv M Room Ev Fr Arg Cap Dst Nonzero ReuseCase Area Run Reg Links). }
pose proof(Ya8L call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
destruct(YcnE call z ev hp len cap rv(proj1 M)Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia)Arg Cap Grow Small Run)
as(Keys & Bounds & Destination & Used & Capacity & W).
set(top:=Y7P hp len)in *.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
refine(YaJh call z bs tx msg fence first hp top owns packet bytes(proj1 Reg)Ptr _ ltac:(lia)Room
(or_introl Owned)_ _ Dom Byte(fun a Bound _=>Keep a Bound)Links);unfold Yo;rewrite Keys,FLOOKUP_UPDATE;reflexivity.
Qed.
End Retdata.
End Qbl3.

Module QsC.
Import QgW Qcj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh8 Qc5 QZe QMn Qcz Qa1 QbF Qap QaE QbK QaV Qbr QQ Ql5 QgR Qab QcO Qao QJ QaW Qbv Qac Qag QbHB QnF QcU Qaa QN QOC Qln QbU QcC.
Import Q8J Qis Qa3 QBT QQv Qba5.
Import QblT QauK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.

Import Qbl1 QMf Q7a QG.
Import QT QU QAo Q63 Qbl2 Q6u Qbl3 Q6E Qd7 QOv.
Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let step:=fun s t=>G s ->G t.
Lemma Yb6i(p:prog 64)x y o:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->YatE x y ->evaluate(p,x)=(o,y) ->step x y.
Proof.
intros M Owned Room(Keys & Words)E R.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
pose proof(proj1(proj1 R))as(hp & os & fs & warm & Ptr & Al & Max & _).
change(w2n hp<=scratchStart)in Max.
exact(YadO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp
M Owned Room Dom Byte Ptr Keys(fun p B=>Words p ltac:(lia))R).
Qed.

Definition YdLS(root:prog 64)(start:state 64 F)lower:=
forall site args x body ls rt r z,reached root start site x ->YJ site(strlit "state_restore")args ->
QJ.entry_call x(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->step call z.

Definition YeRg(call z:state 64 F) :=
owns bs 80 /\owns tx 72 /\owns fence(w2n first-w2n fence) /\
exists kid h ac sk,Ya call(strlit "child")kid /\YG kid /\
YeH call h kid ac sk /\Ybf call kid msg /\G z.

Definition YdLL(z:state 64 F) (call:state 64 F) :=
G z /\forall a,w2n a+8<=w2n tx ->memory z a=memory call a.

Definition Yabb(r:option(result 64)) (x call z:state 64 F) (f:funname) (args:list(exp 64)):=
if bool_decide(f=strlit "set_retdata")then
G call ->exists ev,YD x ev /\YG ev /\
(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->
Yb8D bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev)
else if bool_decide(f=strlit "rollback_child_access")then
(~exists child,Ya call(strlit "child")child /\YHl(memory call)child 168 264 /\YHl(memory call)child 176 272) ->
G call ->YeRg call z
else if bool_decide(f=strlit "incorporate_child_on_success")then
G call ->exists parent,YD call parent /\YG parent /\(~Yajv call parent ->
YdLL z call)
else if bool_decide(f=strlit "create_finish")then
G call ->exists child,YD call child /\YG child /\
(forall v,r=Some(panSem.Return v) ->Yb6e call bs tx msg fence first child)
else step call z.

Lemma YdLN initial site x body ls rt f args r z lower:
mapped initial ->reached QG.entry_call initial site x ->YJ site f args ->lower<=clock z ->
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->Ybd x ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->
YD4 call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns body ->Yabb r x call z f args ->step call z.
Proof.
intros M0 Visit SiteName Time Mx Owned Room Empty Enter call Body End All Site R.
unfold Yabb in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
- apply bool_decide_spec in Rd;subst f.
destruct(Site R)as(ev & Active & Placed & Reuse).
refine(Yj72 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x z args body ls rt r ev Mx Owned Room Active Placed Empty Enter _ Body End R).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+ destruct(QbSl.Yb9f x _ body ls rt(proj1 Mx)Enter)as(src & size & Args & _ & N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+ exact(YdQ0 bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns
(set_locals ls(dec_clock x))ev len cap Mx Active Placed(Reuse Nonliteral)Cap NZ Fits).
- destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
+ apply bool_decide_spec in UndoAccess;subst f.
destruct(YcG x z(strlit "rollback_child_access")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv & ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YCH _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with(~?P0 ->_)=>destruct(classic P0)as[Matched|Different]end.
* destruct Matched as(child & Ch & Ac & St).
exact(Yb6i _ call z _ Mx Owned Room(Ycsn call z child rv Mx Ch Ac St Body)Body R).
* destruct(Site Different R)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Post);exact Post.
+ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success.
2:{ destruct(bool_decide(f=strlit "create_finish"))eqn:Create;[|exact(Site R)].
apply bool_decide_spec in Create;subst f.
destruct(Site R)as(child & Active & Placed & Publish).
assert(B:body=Yh guestFn_create_finish)by(rewrite(YCH _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;exact(Yj7F call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z child r
Mx Owned Room Active Placed Publish All Body End Time R). }
apply bool_decide_spec in Success;subst f.
destruct(Site R)as(parent & Active & Placed & Nonempty).
destruct(YcG x z(strlit "incorporate_child_on_success")args body ls rt r(proj1 Mx)
ltac:(vm_compute;reflexivity)Enter Body End)as(rv & ->).
assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YCH _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
destruct(classic(Yajv call parent))as[Zero|Other].
2:{ exact(proj1(Nonempty Other)). }
exact(Yb6i _ call z _ Mx Owned Room
(proj1(YbYl call z parent rv Mx Active Placed Zero Body))Body R).
Qed.

Definition YdLG(en:state 64 F)lower :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcz.finish_body en site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
match Yy4 f with
|finish_other=>f<>strlit "state_restore" ->f<>strlit "create_finish" ->Yabb r x call z f args
|finish_stack|finish_copy=>G call ->YM2 x f args
|_=>True end.

Theorem Yj70(initial en z:state 64 F)r lower:
mapped initial ->reached QG.entry_call initial Qcz.finish_body en ->
mapped en ->Ybd en ->owns packet bytes ->w2n msg+176<=w2n packet ->YdLS Qcz.finish_body en lower ->
YD4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Qcz.finish_body ->Yag2 en bs tx msg fence first ->YdLG en lower ->
evaluate(Qcz.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->step en z.
Proof.
intros M0 Root M EmptyAtEntry Owned Room Restore All(kid & rec & parent & Active & Cur & Par & Fk & Fp & Creation)Calls Run Flow Cut Init.
set(P:=fun x:state 64 F=>exists y,mapped y /\G y /\Yx x=Yx y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B(u & Mu & Gu & Ax & Dx & Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y & My & (Ry & W) & E & D & B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h & os & fs & ws0 & Ptr & Al & Max & _).
refine(YadO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns y x h
My Owned Room D B Ptr _ _(conj Ry W));intros;[now rewrite Gl|now rewrite Mem]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qcz.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaN _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.Qis.YvX Qcz.finish_body en P Qcz.finish_body).
{ refine(YcV6 Qcz.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yx F)E)|exact(f_equal(@memaddrs 64 F)E)|exact(f_equal(@be 64 F)E)].
- intros k e K x o y Lex Px E Out;pose proof(Yac _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YP _ _ _ _ E Mx));[|exact Px].
refine(Yb6i _ x y o Mx Owned Room _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;
repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y Lex Px E Out;pose proof(Yac _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YP _ _ _ _ E Mx));[|exact Px].
refine(Yb6i _ x y o Mx Owned Room _ E).
split.
2:{ destruct(YamQ en x _ kid rec parent(proj1 M)Active Cur Par Fk Fp Lex)as(ev & Ev & Fr).
destruct(Yqg _ _ _ _ _ At EmptyAtEntry)as(empty & Name).
intros a Low;cbn[YaoS]in H;destruct(Yi5 de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & m & Dst & Val & Write & ->)];[reflexivity|].
assert(Word:w2n k<280 /\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YT4 _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(YalI _ _ _ Name _ Val)]. }
destruct Word as(Offset & w & ->);refine(YBi _ _ _ _ _ _ _ Write).
rewrite(YafR x de k ev dst Off Ev Dst);cbn;split;[apply(Ypy ev(w2n k)a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;reflexivity.
- intros site f args Pick Here x body ls rt o y Lex Px Enter Body End.
pose proof(Yac _ _ _ _ Lex)as At.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry(set_locals ls(dec_clock x))y(YP _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+ pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick Lex Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:YM2 x f args \/step(set_locals ls(dec_clock x))y).
{ destruct(Yy4 f)eqn:Kind.
- left;unfold YM2;rewrite Kind;exact Logic.I.
- left;unfold YM2;rewrite Kind;exact(YamQ en x site kid rec parent(proj1 M)Active Cur Par Fk Fp Lex).
- left;exact(Site R).
- left;exact(Site R).
- exfalso;rewrite(Ydne f Kind)in Here;exact(YbGO en x site args Lex Here).
- right;destruct(decide(f=strlit "state_restore"))as[->|Diff].
+ exact(Restore site args x body ls rt o y At Here Enter Body End(Time _ _ _ _ Inside Body)).
+ assert(Other:Yabb o x(set_locals ls(dec_clock x))y f args).
{ destruct(decide(f=strlit "create_finish"))as[->|No];[|exact(Site Diff No)].
destruct(Ycvr en x site args rec kid bs tx msg fence first body ls rt
(proj1 Mx)Cur Active Creation Lex Here Enter)as(Ac & Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
exact(YdLN initial site x body ls rt f args o y lower M0
(Yn _ _ _ _ _ _ Root At)Here(Time _ _ _ _ Inside Body)Mx Owned Room
(Yqg _ _ _ _ _ At EmptyAtEntry)Enter Body End
(YaQc en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Qcz.finish_body body _ Inside All)Other). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(Yb6i body(set_locals ls(dec_clock x))y o Mx Owned Room
(Yb2g x y f args body ls rt o Mx(Yqg _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+ exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _(lr0 _ _)(Intro en M Init)Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
Definition Yass(ep:state 64 F)lower:=
forall en r z,reached YfB ep Qcz.finish_body en ->
child_run YGZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->Yl en=Yl ep ->
evaluate(Qcz.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->G en ->
YdLG en lower /\Yce z.

Theorem Yj71 initial a ep lower:
mapped initial ->reached QG.entry_call initial Ybv a ->
mapped a ->Ybd a ->owns packet bytes ->w2n msg+176<=w2n packet ->
reached Ybv a YfB ep ->YdLS YfB ep lower ->
YD4 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfB ->
(forall en,Yl en=Yl ep ->Yag2 en bs tx msg fence first) ->Yass ep lower ->
YgCv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower.
Proof.
intros M0 Root M Empty Owned Room Arm Restore All Frames Sites en r z Here Edge Entry Run Flow Time Ge.
destruct(Sites en r z Here Edge Entry Run Flow Time Ge)as(Writers & Stack).
split;[|exact Stack].
pose proof(Yn _ _ _ _ _ _ Arm Here)as At.
refine(Yj70 initial en z r lower M0(Yn _ _ _ _ _ _ Root At) (path_mapped _ _ _ _ M At)
(Yqg _ _ _ _ _ At Empty)Owned Room _
(YaQc ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfB _ _ Here All) (Frames en Entry)Writers Run Flow Time Ge).
intros site args x body ls rt o y Hit.
exact(Restore site args x body ls rt o y(Yn _ _ _ _ _ _ Here Hit)).
Qed.
End Body.
End QsC.

Module Qaoh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QgD Qh8 Qep QIh QU QaPc QiR QaK Qa1 QQ QcQ QaQ Qab QcO QJ Qcwz QnF QcMc Qlv QcU Qic QaH5 Qaa QN QcC.
Import QsC QMf QyC.
Import Qpa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Definition YeQM(s:state 64 F)lower :=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->Ydx L s a lower ->L a ->forall ep,evaluate(Qep.epilogue_call,a)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->evaluate(YfB,ep)=(None,b) ->G ep ->YjD a ep ->
reached Ybv a YfB ep ->
YdLS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfB ep lower ->
YD4 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfB ->G b /\(Ya b(strlit "go")(n2w 0) \/L b)) /\
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Ydx L s a lower ->L a ->L b).

Theorem Yj7Z entry s lower watch:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
reached creation_body entry driver s ->
YdpP entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->
YdLE entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ->
YD4 entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns creation_body ->
YeQM s lower ->
YYj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros M Owned Room Root Save Restore All(Child & Dispatch).
split;[|exact Dispatch].
intros a b At Done E Cut Origin(Ga & Sa).
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(YafT a b Done E)as(ep & _ & Epi & Exit).
assert(Time:lower<=clock ep).
{ destruct Exit as[(_ & Run)|(_ & _ & Run)];pose proof(evaluate_clock _ _ _ _ Run);lia. }
assert(Post:G ep /\YjD a ep).
{ refine(YfUw a ep(fun s=>G s /\YjD a s)lower(proj1 Ma)_ _ Epi Time(conj Ga(Ymc _ _ eq_refl))).
- intros x y Q((Rx & W) & Px);split;[|exact(Yn3 a x y Px(Ymc x y Q))].
split;[exact(YfV x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Rx)|].
exact(Yb8 x y Q W).
- intros q args x body ls rt v z Visit Here Enter call Eval Tz(Gc & Pc).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _(YdsN a Done)Visit)))as Hit.
destruct(Restore q args x body ls rt(Some(panSem.Return v))z Hit Here Enter Eval Logic.I Tz Gc)as(Lz & Pz).
split;[|exact(Yn3 a call z Pc Pz)].
split;[exact(proj1(Save q args x body ls rt(Some(panSem.Return v))z Hit Here Enter Eval Logic.I Tz(proj1 Gc)))|
exact Lz]. }
destruct Post as(Ge & Protected).
destruct Exit as[(_ & Run)|(Kind & Path & Arm)].
- split;[|left;exact(Yatr ep b Run)].
exact(YdLU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep b
(YP _ _ _ _ Epi Ma)Owned Room Run Ge).
- apply(Child a b At Done E Cut Origin(conj Ga Sa)ep Epi Kind Arm Ge Protected Path).
2:{ exact(YaQc entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns creation_body _ _
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Path))All). }
intros q args x body ls rt r z Visit Here Enter call Eval Flow Tz Gc.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit)))as Hit.
split;[exact(proj1(Save q args x body ls rt r z Hit Here Enter Eval Flow Tz(proj1 Gc)))|
exact(proj1(Restore q args x body ls rt r z Hit Here Enter Eval Flow Tz Gc))].
Qed.
End Driver.
End Qaoh.

Module Qbxx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbJ3 Qj2 QdA QxM Qah Qau Qb8 Qan QaK Qbj QaE QbQ Qc6 Qqd QbE QQ QaQ Qbp Qab Qai QcL QcO QJ Qac Qni Qaa QN QG QCo Qad Qaw Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.

Lemma Ya7f input ctxt s0 k head pre s t lower v hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->reached driver head Yz s ->
QbE.driver_prefix head pre ->lower+1<=clock pre ->Yl s=Yl pre ->
YbL start pre ->
Yo s hp ->w2n hp<=w2n Yy ->Yce s ->Yl4 s v ->
eval s Yan=Some(ValWord(n2w v)) ->evaluate(Yz,s)=(None,t) ->
Yce t /\
(forall key,List.In key Yie ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros D start M U P Root At Prefix Cut Eq Bank H Lim(child & r & Fr & Lo & Gap & E' & R' & _)Kind Fetch Call.
pose proof(Yad guestAst _ s0 D)as Base.
destruct Bank as(ev & rec & tail & root & stack & X0 & _ & _ & _ & _ & Buf0 & _).
pose proof(YlZ start pre Ycc lower M Base U P eq_refl
(Yn _ _ _ _ _ _ Root(Ycf head pre Prefix))ltac:(lia))as A.
assert(Arena:Y7 s)by(change(Y7(Yl s));now rewrite Eq).
assert(X:Yaw s ev rec)by(change(Yaw(Yl s)ev rec);now rewrite Eq).
assert(Buf:Yab s ev)by(change(Yab(Yl s)ev);now rewrite Eq).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(proj1 X)as(E & R & _);unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yadz input ctxt s0 k s t v ev rec hp D Site Kind(YQB start s M Base Site)
Ms Arena X Buf Fetch Fr Lo Gap H Lim Call)as(St & Keys & W).
destruct memory_route_keys as(KT & KF & KA).
split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|split].
- intros key I;apply in_app_iff in I as[I|[<-|[<-|[]]]].
+ exact(Keys key I).
+ exact(Yao _ _(proj1 accounts_key_preserved)(Yz,s)(proj1 Ms)KA _ _ Call).
+ exact(Yao _ _(proj1 system_account_index_name)(Yz,s)(proj1 Ms)KF _ _ Call).
- exact W.
Qed.
End Qbxx.

Module QvD.
Import Qu5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qkh Qas QT QdI QbC Qan QaK Qaj QQ Qab Qai QcO QJ QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qaa QN Qih QG Qaz QdZ QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YeQK input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)root site a b(op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yho start pl ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygo start root site ->reached QG.entry_call start root site ->
reached root site Yz a ->w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
eval a Yan=Some(ValWord(w2w op)) ->w2n op=71 ->YmD owns a ->
evaluate(Yz,a)=(None,b) ->lower<=clock b ->
let live:=fun x=> (Ybr x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau x) /\Yce x in
live a ->live b.
Proof.
intros D start U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room Sub KeyEnd Geo Fetch Byte Identified E Time live Live.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Live as(Ga & ev & rec & Fr & Small & Gap & St).
destruct(Identified ev(proj1 St))as(current & target & Fit & Link & Field & Query).
change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
refine((fun out=>conj(proj1 out)(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Small(conj Gap(proj2 out)))))))
(Yj7z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec a b current target
(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Root Route))Fr Small Gap Owned Room Fetch Fit Link Field _(conj Ga St)E)).
intros x z v Here Name((R & Prev) & Stack)Run.
assert(Cut:lower<=clock z)by(pose proof(YaN _ _ _ _ Here)as T;rewrite E,Run in T;exact(N.le_trans _ _ _ Time T)).
pose proof(Yn _ _ _ _ _ _ Route Here)as Get.
pose proof(Yn _ _ _ _ _ _ Root Get)as To.
assert(O:Ygo start(Yh guestFn_get_account)x).
{ destruct Packet as(out & A & V);exists out;exact(conj A(Yn _ _ _ _ _ _ V Get)). }
split.
- exact(YaP8 _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x z v
D U P Nib Sponge Bl Floor Arr O To Run Cut Room Sub(ex_intro _ target(conj Name Query))
(Y8t _(or_intror(or_introl eq_refl))x lower bs tx msg fence first owns target(path_mapped _ _ _ _ M0 To)
ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- exact(YjXN input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x z v target ev rec
D U P Nib Sponge Bl Arr Floor O To Fr Gap Stack Run Cut Room Sub Name Query R).
Qed.
Theorem YPE input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)root site a b(op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yho start pl ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygo start root site ->reached QG.entry_call start root site ->
reached root site Yz a ->w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
eval a Yan=Some(ValWord(w2w op)) ->w2n op=71 ->YmD owns a ->
evaluate(Yz,a)=(None,b) ->lower<=clock b ->
(Ybr a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau a) /\Yce a ->
YeG a b bs tx msg fence first.
Proof.
intros D start U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room Sub KeyEnd Geo Fetch Byte Identified E Time Live.
refine(YeRd bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns a b Live _).
intros wide Incl Init.
refine(YeQK input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide root site a b op
D U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room(fun p len H=>Incl p len(Sub p len H))
KeyEnd Geo Fetch Byte _ E Time Init).
intros ev Active.
destruct(Identified ev Active)as(current & target & Fit & Link & Field & Small & Q).
exists current,target;split;[exact Fit|split;[exact Link|split;[exact Field|split;[exact Small|]]]].
intros addr Word;destruct(Q addr Word)as(p & len & R & C).
exists p,len;exact(conj(Incl p len R)C).
Qed.
End QvD.

Module QtU.
Import Qu5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qas Qh8 QT Qep QU QbC QiR Qan QaK Qa1 QaE Qaj Qqr QQ QaQ Qab Qai QcO QJ QaW Q0g QUl QVf Qaoh Qlv Q0r QcU QhK Qaa Qag QY QN QG Qbh QdZ QcC.
Import QblX Qcce Qih QjJ.
Import Qccd QdI.
Import Qccf Qaz.
Import QnF QbHB QsC.
Import Qbxx Qj2 Qho QdA BBCopy QmK QjI QbE Qa5 Qbj Qac.
Import QauK.
Import QvD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Definition Ya7h(start s:state 64 F)lower :=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->Ydx L s a lower ->L a ->forall ep,evaluate(Qep.epilogue_call,a)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->evaluate(YfB,ep)=(None,b) ->G ep ->
(exists pre,QbE.driver_prefix s pre /\Yal Yap pre=true /\
lower+1<=clock pre /\Yl a=Yl pre /\YbL start pre /\
YbLS pre bs tx msg fence first) /\
Yass bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) /\
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->YGH(w2n op) ->~(w2n op=71 /\YmD owns a) ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\(Ybh a ev 16=0 ->w2n op=71)) ->
Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Ydx L s a lower ->L a ->
(List.In(w2n op)Yfi ->Ycvu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower) /\
(~List.In(w2n op)Yfi ->
(exists pre,QbE.driver_prefix s pre /\Yal Yap pre=true /\
lower+1<=clock pre /\Yl a=Yl pre /\YbL start pre) /\
((w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) ->YdU a) /\
((w2n op=82 \/w2n op=83) ->forall ev,YD a ev ->YJA(memory a)ev=true))).

End Driver.

Theorem YaP7 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)root site head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yho start pl ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygo start root site ->reached QG.entry_call start root site ->
reached root site driver head ->w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
(forall ev,YD head ev ->Ybh head ev 16=0) ->YmD owns head ->
Ya7h bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start head lower ->
YeQM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns head lower.
Proof.
intros D start U P Digit Nib Sponge Bl Floor Arr Packet Root Head Room Sub KeyEnd Geo EmptyHead TargetHead(Finish & Other).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Root Head))as Mhead.
split.
{ intros a b At Done E Cut Origin Start ep Epi Kind Arm Ge Protected Path Restore All.
destruct(Finish a b At Done E Cut Origin Start ep Epi Kind Arm Ge)as((pre & _ & _ & _ & Same & Bank & Seed) & Calls).
pose proof(Yj71 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start a ep lower
M0(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Head At)) (path_mapped _ _ _ _ Mhead At)ltac:(destruct Start as(_ & ev & rec & Fr & Small & Gap & Ev & Cur & Empty & _);exact Empty)
(Sub _ _(or_intror(conj eq_refl eq_refl)))Room Path Restore All
(fun en Entry=>YaP9 start pre a ep en bs tx msg fence first
(proj1(path_mapped _ _ _ _ Mhead At))Same Bank Seed Epi Kind Entry Protected)Calls)as Body.
pose proof(YP _ _ _ _ Epi(path_mapped _ _ _ _ Mhead At))as Mep.
pose proof(Yj7D bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ep b lower
Mep(Sub _ _(or_intror(conj eq_refl eq_refl)))Room Arm Cut Ge Body)as End.
exact(conj(proj1 End)(or_intror End)). }
intros a b op At Fetch No E Time Origin Live.
pose proof(Yn _ _ _ _ _ _ Head At)as Route.
destruct(classic(YjQ op))as[Ar|NotAr].
{ exact(YeQJ input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns a b op
D M0(Yn _ _ _ _ _ _ Root Route)Ar Fetch E Digit
ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)Bl Floor Arr Live). }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
exact(YeQL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start a b
M0(Yn _ _ _ _ _ _ Root Route)Fetch E(fun x len X=>Sub x len(or_introl X))Geo Live). }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
{ change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Temp in Fetch.
exact(YeRj input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)
D M0(Yn _ _ _ _ _ _ Root Route)Fetch E(fun x len X=>Sub x len(or_introl X))KeyEnd Geo Live). }
pose proof(Yabd a op NotAr Hash Temp No)as Cases.
assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
destruct(classic(w2n op=71 /\YmD owns a))as[(Byte & Identified)|Missing].
2:{ assert(Operands:forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\(Ybh a ev 16=0 ->w2n op=71)).
{
intros ev Active;destruct(YbAE a op ev No Active)as(Enough & Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Bad|[]]];congruence]. }
assert(Different:Yx a<>Yx head).
{
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
assert(Active:forall ev,YD a ev ->YD head ev)by(unfold YD;now rewrite Gl).
destruct Live as(_ & ev & rec & Fr & Small & Gap & St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold Ybh,Yj;rewrite Mem;exact(EmptyHead ev(Active ev Ev)).
- intros frame Ef;destruct(TargetHead frame(Active frame Ef))as(current & target & Fit & Link & Field & Q).
exists current,target;unfold Yj in *;now rewrite Mem. }
destruct(Other a b op At Fetch No NotAr Hash Cases Missing Operands Different E Time Origin Live)as(Write & Read).
destruct(classic(List.In(w2n op)Yfi))as[Writer|Reader].
{ exact(Yb6j bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns a b op lower Fetch
(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Root Route)) (Sub _ _(or_intror(conj eq_refl eq_refl)))Room
(Write Writer)E Time Live). }
destruct(Read Reader)as((pre & Prefix & On & Cut & Eq & Bank) & Copy & Store).
assert(Kind:Yl4 a(w2n op)).
{ unfold Yl4.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C(Copy C))|right;right;right;right;exact(conj S(Store S))].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
refine(YeQ0 input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)
D M0(Yn _ _ _ _ _ _ Root Route)_ E(fun x len X=>Sub x len(or_introl X))KeyEnd Geo Live).
intros hp Ptr Max Stack.
destruct(Ya7f input ctxt s0 k head pre a b lower(w2n op)hp D M0 U P
(Yn _ _ _ _ _ _ Root Head)At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)as(Post & Keys & W).
split;[exact Post|split;[exact Keys|]].
intros addr Low _ End;apply W;lia. }
exact(YeQK input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns root site a b op
D U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room Sub KeyEnd Geo Fetch Byte Identified E Time Live).
Qed.
End QtU.

Module QjU.
Import QY.
Import Qv0 QfR.
Import Qbe2.
Import QbnY QaKM.
Import QaFp.
Import Qs3 Qgj.
Import QV4.
Import QuO.
Import Qlr QaFU Qcy QcY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import BBCopy Qho QjJ QdA Qh8 Qep QU QiR QaK Qa1 Qbj QaE Qqr QbE Qa5 QaQ QcO QJ Qag QtU QbAc QnF QsC Qlc QblX Qlv QcU QN QG Qbh QmK QcC.
Import QiS.
Import QaAr QaR Qih.
Import QaA Qas QdI Qaz.
Import Qan Qbxn.
Import QZP Quk Qic QgD Qcf Qac.
Import QPM.
Import Qgd.
Import Qnh QQ.
Import QaFk Qp8 QaR5 Qaa.
Import QwT Qcj QkL.
Import QtY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Ybap {F}(Live:state 64 F->Prop)head bs msg x:=
payment_history Live head x /\Yob head bs msg x.

Definition YgT {F}(start head:state 64 F)bs pl rows n bo arr tx log buf msg fence first(Live:state 64 F->Prop)x:=
(YbL start x /\Ym4 bs tx msg fence first x) /\
payment_packet start bs tx msg fence first x /\(Yob head bs msg x /\Yj x msg 32=Yj head msg 32) /\
(QbE.driver_prefix head x ->Live x ->forall a,Yl a=Yl x ->
receipt_journal a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).

Definition Yc1z {F}(start:state 64 F) (lower:N) :=
forall head bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop),
let Live:=fun s:state 64 F=>(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s) /\Yce s in
reached QG.entry_call start driver head ->
Yho start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
(forall x,reached driver head Ycc x ->Ybt x log) ->
YZ head bs tx msg fence first owns ->YiM head msg owns ->
(forall child,YD head child ->Ybf head child msg) ->
(YmQ(YcY head) ->Yob head bs msg(YcY head)) ->
YjL head lower Live ->
(Yakw head(lower+1)bs tx msg fence first Live /\
YaxM start head(lower+1)bs tx msg fence first Live pl rows n bo arr log buf /\
YcWy start head(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(fun x=>payment_history Live head x /\Ym4 bs tx msg fence first x /\Yob head bs msg x) /\
YcDv start head(lower+1)bs tx msg fence first(payment_history Live head)pl rows n bo arr log(BuilderKeyBuffer buf)) ->
(YaJO start head(lower+1)bs tx msg fence first(payment_history Live head) ->
YeQQ start head(lower+1)bs tx msg fence first(Ybap Live head bs msg)) /\
(((YdLQ start head(lower+1)bs tx msg fence first(Ybap Live head bs msg) ->
YdLW start head(lower+1)bs tx msg fence first(Ybap Live head bs msg)) ->
YdLC start head(lower+1)bs tx msg fence first(Ybap Live head bs msg)) ->
forall x,live_history Live head x ->Yal Yap x=true ->
lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x).

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Definition Yj79(start s:state 64 F)lower :=
YjL s lower L /\
(YaxM start s(lower+1)bs tx msg fence first L pl rows n bo arr log buf /\
YaQN start s(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L) /\
YaJO start s(lower+1)bs tx msg fence first(payment_history L s) /\
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->Ydx L s a lower ->L a ->forall ep,evaluate(Qep.epilogue_call,a)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->evaluate(YfB,ep)=(None,b) ->G ep ->
Yass bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) /\
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->YGH(w2n op) ->~(w2n op=71 /\YmD owns a) ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\(Ybh a ev 16=0 ->w2n op=71)) ->
Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Ydx L s a lower ->L a ->
(List.In(w2n op)Yfi ->Y6b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)).

Lemma YaX1(start s:state 64 F)lower:
code start=Yi ->reached QG.entry_call start driver s ->
(forall ev,YD s ev ->Ybh s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YmD owns s ->
YzG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
YjL s lower L ->
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->YGH(w2n op) ->~(w2n op=71 /\YmD owns a) ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\(Ybh a ev 16=0 ->w2n op=71)) ->
Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Ydx L s a(lower+1) ->L a ->
(List.In(w2n op)Yfi ->Y6b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
Yakw s(lower+1)bs tx msg fence first L.
Proof.
intros Code At Empty M Own Room Target Balance Fuel Dispatch.
pose proof(YgCS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower
M Own Room Empty Target Balance Dispatch)as Regions.
assert(Pass:Yakw s(lower+1)bs tx msg fence first L).
{ intros x Past On Time Lx Hist a u op Eq Here Fetch No Writer Call BoundU.
assert(Copy:(w2n op=60 \/List.In(w2n op)YmA) ->YdU a).
{ intro Need;exact(proj1(YFs start a x Code
(Yn _ _ _ _ _ _ At Here)Eq(Fuel x Past On ltac:(lia)Hist a op Eq Here Fetch(or_intror Need)))). }
split;[|exact Copy].
refine(Regions a u op Here Fetch No Writer Call ltac:(lia)
(ex_intro _ x(conj Past(conj On(conj Time(conj Eq Hist)))))
(YbLU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x a Eq Lx)_).
revert Copy Writer;generalize(w2n op);clear - a;intros v Copy Writer.
unfold YMw.
destruct(classic(v=60 \/ List.In v YmA))as[Special|Ordinary].
- specialize(Copy Special);tauto.
- cbn in Writer,Ordinary|-*;intuition congruence. }
exact Pass.
Qed.

Lemma YeQV(start s:state 64 F)lower:
Yc1z start lower ->code start=Yi ->reached QG.entry_call start driver s ->
Yho start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
(forall x,reached driver s Ycc x ->Ybt x log) ->
YZ s bs tx msg fence first owns ->YiM s msg owns ->
(YmQ(YcY s) ->Yob s bs msg(YcY s)) ->
(forall child,YD s child ->Ybf s child msg) ->
(forall ev,YD s ev ->Ybh s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YmD owns s ->
YzG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
YjL s lower L /\
(YaxM start s(lower+1)bs tx msg fence first L pl rows n bo arr log buf /\
YaQN start s(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L) /\
YaJO start s(lower+1)bs tx msg fence first(payment_history L s) ->
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->YGH(w2n op) ->~(w2n op=71 /\YmD owns a) ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\(Ybh a ev 16=0 ->w2n op=71)) ->
Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Ydx L s a(lower+1) ->L a ->
(List.In(w2n op)Yfi ->Y6b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
forall x,live_history L s x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start s bs pl rows n bo arr tx log buf msg fence first L x.
Proof.
intros Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance(Fuel & Move & Step)Dispatch.
destruct Move as(Packet & Access).
destruct(Yflk start s(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L At
ltac:(pose proof(proj1 Geo);lia)
(fun x H=>Yd8 x bs tx msg fence first _ owns(proj1(proj1(proj1 H)))Sub)Access)as(LoadAt & Edges).
pose proof(YaX1 start s lower Code At Empty M Own Room Target Balance Fuel Dispatch)as Pass.
destruct(Seed s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Links0 Initial Fuel(conj Pass(conj Packet(conj LoadAt Edges))))as(Build & Prefix).
pose proof(Yj8o start s lower bs tx msg fence first L Fuel)as OldMeter.
assert(Meter:YdLM start s(lower+1)bs tx msg fence first(Ybap L s bs msg)).
{ intros x y j Past On Run Next Lx Ly;exact(OldMeter x y j Past On Run Next(proj1 Lx) (proj1 Ly)). }
pose proof(Yj7O start s(lower+1)bs tx msg fence first(Ybap L s bs msg)
(fun y H=>ex_intro _ owns(proj1(proj1(proj1(proj1(proj1 H))))))Meter(Build Step))as Other.
pose proof(Yj74 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower(Yob s bs msg)
M Own Room Empty Target Balance
Dispatch Other)as Ready.
assert(Reduce:(YdLQ start s(lower+1)bs tx msg fence first(Ybap L s bs msg) ->
YdLW start s(lower+1)bs tx msg fence first(Ybap L s bs msg)) ->
YdLC start s(lower+1)bs tx msg fence first(Ybap L s bs msg)).
{ intro Lift;exact(Yj8l start s(lower+1)bs tx msg fence first(Ybap L s bs msg)Meter(Lift Ready)). }
exact(Prefix Reduce).
Qed.

Lemma Yj8a(start s:state 64 F)lower:
Yc1z start lower ->code start=Yi ->reached QG.entry_call start driver s ->
Yho start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
(forall x,reached driver s Ycc x ->Ybt x log) ->
YZ s bs tx msg fence first owns ->YiM s msg owns ->
(YmQ(YcY s) ->Yob s bs msg(YcY s)) ->
(forall child,YD s child ->Ybf s child msg) ->
(forall ev,YD s ev ->Ybh s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YmD owns s ->
YzG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
Yj79 start s lower ->
Ya7h bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower.
Proof.
intros Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance(Fuel & Move & Step & Finish & Dispatch).
pose proof(YeQV start s lower Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance(conj Fuel(conj Move Step)) (fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>
Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(YlB _ _ _ _ O)))as Heads.
split.
- intros a b A Done E Time Origin Live ep Ep Kind Arm Ge.
split;[|exact(Finish a b A Done E Time Origin Live ep Ep Kind Arm Ge)].
destruct Origin as(pre & Past & On & Cut & Same & History).
destruct(Heads pre History On Cut)as((Bank & Keys) & _).
exists pre;exact(conj Past(conj On(conj Cut(conj Same(conj Bank
(YadN bs tx msg fence first pre Keys)))))).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live.
pose proof(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live)as Write.
split;[intro I;exact(Write I owns(or_introl eq_refl) (fun _ _ X=>X))|intro Reader].
destruct Origin as(pre & Past & On & Cut & Same & History).
split;[exists pre;exact(conj Past(conj On(conj Cut(conj Same(proj1(proj1(Heads pre History On Cut)))))))|].
assert(Span:List.In(w2n op)Yaa5 ->
YdU a /\forall ev,YD a ev ->YJA(memory a)ev=true).
{ intro Range;exact(YFs start a pre Code(Yn _ _ _ _ _ _ At A)Same
(Fuel pre Past On Cut History a op Same A Fetch(or_introl Range))). }
split;intro Byte;assert(Range:List.In(w2n op)Yaa5)by(unfold Yaa5;cbn[List.In];intuition congruence).
+ exact(proj1(Span Range)).
+ exact(proj2(Span Range)).
Qed.
End Driver.
End QjU.

Module Qxr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qfm Qho QjJ QdA Qas Qcj QdI Qan QaK Qbj QaE QbQ Qqr QaD Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qac Qag Qv0 QwT Qp8 QnF QjU Qlc QiS Quk Qnh Qs3 Qw5 Qvw QkL Qlr Qlv QcU QcY QaR QN Qih QG Qbh Qaz QcC.
Import QtY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.



End Driver.
End Qxr.

Module QaKm.
Import QaMs QmW QzK QaGC.
Import Qkc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfm Qku Q8w Qas Qgw Qk7 Qia Qfq QeJ QaK Qdi Qa1 Qbj Qca Qak Qcc QaE Qaj Qc6 QaD QbE Qa5 QQ QaQ QbS Qcy Qab Qkv Qxg Qai QaH QcO Qzr Qsl Qq5 Qe6 Qfg Qeo QjQ Qor QJ Qac Qag Qv0 Q3O Qs3 QV4 QqV Qmz QGU Qi0 QB7 QcY Qaa QN QpU QG Qay Qbh.
Import QiS.
Import QtY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qje QAr.
Local Opaque evaluate Yi guestAst.
Theorem Ycwv input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->
setter_tables_from start(cut+1) ->Yh6 start cut ->
Yig start(cut+1) ->
cut+1<=clock head ->
(YmQ(YcY head) ->YHx head ->
forall ev rec tail,YaK(YcY head)ev rec tail ->
Yfm bs pl rows n bo arr tx log buf msg fence first(YcY head) ((ev,rec)::tail)) ->
YqW start bs pl rows n bo arr tx log buf msg fence first(YcY head).
Proof.
intros D start At U P Ready Auth Prologue Low Head.
pose proof(Yd14 input ctxt s0 k cut head D U P Ready Auth Prologue At Low)as Seed.
pose proof Prologue as Transfers.
pose proof(proj1(Yn2 start cut(cut+1)ltac:(lia)Auth))as Rows.
pose proof(YIE input ctxt s0 k(cut+1)D(YiU _ _ Ready)Rows Transfers U P head ltac:(lia)At)as Root.
pose proof(YaRi input ctxt s0 k cut D U P(proj2 Auth))as Fields.
pose proof(YbLX input ctxt s0 k cut D U P
(Ya8G input ctxt s0 k cut D U P Ready
(Yatk input ctxt s0 k cut _(fun ev a H=>or_introl H)D Fields))
(YiU _ _ Ready)Rows Transfers head At Low)as RootPlace.
exact(YeRC input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first
D At U P ltac:(lia)Root RootPlace Seed Head).
Qed.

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
Import ListNotations.
Import QaA Qfm QcH QjB Qh0 Qf3 Qas QuV QbN5 QaD QaQ Qcy Qai Qaoq Qe6 Qfg Qeo QjQ QJ Qv0 QgK QcbZ Qs3 Qje Qi0 Qcws QaG QaaO Qaq Qar QG Qad QcX.
Import Qavm Qiv.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import Qw5 QAr.
Local Opaque evaluate guestAst.
Theorem YlnB input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->
setter_tables_from start(cut+1) ->Yh6 start cut ->
Yig start(cut+1) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->
Y8v start head(cut+1)bs tx msg fence first Live ->
Yah3 start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live ->
YaxM start head(cut+1)bs tx msg fence first Live pl rows n bo arr log buf /\
YaQN start head(cut+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Before After Initial Packets Steps.
refine(Yc2O input ctxt s0 k head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live D At Before After _ Packets Steps).
intro Time;refine(Ycwv input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first D At U P Ready Auth Prologue Time _).
intros Root Fields ev rec tail Chain.
destruct(Initial Time)as[(address & ws & item & Active & Seed & W & Low & Place)|[
(old & ws & item & kb & hp & oldTx & oldMsg & address & Cache & H & Early & Prefix & Place & Gaps & Journal & State)|[(ws & kb & X & Bundle)|Chains]]].
- exact(YllW(YcY head)bs pl rows n bo arr tx log buf msg fence first address ws item _ Active Seed W Low Place Before).
- exact(YllY old head bs pl rows n bo arr tx log buf msg fence first ws item kb hp oldTx oldMsg address
Root Fields Cache H Early Prefix Place Gaps Journal ltac:(lia)State ev rec tail Chain).
- exact(YczL head bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Root Fields Bundle ev rec tail Chain).
- exact(Chains ev rec tail Chain).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjM Qfm Qj2 QjJ Qas Qau Qgw Qia Qfq QeJ Qan QaK QZ Qdi Qa1 Qbj Qca Qf7 Qak Qcc QaE QbQ Qaj Qc6 QaD Qj8 QbE Qa5 QQ QaQ QbS Qab Qkv Qai QcL QaH QcO Qsl Qe6 Qfg Qeo QjQ QJ Qac Qag Qv0 QA1 QcL6 QaGh Q3O Qs3 QV4 QqV Qmz Qje Qw5 Qi0 QcL7 QcL8 QeX QjA Qaa QaR QN QG Qay Qbh QnQ Qaw.
Import QiS.
Import QB7 QoU.
Import QcH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.

Import Qacv QAr.
Local Opaque evaluate Yi guestAst.
Theorem YlnD input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->
setter_tables_from start(cut+1) ->Yh6 start cut ->
Yig start(cut+1) ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->
Y8v start head(cut+1)bs tx msg fence first Live ->
YdZT start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live ->
YaxM start head(cut+1)bs tx msg fence first Live pl rows n bo arr log buf /\
YaQN start head(cut+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Front Before After Initial Packets Steps.
exact(YlnB input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first Live
D At U P Ready Auth Prologue Before After Initial Packets
(Yb3D input ctxt s0 k head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live
D At U P Front Before After Steps)).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfm Qj2 Qho Qas Qan QaK Qdi Qa1 Qbj Qca Qak QaE QbQ Qaj QaN Qc6 QaD QbE Qa5 QQ QaQ Qcy Qab Qai QaH QcO Qe6 Qfg Qeo QjQ Qor QJ Qac Qv0 Qp8 QiS Qs3 QV4 Qje Qw5 Qacv Qcx QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.

Import Qvw QAr.
Local Opaque evaluate Yi guestAst.
Theorem YhcM input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->
setter_tables_from start(cut+1) ->Yh6 start cut ->
Yig start(cut+1) ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->
YjL head cut Live ->Y8v start head(cut+1)bs tx msg fence first Live ->Yblo head(cut+1+1)Live ->
Ydbp start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live ->
YaxM start head(cut+1)bs tx msg fence first Live pl rows n bo arr log buf /\
YaQN start head(cut+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Front Before After Initial Fuel Packets Buff Steps.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
exact(YlnD input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first Live
D At U P Ready Auth Prologue Front Before After Initial Packets
(YcyG start head cut bs pl rows n bo arr tx log buf msg fence first Live M Fuel Buff Steps)).
Qed.
Theorem YlnC input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->
setter_tables_from start(cut+1) ->Yh6 start cut ->
Yig start(cut+1) ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->
YjL head cut Live ->
(forall high,cut<=high ->
(YaxM start head(high+1+1)bs tx msg fence first Live pl rows n bo arr log buf /\
YaQN start head(high+1+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live) ->
Y8v start head(high+1)bs tx msg fence first Live /\
Yblo head(high+1+1)Live /\
Ydbp start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live) ->
YaxM start head(cut+1)bs tx msg fence first Live pl rows n bo arr log buf /\
YaQN start head(cut+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Front Before After Initial Fuel Rule.
enough(All:forall(budget:nat)high,cut<=high ->clock head<high+1+N.of_nat budget ->
YC QG.entry_call start(high+1) ->
YB QG.entry_call start(high+1) ->
YaxM start head(high+1)bs tx msg fence first Live pl rows n bo arr log buf /\
YaQN start head(high+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live)
by exact(All(N.to_nat(clock head))cut ltac:(lia)ltac:(lia)U P).
induction budget as[|budget IH];intros high H Size Uh Ph.
- split.
+ intros x y j Past On Run Next Lx Hx Ly Low.
pose proof(YaH _ _ _ _(Ycf head x Past))as Le.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T;lia.
+ intros x Past On Time.
pose proof(YaH _ _ _ _(Ycf head x Past));lia.
- destruct(YcH _ _ _ Uh Ph)as(Up & Sp).
destruct(Rule high H(IH(high+1)ltac:(lia)ltac:(lia)Up Sp))as(Packets & Buff & Steps).
refine(YhcM input ctxt s0 k head high bs pl rows n bo arr tx log buf msg fence first Live
D At Uh Ph(setter_tables_up _(cut+1) (high+1)ltac:(lia)Ready)_(Y2t _(cut+1)(high+1)ltac:(lia)Prologue)Front Before After _ _ Packets Buff Steps).
+ exact(Yn2 start cut high H Auth).
+ intro Time;exact(Initial ltac:(lia)).
+ intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qfm Qho QjJ QdA Qas Qcj QdI Qan QaK Qbj QaE QbQ Qqr QaD Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QjQ QJ Qac Qag Qv0 QwT Qp8 QnF QjU Qlc QiS Quk Qnh Qs3 Qw5 Qvw QkL Qlr Qlv QcU QcY QaR QN Qih QG Qbh Qaz QcC.
Import QtY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qxr QAr.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.
Lemma YgCM(start s:state 64 HostMemory.HostMemory)lower:
(forall high,lower<=high ->Yc1z start(high+1)) ->code start=Yi ->reached QG.entry_call start driver s ->
Yho start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
(forall x,reached driver s Ycc x ->Ybt x log) ->
YZ s bs tx msg fence first owns ->YiM s msg owns ->
(YmQ(YcY s) ->Yob s bs msg(YcY s)) ->
(forall child,YD s child ->Ybf s child msg) ->
(forall ev,YD s ev ->Ybh s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YmD owns s ->
YzG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
YjL s lower L ->
YaJO start s(lower+1)bs tx msg fence first(payment_history L s) ->
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->YGH(w2n op) ->~(w2n op=71 /\YmD owns a) ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\(Ybh a ev 16=0 ->w2n op=71)) ->
Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Ydx L s a(lower+1) ->L a ->
(List.In(w2n op)Yfi ->Y6b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
forall input ctxt s0 k,evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->Yh6 start lower ->
Yig start(lower+1) ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(lower+1<=clock s ->storage_entry s bs pl rows n bo arr tx log buf msg fence first) ->
(forall high,lower<=high ->
(YaxM start s(high+1+1)bs tx msg fence first L pl rows n bo arr log buf /\
YaQN start s(high+1+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L) ->
(forall x,live_history L s x ->Yal Yap x=true ->high+1+1<=clock x ->
YgT start s bs pl rows n bo arr tx log buf msg fence first L x) ->
Yakw s(lower+1)bs tx msg fence first L ->
Ydbp start s(high+1)bs pl rows n bo arr tx log buf msg fence first L) ->
YaxM start s(lower+1)bs tx msg fence first L pl rows n bo arr log buf /\
YaQN start s(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L.
Proof.
intros Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Fuel Step Dispatch input ctxt s0 k D Eq U P Ready Auth Prologue Front Before After Entry Rule.
subst start.
refine(YlnC input ctxt s0 k s lower bs pl rows n bo arr tx log buf msg fence first L
D At U P Ready Auth Prologue Front Before After Entry Fuel _).
intros high H Pair.
assert(Heads:forall x,live_history L s x ->Yal Yap x=true ->high+1+1<=clock x ->
YgT(set_clock k s0)s bs pl rows n bo arr tx log buf msg fence first L x).
{ refine(YeQV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(set_clock k s0)s(high+1) (Seed high H)Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target _(conj _(conj Pair _))_).
- intros a u op A Fetch Byte T Run Time;exact(Balance a u op A Fetch Byte T Run ltac:(lia)).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros x y j Past On Run Next Lx Ly Time;exact(Step x y j Past On Run Next Lx Ly ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(pre & Past & On & Cut & Same & Hist)Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow EndTime.
assert(Earlier:lower+1+1<=clock pre)by lia.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)
(ex_intro _ pre(conj Past(conj On(conj Earlier(conj Same Hist)))))Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow ltac:(lia)). }
split;[intros x Hist On Time;exact(proj1(proj2(Heads x Hist On Time)))|].
split;[|exact(Rule high H Pair Heads(YaX1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(set_clock k s0)s lower Code At Empty M Own Room Target Balance Fuel Dispatch))].
intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev Active.
destruct(proj1(proj1(Heads x Hist On Time)))as(e & r & tail & root & stack & Exec & _ & _ & _ & _ & Buf & _).
change(Yab(Yl a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold YD in E,Active.
rewrite(f_equal(@globals 64 _)Same:globals a=globals x),E in Active;injection Active as <-;exact Buf.
Qed.
End Driver.
End QaKm.

Module QFc.
Import Qof Qv1 QdM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qig Q3j QPb QvN QaEJ QPW QaGY Qas QT Qah QU QabB QeO QaK Qgx QaD QaV Qaof QQ Qbp QaH QcO Qcf QJ Qac Qag Qiv Qw4 Qni QiU QmP QN Qay QBl Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).
Lemma YeEb(s u:S)op bs pl rows n bo arr tx log buf msg fence first ws kb X:
let Q:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
mapped s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s Yan=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) ->
(forall h t r,reached Yz s(Yh(Yaz op))h ->
Yl h=Yl s ->evaluate(Yh(Yaz op),h)=(r,t) ->
Yaf r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->(Q t /\QdM.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t)) ->
Q u /\QdM.account_snapshot s u bs tx.
Proof.
intros Q M Before After K Fetch Call Step.
split.
{ refine(Yjpn cacheTag s u op bs pl rows n bo arr tx log buf msg fence first ws kb X M Before After K Fetch Call _).
intros h t r At Eq Run Flow End.
destruct(Step h t r At Eq Run Flow End)as((P & _) & Err);exact(conj P Err). }
destruct(YaQ YI Yz s)as(j & W).
pose proof(Yis _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(YgY s u _ j(proj1 M)Fetch Call W)as(z & jj & J & [(rv & Run & -> & _)|(exn & hh & Run & Handler & HH & _)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yaz op))h /\
Yl h=Yl s /\evaluate(Yh(Yaz op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yajb _ s _ z op rv C Cen Hop DL Run)|exact(YaiW _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h & t & v & At & En & Hr & Fin).
exact(YdM s t(set_locals(locals s)z)bs tx Fin
(proj2(proj1(Step h t _ At En Hr I(fun _ _=>Fin))))).
- assert(Body:exists h t,reached Yz s(Yh(Yaz op))h /\
Yl h=Yl s /\evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yaja _ s _ z op exn C Cen Hop DL Run)|exact(YaiV _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as((Layout & Snap) & Stack).
destruct(Stack exn eq_refl)as(ev & rec & Fr & Lo & Gap & St).
pose proof(YP _(YaY s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught u exn(proj1 Mz)eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(YhF t entry ev rec(f_equal(@Yx _)Fin)St)as(Ev & Cur & Empty & _).
destruct(YsT entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
refine(YdM s last u bs tx End _).
refine(Ycb s entry last bs tx(YdM s t entry bs tx Fin Snap)_).
exact(YZ0 cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X entry last
(pinned_frame cacheTag t entry bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin Layout)
D B(fun a Bound=>Words a ltac:(lia))).
Qed.
End TrackCache.
End QFc.

Module QbHC.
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
Import QaA QaWZ Qas QY QT QU Qp7 QZ QaD QQ Qab QJ QaqX Qa7j QdM QaJQ Qie Qbf QaG QN Qaq QG Qaz QaO Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma region_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp reg len:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
YR bs pl rows n bo arr tx log builder fence first reg len ->
w2n bs+80<=w2n reg ->w2n reg+len<=w2n tx ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n reg \/w2n reg+len<=w2n a) ->memory t a=memory s a) ->
QdM.account_snapshot s t bs tx.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & W & Group & _)
H D B Own Before After Keep.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
refine(Y1i s t bs tx hp old D B Bl _ _).
- intros i J;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r Old.
assert(I:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
split;[exact(proj1(proj1 Group r I))|].
intros b size x Seg Cell.
destruct(proj1(proj1 Group r I))as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b size Seg)as(_ & _ & End).
pose proof(proj2(proj1 Group r I)reg len b size Own Seg)as Apart.
unfold YA in Cell;unfold YS in Apart;apply Keep;lia.
Qed.

Theorem YlCk {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:
mapped start ->Ybs s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yj s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->
((exists value,Ya s(strlit "value")value /\reached QG.entry_call start(Yh guestFn_jset)s /\
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(Yh guestFn_jdel)s /\
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->
Yak t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
QdM.account_snapshot s t bs tx.
Proof.
intros Ms(prior & (rn & N & _ & D & _ & R & O & _) & _)Before After Slot T K Cases Post.
set(owns:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Own:owns log YH)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value & V & At & Run)|(At & Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YCk QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
destruct(Ya0W s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
refine(Ycb s en t bs tx
(region_snapshot s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp log YH R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(YdM en fin t bs tx Ft _).
refine(YbAu en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(Build_record_table 64 52 56 8)tab rv Pen
ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ Ms AtE)Te _).
left;exists(YE bs),value;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YaDN QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
+ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(region_snapshot s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp log YH R H Dom Byte Own Before After _).
intros a _ _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
+ destruct(Ya0W s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
refine(Ycb s en t bs tx
(region_snapshot s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp log YH R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(YdM en fin t bs tx Ft _).
refine(YbAu en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(Build_record_table 64 52 56 8)tab rv Pen
ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ Ms AtE)Te _).
now right.
Qed.
End QbHC.

Module QclR.
Import QxD.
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
Import Qf8 QbL Qbe QaB QCE QaGd Qa6V QaQ8 QbC5 QdP Qas QT QU Qro Qdl QGT Qqa Qt5 Qp7 QlZ Qij QaD QQ Qa6 Qbc Qat Qab QDh Qh7 Qaf Qao Qbwu QJ QfY QbHC QdM Qaa QaG QN Qa3 QG Qaz Qby QDy Qad Qav Qaeo Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import ListNotations.


Import list.
Import alist.




Lemma Ygfw {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let buf:=YE bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
YdA s t(w2n buf)52 ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
QdM.account_snapshot s t bs tx.
Proof.
intros buf Low High G D B W RM.
pose proof RM as(hp & old & fresh & warm & H & _).
refine(region_snapshot s t bs pl rows n bo arr tx log builder msg fence first hp buf 64 RM H D B _ Low High _).
- left;apply active_key_region.
- intros a End Away;apply W;lia.
Qed.
Theorem YhjX {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:
let args:=Yaib::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya u(strlit "k")(YE bs) ->
Ybs u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->QdM.account_snapshot u t bs tx.
Proof.
intros args site builder M At Kind Before After Key Rows Run Post.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(YbI _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y0O _ _ _ _ _ Call))). }
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
destruct(YaB0 u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(Ybl6 u f Yaib rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(YcK u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(Ycb u en _ bs tx(YdM u u en bs tx eq_refl(Yja u bs tx))_).
refine(YdM en z(empty_locals(set_locals(locals u)z))bs tx eq_refl _).
refine(YlCk start en z bs pl rows n bo arr tx log buf msg fence first
floor kbuf address lo L tab v M Inp Before After Slot T K _(Ycd(empty_locals(set_locals(locals u)z))z _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)).
assert(Here:YJ site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qh7.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yawp)as ->.
destruct(YaYE false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yawn)as ->.
right;exact(conj Visit Body).
Qed.
Theorem YlCx {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:
let builder:=BuilderKeyBuffer buf in
let P:=fun s=>Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start Yzj e ->
Yah bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
evaluate(Yzj,e)=(Some(panSem.Return ret),t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->QdM.account_snapshot e t bs tx.
Proof.
intros builder P M0 At(Early & _)KeyGap After Sk So Rows Run Post.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & R & _) & _).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & Al & Hi & _ & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n(YE bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite YD0 in Hi;lia).
cbn[Yzj Yh guestFn_set_transient_storage body]in Run.
destruct(YvS Yzj e e t _ _ _ _ _ ret(lr0 _ _)Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qij.lookup_body e _ _ _ _ _ _ _ _ C En1 YatL)as ->.
destruct(Yjn(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1 & W1).
pose proof(YD8(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(YvS _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(YcV _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(YbP 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & B2 & _).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YDo e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
pose proof(Ygfw e x2 bs pl rows n bo arr tx log builder msg fence first Early ltac:(lia)
(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W R)as Pair2.
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with |-QdM.account_snapshot _ ?last _ _=>
pose proof(Ycd last t2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)as Tables2;
refine(YdM e t2 last bs tx eq_refl _)end.
destruct(YaLE _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- refine(Ycb e x2 t2 bs tx Pair2 _).
exact(YhjX start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After K2 R2 Ey Tables2).
- pose proof(YcV _ _ _ _ C Ln)as C2.
destruct(YvS _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(YdY _ _ _ _ _ _ _ _ Yet D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(YdK(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(YaB(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(Y6N _ _ _ _ E5)as(Names & G5 & _ & Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite Yni in D.
injection D as <-;injection E as <-;apply YaaM;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yaa h(n2w 32)));lia. }
set(stop:=Yaa h(n2w 32))in *.
assert(G:globals x5=globals x2 |+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4 & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:P x5).
{ refine(Yv0 x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+ unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ unfold Yo;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold stop,Yaa;apply aligned_align.
+ lia.
+ apply RestG;discriminate.
+ apply RestG;discriminate.
+ exact(eq_trans D5 D4').
+ exact(eq_trans B5 B4).
+ exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
lazymatch goal with |-QdM.account_snapshot _ ?last _ _=>
pose proof(Ycd last t4 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables2)as Tables4;
refine(YdM e t4 last bs tx eq_refl _)end.
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
refine(Ycb e x2 t4 bs tx Pair2 _).
refine(Ycb x2 x5 t4 bs tx _ _).
+ pose proof R2 as(_ & (_ & _ & _ & _ & _ & RM2 & _) & _).
pose proof R5 as(_ & (_ & _ & _ & _ & _ & RM5 & _) & _).
refine(region_snapshot x2 x5 bs pl rows n bo arr tx log builder msg fence first h log YH RM2 _(eq_trans D5 D4') (eq_trans B5 B4)ltac:(left;left;right;right;right;left;right;split;reflexivity)Before After(fun a E _=>Keep a E)).
unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ exact(YhjX start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After K5 R5 Rest Tables4).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QclR.

Module QdGC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA Qh9 Qd6 Qbe Qa9B Qxu QPb QaVh QCE Qaqw Qbww QaGx Qa9C QaWQ Qas QY QT Qa2 Qy3 Qp7 QZ Qap Qij QaD QaV Qnf QQ Qa6 QEi QeV Qab Qd7 Qh7 Qcf QJ Qag QTD QclR QbHC QdM Qis QaS5 Qaa QN Qaq QtW Qa3 QG QBl Qaz Qby Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YlDP {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r:
let builder:=BuilderKeyBuffer buf in
let Q:=fun x=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
(forall tab,Yj h tx 64=Word tab ->w2n log+YH<=w2n tab) ->
Ya0 h ev rec ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
Q t /\QdM.account_snapshot h t bs tx /\(forall a,YabS bs pl rows n bo arr tx log builder fence first kb a ->memory t a=memory h a) /\Ya0 t ev rec.
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_ & (_ & _ & _ & (hp0 & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _ &
(hp & _ & _ & _ & _ & _ & Max & _ & TxEnd & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
assert(Adr:YA tx 72(tx+n2w 64)%w)by(unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,YabS bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)
by(intros a(_ & _ & _ & b & len & Rg & Cell);pose proof(Bnd b len Rg);unfold YA in Cell;change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
set(P:=fun x=>Q x /\QdM.account_snapshot h x bs tx /\(forall a,YabS bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\Ya0 x ev rec).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx & PairX & Slot & Current).
split;[|split].
2:{ pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(top & _ & _ & _ & Ptr & _).
refine(Ycb h x y bs tx PairX
(region_snapshot x y bs pl rows n bo arr tx log builder msg fence first top log YH RM Ptr D B
ltac:(left;left;right;right;right;left;right;split;reflexivity)Before After _)).
intros a _ _;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(YhF x y ev rec E Current)]. }
refine(Yx7 x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
refine(YZa(Yh guestFn_op_tstore)h P Move YJD _ M tstore_checked r t
(conj Rows(conj(Yja h bs tx)(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold YJD in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply YsG;intros x b ls rt o z At(Rx & PairX & Slot & Current)En Body Flow.
destruct(YCm _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|split].
2:{ pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(top & _ & _ & _ & Ptr & _ & MaxX & _).
refine(Ycb h x z bs tx PairX
(region_snapshot x z bs pl rows n bo arr tx log builder msg fence first top log YH RM Ptr D B
ltac:(left;left;right;right;right;left;right;split;reflexivity)Before After _)).
intros a End _;apply LowW;exact(N.le_trans _ _ _ End MaxX). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|exact StackZ]. }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Ptr & A & Lim & _) & _) & _).
refine(Yv0 x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+ constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybw key 7 f((proj1(forallb_forall _ _))Check f(YAd f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs & A & Lk & _)Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbP 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx & PairX & Slot & Current)En Body Flow.
destruct(Ywn guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[exact(Yaae x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+ pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(top & _ & _ & _ & Ptr & _).
refine(Ycb h x z bs tx PairX
(Yaf9 x z bs pl rows n bo arr tx log builder msg fence first(YR bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)D B _)).
intros hi a _ L0 _ _ _;apply Words;right;lia.
+ split.
* intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
* apply(Ybl7 x z ev rec Fr Current);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx & PairX & Slot & Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YaEO h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & G).
pose proof(YcV _ _ _ _(proj1 M)At)as C.
pose proof(Ybl7 x z ev rec Fr Current(YaeK x z args b ls rt o C En Body)
(YaeM h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:Yeu(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(QtW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YayD)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ At))as Hit.
destruct(YbAo start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(Qh7.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(YbaE bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So
(YcK x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz & PairEn & Keep).
split;[exact Rz|split].
+ pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
refine(Ycb h x z bs tx PairX _).
refine(Ycb x en z bs tx(YdM x x en bs tx eq_refl(Yja x bs tx))_).
exact(YlCx start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(Qh7.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk)So
(YcK x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body RMz).
+ split;[|exact End].
intros i Hi;pose proof Hi as(_ & KeyAway & Away & b0 & len & Rg & Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End QdGC.

Module QcwA.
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
Import QaA QaJW QaFG QaGY QCE Qas QY QlJ QFB Qy3 QEK Qp7 QaK Qap QuH QGB QaD QQ Qab Qcf QJ QfY Qag QTD QA1 QdGC QdM QaG QN QG QaO QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition dispatch_snapshot {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(y:state 64 F):=
Yak y bs pl rows n bo arr tx log builder msg fence first /\
QdM.account_snapshot s y bs tx.

Lemma YdsA {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let Q:=dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first in
forall x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y.
Proof.
intros Q;intros x y[F0|(_ & D0 & B0 & Keys & _)]Mem(RM & Snap).
- split;[exact(Ycd x y _ _ _ _ _ _ _ _ _ _ _ _ F0 RM)|exact(YdM s x y bs tx F0 Snap)].
- split.
+ exact(proj1(YcvA bs pl rows n bo arr tx log builder msg fence first x x y
(conj RM(YaoB x x bs tx msg eq_refl))D0 B0(fun key J=>Keys key(in_or_app _ _ _(or_introl J)))Mem)).
+ refine(Ycb s x y bs tx Snap
(Y3D x y bs pl rows n bo arr tx log builder msg fence first
(YR bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)D0 B0 _)).
intros a _ End _ _;exact(Mem a End).
Qed.

Theorem YlDF input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first floor kbuf address lo items:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz s ->
w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya0 s ev rec ->
Yau s ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->
QdM.account_snapshot s t bs tx.
Proof.
intros builder D start M Site After Fr Gap Lim Live Links Rows Fetch Run.
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YH<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hi).
rewrite Bs in B;injection B as <-.
destruct(Ylm input ctxt s0 k s _ _ D Site(reached_root _ _))as(b & B & K0).
rewrite Bs in B;injection B as <-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(Yzs input ctxt s0 k s bs tx log D M Site Bs Ts Journal BT)as KeyGap.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(Q:=dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first).
pose proof(YdsA s bs pl rows n bo arr tx log builder msg fence first)as Keep.
assert(Result:Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Q t /\Ya0 t ev rec).
2:{ exact(proj2(proj1(proj2 Result))). }
refine(Y6d Q Keep QG.entry_call start s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9)Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(YcK s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(YR5 h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YR7 h bs pl rows n bo arr tx log builder msg fence first ev kb
(YR6 h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YhF s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YH<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
destruct(YlDP start h y bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo items ev rec kb r
M Hit Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Key)Lo ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)
as(Ry & Snap & Same & St).
split;[exact Ry|split;[|exact St]].
pose proof Ry as(_ & (_ & _ & _ & _ & _ & RB & _) & _).
exact(conj RB(Ycb s h y bs tx(YdM s s h bs tx Eq(Yja s bs tx))Snap)).
Qed.
End QcwA.

Module Qajh.
Import Qa7j QdM QfY QaG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qnr QaB QjY QlV QJf QjB Qasz Qas QY QT QU QcK QZ Qap QQ Qgr QbS Qbq Qac QbA Qbs QnA QN Qar QaO QcZ Qhz Qad Qcd Q7j Qae.
Import Q4W.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import alignment.
Theorem YfhP {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first r addr ret:
YG ev ->Yak s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Word(Yv r) ->Yj s msg 152=Word(Yv r) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->QdM.account_snapshot s t bs tx.
Proof.
intros Fr C M Ev S168 S152 Addr Run.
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
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
refine(YdM s fin t bs tx FrT _).
refine(Ycb s en fin bs tx(YdM s s en bs tx eq_refl(Yja s bs tx))_).
refine(YdHN en fin bs pl rows n bo arr tx log builder msg fence first true
(Build_record_table 152 20 24 4) (Yv r)rv
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl C) (or_introl eq_refl)S152 M eq_refl _).
left;exists addr,(n2w 1);exact(conj eq_refl(conj eq_refl SetCall)).
Qed.

Theorem YlJG {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first r addr c ret:
YG ev ->Yak s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Word(Yv r) ->Yj s msg 152=Word(Yv r) ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->
evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->QdM.account_snapshot s t bs tx.
Proof.
intros Fr C M Ev S168 S152 Addr Cw Run.
change(evaluate(panLang.Seq(panLang.If YId YXa panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaB(panLang.If YId YXa panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
refine(YdM s u t bs tx EndFrame _).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YId eval]in Guard;unfold Ya in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(YcW s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
refine(YdM s fin u bs tx Inner _).
refine(Ycb s en fin bs tx(YdM s s en bs tx eq_refl(Yja s bs tx))_).
exact(YfhP en fin ev bs pl rows n bo arr tx log builder msg fence first r addr rv Fr
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl C)M Ev S168 S152 eq_refl WCall).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact(Yja s bs tx).
Qed.

Lemma Ygkz {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck:
mapped s ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YK3 ck,s)=(None,t) ->QdM.account_snapshot s t bs tx.
Proof.
intros M(N & Ix & LF & LH)Addr Cw E.
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(Yxf s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj s ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj s msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
destruct(YcW s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,Cw;rewrite Addr,Cw in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
refine(YdM s z t bs tx Ft _).
refine(Ycb s en z bs tx(YdM s s en bs tx eq_refl(Yja s bs tx))_).
exact(YlJG en z ev bs pl rows n bo arr tx log builder msg fence first a(ev+n2w 240)%w c rv Fr
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152 eq_refl eq_refl Body).
Qed.
End Qajh.

Module QcMd.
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
Import Qi7 Q8h Qig QlV QcH QjB Qh0 QvN Q9t Qcp Qas QT Qah QU QSM Qan QaK QTN Qaj QQ QbZ Qsk Qn5 Qv3 Q0P QOR QTy Qab Qai QlC Qaf QJ Qcn QfY Qnu Qaa Qbf QaG QaR QKO QN Qaq QG Qad Qbo Qvr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Lemma Yiw9(base:word 64)input ctxt initial k sys s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)(s0:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->
reached QG.entry_call start Yz sys ->
reached Yz sys(Yh guestFn_get_account)s ->
Yba start base ->owns base 40 ->
w2n YF<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
YFA(Yh guestFn_get_account)s
(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first /\YZ u bs tx msg fence first owns /\frozen owns base s0 u).
Proof.
intros D start Root U P Run Low Sys At Work Below Sponge P88 en last v AtW(Rm & Ro & Fz)Read.
destruct(Yde9 input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl & Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(Qaa.Yn _ _ _ _ _ _ Root AtW)as Visit.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(YafL input ctxt initial k sys after_block_read en D Sys
(Qaa.Yn _ _ _ _ _ _ At AtW))Nib)as NibNow.

pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof Ro as(h & os & fs & ws & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in Hh,H;rewrite H in Hh;injection Hh as <-.
pose proof(Bounds base 40 Below)as Fit.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k en last lower base hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
intros a T;rewrite(Keep a(proj1 T)(YaTD base en bs tx msg fence first owns hp a Ro H T));exact(Fz a T).
Qed.

Local Lemma tracked_account(base:word 64)input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>YZ u bs tx msg fence first owns in
reached QG.entry_call start root scope ->
reached root scope(Yh guestFn_get_account)s ->
RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n YF<=w2n bs ->
forall key,(account_key_phase true s tx key /\YeJ s bs key \/
YeR s tx 8 20 key /\YeR s bs 72 20 key) ->Ya s(strlit "addr")key ->
YFA root scope(fun u=>RM u /\RO u /\frozen owns base s u) ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\frozen owns base s t.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Mode Ka Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YKR input ctxt initial k root scope s t ret(fun u=>RM u /\RO u /\frozen owns base s u)D Root Visit(conj Tables(conj TablesO(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(A & B & C);exact(conj(Ycd u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(YgR u v bs tx msg fence first owns E B)(frozen_frame owns base s u v E C))).
- intros u(Live & _);destruct Live as(hp & old & fresh & warm & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A & B & C)Fr;split;[exact(YHi u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(YsX u v bs tx msg fence first owns hp next B Fr)|]].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(YaTD base u bs tx msg fence first owns hp a B(table_heap_before _ _ _ _ Fr)T));exact(C a T).
- intros en last v At Fr Ad(A & B & C)Opt.
destruct Mode as[(Kp & Kb)|(Kp & Kb)].
2:{ exact(resident_frozen root scope en last s base key v bs pl rows n bo arr tx log builder msg fence first owns
Ms At A B C BsR TxR MsgR(Ynf s en tx 8 20 key Fr Kp)
(Ynf s en bs 72 20 key Fr Kb)(Ad key Ka)Witness Opt). }
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(YhW s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(Ycho base root scope en last s key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.

Theorem Yeo0 input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start Yz sys ->
reached Yz sys(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yba start ws ->w2n YF<=w2n bs ->
forall key,(account_key_phase true s tx key /\YeJ s bs key \/
YeR s tx 8 20 key /\YeR s bs 72 20 key) ->Ya s(strlit "addr")key ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yb7 s ws bs ->Yb7 t ws bs /\
YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Mode Ka Prefix Placed.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys At)as Visit.
pose proof(YN _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YDR s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Yma ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
pose proof Prefix as((hp & H & Al & Lim & Low & C) & Gap & Buf & h & old & fresh & warm & Layout & _).
assert(RM:Yak s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
destruct(tracked_account ws input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Mode Ka
(Yiw9 ws input ctxt initial k sys s t ret lower bs pl rows n bo arr tx log builder msg fence first O s
D Visit U P Run Time Sys At Work WsR Sponge P88)Run)
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
split.
{ apply(YgX s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros a L U0;apply Keep;split;[lia|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold YA;change(w2n(n2w 88:word 64))with 88.
change sourceBase with 2701131776 in Low;lia. }
refine(YNO t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(Yarg s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)
as(next & N & Grow & _).
unfold Yo in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(Yh4 s t hp stop ws item C Grow _ Dom B _).
- exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_get_account,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(Ytb s hp item Ready b len Seg);lia.
Qed.
End QcMd.

Module QdGD.
Import QZj Qajh QdM QTD QaA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qd6 QjY QYm QavQ Q3j QaBY QPb QvN Q4W QaIs QCE QbOD Qasz Qas QeL QU Qke Qm7 Qau Qan Qp7 QaK QZ Qcw Qaj Qm4 QaD Qhk QaV Qbr Qp1 Qeg QQ QbZ QbS Qer Qab Qai Qcf QJ Qcn QeR Qac Qag QcMd Qaa QN QkW QG QBl Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem Yd7T input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b floor kbuf address lo items ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(if ext then strlit "code" else strlit "a")(YON ext)(Yv6 ext)[panLang.Var Local(strlit "addr")]T))))) ->
Yd9(effect_function YcE 3)T=true ->
(Yd9(effect_function YcE 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start main sys ->reached main sys fb h ->
Yba start ws ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
let C:=fun x=>Yn8 x ws item kb bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
(ext=true ->forall en z v aa ak,
reached main sys(Yz7 ext)en ->Y7 en ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yz7 ext,en)=(Some(panSem.Return v),z) ->
lower<=clock z ->Rows en ->C en ->(Ya0 z ev rec /\Rows z /\C z) /\QdM.account_snapshot en z bs tx) ->
Rows h ->C h ->(Ya0 t ev rec /\Rows t /\C t) /\(QdM.account_snapshot h t bs tx).
Proof.
intros D start main Shape Ct Ch Sys At Work Bh Sponge U P Run Good Low Before After C Rows Code Init Ch0.
set(Snap:=fun x=>QdM.account_snapshot h x bs tx).
assert(Advance:forall x y,Rows x ->Snap x ->memaddrs y=memaddrs x ->be y=be x ->
(forall q,w2n q+8<=scratchStart ->memory y q=memory x q) ->Snap y).
{ intros x y(_ & (_ & _ & _ & _ & _ & RM & _) & _)Prior Dom Byte W.
refine(Ycb h x y bs tx Prior
(Y3D x y bs pl rows n bo arr tx log builder msg fence first
(YR bs pl rows n bo arr tx log builder fence first)RM(fun _ _ Z=>Z)Dom Byte _)).
intros q _ End _ _;exact(W q End). }
assert(Op:forall x y,Rows x ->Snap x ->Yk5 x y ->Snap y).
{ intros x y R X(_ & D0 & B0 & W);exact(Advance x y R X D0 B0 W). }
pose proof(Yja h bs tx)as Start.
assert(Transport:forall x y,Yl y=Yl x ->
(Ya0 x ev rec /\Rows x /\C x) /\(Snap x) ->(Ya0 y ev rec /\Rows y /\C y) /\(Snap y)).
{ intros x y Eq((St & Rx & Cx) & Prev).
split;[|exact(YdM h x y bs tx Eq Prev)].
split;[exact(YhF x y ev rec(f_equal(@Yx _)Eq)St)|].
split;[exact(YcK x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rx)|].
exact(YrP x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Cx). }
assert(Operand:forall x y,Yk5 x y ->C x ->C y).
{ intros x y(G & Dom & Byte & Keep) (Placed & Cache).
split.
- apply(YgX x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
pose proof Cache as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q _ Bound;apply Keep;change(w2n Yy)with scratchStart in Max;lia.
- refine(Yxj ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dom Byte Keep Cache);
intros;now rewrite G. }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YaiL _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(DoneInv & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[split;[|exact(Op h t Init Start Done)];exact(conj(proj1(proj1(proj2(proj2 DoneInv))))(conj(Yx7 h t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Done Init)(Operand h t Done Ch0)))|apply(Transport l1 t F1)].
pose proof(Op h u1 Init Start Keep1)as Snap1.
pose proof(Yx7 h u1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep1 Init)as Rows1.
pose proof(Operand h u1 Keep1 Ch0)as C1.
destruct(YaFw _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(Transport l2 l1 F2).
pose proof(Op u1 u2 Rows1 Snap1 Keep2)as Snap2.
pose proof(Yx7 u1 u2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep2 Rows1)as Rows2.
pose proof(Operand u1 u2 Keep2 C1)as C2.
destruct(YauC _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(DoneInv & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[split;[|exact(Op u2 l2 Rows2 Snap2 Done)];exact(conj(proj1(proj1(proj2(proj2 DoneInv))))(conj(Yx7 u2 l2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Done Rows2)(Operand u2 l2 Done C2)))|apply(Transport l3 l2 F3)].
pose proof(Op u2 u3 Rows2 Snap2 Keep3)as Snap3.
pose proof(Yx7 u2 u3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep3 Rows2)as Rows3.
pose proof(Operand u2 u3 Keep3 C2)as C3cache.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ split.
2:{ destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
exact(Advance u3 l3 Rows3 Snap3 Dom Byte(proj2(proj2(Ysx chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf)))). }
split;[exact(proj1(Ysx chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf))|].
split;[|exact(Yasu ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf C3cache)].
exact(Yahz chg u3 l3 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Lf Before After Rows3). }
pose proof(Yahz chg u3 u4 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Logic.I Before After Rows3)as Rows4.
pose proof(Yasu ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I C3cache)as C4cache.
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Yqa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in *;rewrite(YeV _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(YSX u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxC u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya4 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YK2 start u4 lower(strlit "c")M0(Yad _ _ _ D)U P WarmSite ltac:(lia))as Arena.
assert(Snap4:Snap u4).
{ destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
exact(Advance u3 u4 Rows3 Snap3 Dom Byte(proj2(proj2(Ysx chg u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I)))). }
pose proof(Ycb h u4 u5 bs tx Snap4
(Ygkz u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")
M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5))as Snap5.
pose proof(YbJt u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")ws item kb
M4(conj N(conj I4(conj LF4(proj2 IS4))))C4cache A4 C4 E5)as C5.
destruct(YNL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
pose proof(YdiL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")floor kbuf address lo items M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before After Rows4)as Rows5.
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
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
apply(Transport last l3 Ft).
pose proof(Yi0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YfT h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(Yz7 ext)en).
{ eapply Yn;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(YcK u5 en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Rows5).
pose proof(YrP u5 en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C5)as Cen.
assert(Both:(Ya0 z ev rec /\Rows z /\C z) /\QdM.account_snapshot en z bs tx).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body ltac:(lia)RowsE Cen).
- pose proof(Yewb input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)Sponge
(proj1(proj2(proj2(proj2 Ben)))) (ev+n2w 240)%w(or_introl(or_intror(conj Hi Fit)))Kaddr)as Sz.
split;[|exact Sz].
assert(Key:YdQ en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(YfL en bs tx _(YdD u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
pose proof(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
split.
2:{ exact(Yeo0 input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Site U P Body ltac:(lia)Work Sponge _(or_introl(conj Kp Kb))Kaddr(proj2 Cen) (proj1 Cen)). }
exact(YavV input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)Sponge Before After _ Kp Kb Kaddr RowsE). }
destruct Both as(HZ & Sz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
pose proof(path_mapped _ _ _ _ Ms Next)as M6.
pose proof(YhF z u6 ev rec eq_refl(proj1 HZ))as St6.
split.
2:{
pose proof(Ycb h en z bs tx(YdM h u5 en bs tx eq_refl Snap5)Sz)as Pass.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom & _ & Byte & _).
refine(Advance u6 last _(YdM h z u6 bs tx eq_refl Pass)Dom Byte
(proj2(proj2(Ysx T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf)))).
exact(YcK z u6 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl(proj1(proj2 HZ))). }
split;[exact(proj1(Ysx T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf))|].
split.
2:{ exact(Yasu ws item kb bs pl rows n bo arr tx log builder msg fence first T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf
(YrP z u6 ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl(proj2(proj2 HZ)))). }
exact(Yahz T u6 last ev rec 3 r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Ct(path_mapped _ _ _ _ Ms Next)Fr
(YhF z u6 ev rec eq_refl(proj1 HZ))Tail Lf Before After
(YcK z u6 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl(proj1(proj2 HZ)))).
Qed.
End QdGD.

Module QdGE.
Import QfY QaT.
Import QTD QbnW QdM QaG QaA QaO Qao.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QdV Qbe QaB QcZs QPb QCE QaGd QT QU Qbd Qdl Qp7 Qbg QLH QaD QrT QQ QcQ Qat Qab QbD Qag Q1r QWI QN Qaz Qam Qae.
Open Scope N_scope.

Import extra.
Local Opaque evaluate Yi guestAst.


Theorem YiVN {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ret:
let buf:=YE bs in
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->YfC s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
QdM.account_snapshot s t bs tx.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
pose proof Prefix as(_ & (_ & _ & _ & _ & _ & (hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _) & _) & _).
assert(Interval:forall x y:state 64 F,
Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
memaddrs y=memaddrs x ->be y=be x ->
(forall p,w2n p+8<=w2n buf \/w2n buf+64<=w2n p ->memory y p=memory x p) ->
QdM.account_snapshot x y bs tx).
{ intros x y(_ & (_ & _ & _ & _ & _ & RM & _) & _)Dom Byte K.
refine(Y3D x y bs pl rows n bo arr tx log builder msg fence first
(YR bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)Dom Byte _).
intros p _ _ _ Safe;exact(K p(Safe Lo Hi)). }
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Interval s t Prefix D B(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Pre:Ybs en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
{ refine(Yx7 s en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After _ Prefix).
exact(conj Ge(conj De(conj Be(fun c _=>f_equal(fun m=>m c)(f_equal fst Before))))). }
assert(Ce:YfC en tx buf)by(apply(Yxr s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YPT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz & Around).
pose proof(YDo entry z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Lo Hi After Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around
(YcK en entry bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After eq_refl Pre))as Ck.
assert(Centry:YfC entry tx buf)by(exact(Yxr en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YaCc entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfC u tx buf)by(exact(Yxr z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(YfE2 u mid bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items buf Mu After(YcK z u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After eq_refl Ck)Cu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(Ycb s mid t bs tx _
(Interval mid t Imid D B(fun c _=>f_equal(fun m=>m c)(f_equal fst All)))).
pose proof Ck as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(Ycb s u mid bs tx _
(YccV u mid bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 40 52 56 8) "k" buf
(QfY.Ycd z u _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
ltac:(cbn;auto 8)Mu Key Write)).
refine(YdM s z u bs tx eq_refl _).
refine(Ycb s en z bs tx
(Interval s en Prefix De Be(fun c _=>f_equal(fun m=>m c)(f_equal fst Before)))_).
destruct(evaluate_invariants _ _ _ _ Make)as(Dom & _ & Byte & _).
refine(Interval en z Pre Dom Byte _).
intros p Gap;apply Around;lia.
Qed.
End QdGE.

Module Qakn.
Import QZj QdGE QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qwh QjY QaJf QaBY Qaw7 Q4W QcGP Qb9 QCE Qas QT QU Qape Qan Qp7 QaK Qaj QN1 QNr QaD Qhk QWe QrT QQ QbZ Qa6 Qab Qai QJ Qcn QeR QfY Qac QcMd QcLC Qiv Qaa QaG QN QG Qaz Qam.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem YgRP input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target ws row kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Ybs ex bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YfC ex tx(YE bs) ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
Yba start ws ->Yn8 ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->
Yn8 ef ws row kb bs pl rows n bo arr tx log builder msg fence first /\
Ybs ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\ QdM.account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr Mode Run Work Pc.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Visit)as At.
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
assert(Idxen:YbS en bs tx)by exact(YdD ex en _ _ eq_refl Idx).
assert(Key:YdQ en bs tx target).
{ destruct Mode as[H|(A & B)];[now left|right].
exact(conj(YJd true ex en tx target eq_refl A)(YCK ex en bs target eq_refl B)). }

destruct(YfL en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Get:reached Yz sys(Yh guestFn_get_account)en).
{ eapply Yn;[exact Visit|rewrite Sh;exact In]. }
pose proof(YrP ex en ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pc)as Cen.
pose proof(Yeo0 input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first
D Sys Get U P Body ltac:(lia)Work Sponge target(or_introl(conj Kp Kb))Kaddr(proj2 Cen)(proj1 Cen))as PlaceZ.
pose proof(YavV input ctxt s0 k en z v1 lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge Before After target Kp Kb Kaddr
(YcK ex en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Prefix))as CacheZ.
destruct(Yaar input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YiI ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfC u1 tx(YE bs))by exact(YiI z u1 _ _ eq_refl Cz).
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
assert(C2:YfC en2 tx(YE bs))by exact(YiI u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YN1 input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(get_code_rows en2 z2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items v2(YcK z en2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl CacheZ)
C2(proj1 Order)Gap After Me2 Sk Body2)as Cache2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
split.
{ pose proof(Yewd en2 z2 ws row kb bs pl rows n bo arr tx log builder msg fence first v2
(YrP z en2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl PlaceZ)
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Place2.
refine(YrP z2 ef ws row kb bs pl rows n bo arr tx log builder msg fence first _ Place2).
exact(eq_trans Ft1(eq_trans Ft2 Final)). }
split.
2:{
pose proof(Y7O input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge
RMen target(or_introl(conj Kp Kb))Kaddr)as Sacc.
pose proof(YiVN en2 z2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items v2(YcK z en2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl CacheZ)
C2(proj1 Order)Gap After Me2 Sk Body2)as Scode.
refine(Ycb ex en ef bs tx
(YdM ex ex en bs tx eq_refl(Yja ex bs tx))_).
refine(Ycb en en2 ef bs tx(YdM en z en2 bs tx eq_refl Sacc)_).
exact(YdM en2 z2 ef bs tx(eq_trans Ft1(eq_trans Ft2 Final))Scode). }
apply(YcK last1 ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft1).
apply(YcK last2 last1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft2).
exact(YcK u2 last2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Final(YcK z2 u2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Cache2)).
Qed.

Lemma YeeY input ctxt s0 k lower sys ex ef v bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yba start ws ->
YN4 ex bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
Yds cacheTag ex bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yb1 ex ef bs tx msg fence first /\
Yds cacheTag ef bs pl rows n bo arr tx log buf msg fence first ws kb X /\account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time Gap After Work(key & Floor & Order & (RM & Cache & Idx) & Addr & Lookup)Run
(RT & item & address & inner & Pc & Gaps & Loc & High & Rows & Sep).
assert(Keep:Yb1 ex ef bs tx msg fence first).
{ intros own R;exact(proj1(YeXx X input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first key
D(Yn _ _ _ _ _ _ Sys Visit)U P Time Floor RM Cache Idx Order Addr Lookup Run own R)). }
split;[exact Keep|].
destruct(YgRP input ctxt s0 k sys ex ef v lower first(n2w 0)address(Yss tx cacheTag)inner bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first key ws item kb
D Sys Visit U P Time Floor Gap After Rows RM Cache Idx Order Addr Lookup Run Work Pc)as(Post & Next & Snap).
split;[split;[exact(Keep X RT)|]|exact Snap].
exists item,address,inner;exact(conj Post(conj Gaps(conj Loc(conj High(conj Next Sep))))).
Qed.
End TrackCache.
End Qakn.

Module Qc66.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q4W Qas QT QU Qan Qp7 QaK QaD QrT Qa6 Qai QJ Qcn QeR Qakn QdM QaG QN QG Qaz Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem YfQE input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target ws row kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Ybs ex bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YfC ex tx(YE bs) ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
Yba start ws ->Yn8 ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->
Yn8 ef ws row kb bs pl rows n bo arr tx log builder msg fence first /\
Ybs ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\ QdM.account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr High Fit Run Work Pc.
exact(YgRP input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first target ws row kb
D Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr(or_introl(conj High Fit))Run Work Pc).
Qed.
End Qc66.

Module QdGF.
Import QBl QZj Qajh QdM QTD QaA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QjY QavQ Q3j Q0R Qbnj QPb QvN Q4W QaIs QCE QbOD Qasz QoH Qas QeL QY QU Qau Qp7 Qcw QbQ Qaj Qm4 QaD QaV Qbr Qp1 Qeg QQ QbZ QbS Qer Qab Qai QJ Qac Qbs Qaa QN QG Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem Yh9C input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b floor kbuf address lo items ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yab h ev ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
let Place:=fun x=>Yn8 x ws item kb bs pl rows n bo arr tx log builder msg fence first in
Place h ->Ybs h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->
QdM.account_snapshot h t bs tx /\Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Place t \/
Yy2(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,QdM.account_snapshot h u bs tx /\reached(copy_prefix q)h q u /\mapped u /\Yab u ev /\Y7 u /\
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\Ybs u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Place u /\
Ya u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Before After Place Init Rows Run0 Good Low.
set(Floors:=fun x:state 64 HostMemory=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
set(Snap:=fun x=>QdM.account_snapshot h x bs tx).
assert(Advance:forall x y,Floors x ->Snap x ->memaddrs y=memaddrs x ->be y=be x ->
(forall cell,w2n cell+8<=scratchStart ->memory y cell=memory x cell) ->Snap y).
{ intros x y(_ & (_ & _ & _ & _ & _ & RM & _) & _)Prior Dom Byte W.
refine(Ycb h x y bs tx Prior
(Y3D x y bs pl rows n bo arr tx log builder msg fence first
(YR bs pl rows n bo arr tx log builder fence first)RM(fun _ _ Z=>Z)Dom Byte _)).
intros cell _ End _ _;exact(W cell End). }
assert(Op:forall x y,Floors x ->Snap x ->Yk5 x y ->Snap y).
{ intros x y R X(_ & D0 & B0 & W);exact(Advance x y R X D0 B0 W). }
pose proof(Yja h bs tx)as Start.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Operand:forall x y,Yk5 x y ->Place x ->Place y).
{ intros x y(G & Dom & Byte & Keep) (Placed & Cache).
split.
- apply(YgX x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
pose proof Cache as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros ptr _ Bound;apply Keep;change(w2n Yy)with scratchStart in Max;lia.
- refine(Yxj ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dom Byte Keep Cache);
intros;now rewrite G. }
destruct(Ycjj h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;split;[exact(Op h t Rows Start H)|];split;[exact Done|];split;[exact(Yx7 h t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H Rows)|exact(Operand h t H Init)]. }
pose proof(Operand h u3 H3 Init)as Cache3.
pose proof(Yx7 h u3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H3 Rows)as Rows3.
assert(Ch:Yd9(effect_function YcE 2)Ye6=true /\
keeps_local(strlit "addr")Ye6=true /\keeps_local(strlit "acc")Ye6=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
pose proof(Op h u3 Rows Start H3)as Snap3.
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
{ destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
exact(YdM h l3 t bs tx F3(Advance u3 l3 Rows3 Snap3 Dom Byte
(proj2(proj2(Ysx Ye6 u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf))))). }
split.
2:{ split.
{ exact(YcK l3 t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F3(Yahz Ye6 u3 l3 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Lf Before After Rows3)). }
{ exact(YrP l3 t ws item kb bs pl rows n bo arr tx log builder msg fence first F3(Yasu ws item kb bs pl rows n bo arr tx log builder msg fence first Ye6 u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf Cache3)). } }
apply(YfT h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YOQ h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye6 2 _ Cc M3 B3 E Lf). }
pose proof(Yahz Ye6 u3 u4 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Logic.I Before After Rows3)as Rows4.
pose proof(Yasu ws item kb bs pl rows n bo arr tx log builder msg fence first Ye6 u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I Cache3)as Cache4.
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first Ye6 2 None Cc M3 N I3 E Logic.I)as I4.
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
pose proof(YdiL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")floor kbuf address lo items
M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before After Rows4)as Rows5.
pose proof(YbJt u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")ws item kb
M4(conj N(conj I4(conj LF4(proj2 IS4))))Cache4 A4 C4 E5)as Cache5.
destruct(YNL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
pose proof(proj2(Yr8 Ye6 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(YcW u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists YFJ,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite <-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
assert(Snap4:Snap u4).
{ destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
exact(Advance u3 u4 Rows3 Snap3 Dom Byte(proj2(proj2(Ysx Ye6 u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I)))). }
pose proof(Ycb h u4 u5 bs tx Snap4
(Ygkz u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")
M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5))as Snap5.
exists u5,l3,aa,ak;split;[exact Snap5|];split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
exact(conj Cache5(conj A5(conj R5 F3))).
Qed.
End QdGF.

Module QdGG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QjY Q0R Q7K Qbnr QPb Qom QoH QeL QY QT Qon Qbex QZ Qap QbQ QaV Qbr Qp1 QQ QbS Qer Qab Qcf Qao QJ Qbv Qag QN QkW Qet Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Section Window.
Context {F:Type}(h:state 64 F)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs tx msg fence first:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Variable Q:state 64 F->Prop.
Hypothesis Keep:forall x y,Yk5 x y ->Q x ->Q y.
Hypothesis Pc:forall x y r,Yd9(effect_function YcE 3)copy_pc=true ->
mapped x ->YG ev ->Ya0 x ev rec ->evaluate(copy_pc,x)=(r,y) ->YaU r ->Q x ->Q y.
Definition YcMm(x:state 64 F):=
rj_inv h ev rec tail l bs tx msg fence first x /\Yab x ev /\Q x.

Lemma YhQc(x z:state 64 F)args p ls rt r:
panSem.code x=Yi ->YcMm x ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YcMm z.
Proof.
intros Cy(J & Buf & Cell)Span En Body Flow.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(YjP _(Yju 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(Yafh x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Buf as(fp & Fp & Base & Len & Cap).
destruct(YeK x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1(proj1(proj1 J)))as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(Yak8 x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(Yio x z ev _ _ Buf).
+ now rewrite G.
+ intros i I;unfold Yj;apply High;unfold Ymm in I.
pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(Keep x z(conj G(conj D(conj B Low)))Cell).
Qed.

Lemma Yiaw(x z:state 64 F)r:
mapped x ->YcMm x ->
(forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->
Yab u ev ->copy_span u ev args) ->
evaluate(YzS,x)=(r,z) ->Yaf r ->YcMm z.
Proof.
intros M B Span Run Good.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=YcMm).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I & Fp & K);exact(conj(YSt h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(Yej s t ev E Fp)(Keep s t(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)))))K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yd9 Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcC copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
exact(YhQc u y args p ls rt o(proj1(path_mapped _ _ _ _ M At))
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
pose proof(YtX copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(Ykt _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o & E & ->)|(y & E & S & R)].
- exact(Guard _ _(reached_root _ _)B E Lf).
- destruct(Guard _ _(reached_root _ _)B E Logic.I)as(I & Buf & K).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yd9(effect_function YcE 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(YsC y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Yr8 copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(Pc y z r CheckPC My Fr(proj1(proj1(proj1 I)))R Lf K).
Qed.
End Window.
End QdGG.

Module QdGH.
Import QdM QTD QaA Qxp QjM QBl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 BBCopy QjY Q0R QaVf QaiZ QaTN Qa4j Qa5u Q7K QbGG QPb Q4W QbjK QCE Qas QeL QY QT QU Qke Qm7 QhS QVG Qan Qp7 QaK QZ Qap QbQ Qaj QaD QaV Qbr Qj9 Qadp QQ QbZ Qa6 QbS Qer Qab Qai Qcf Qao QJ Qcn Qag QdGF QdGG Qc66 Qbs Qaa QN QG Qet Qaz Qam Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem Yh9U input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b floor kbuf address lo items ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let fb:=Yh guestFn_op_extcodecopy in
reached QG.entry_call start Yz sys ->reached Yz sys fb h ->YdU h ->Yah bs tx ->Yab h ev ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yba start ws ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
let Rows:=fun x=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let Place:=fun x=>Yn8 x ws item kb bs pl rows n bo arr tx log builder msg fence first in
Rows h ->Place h ->(Ya0 t ev rec /\Rows t /\Place t) /\QdM.account_snapshot h t bs tx.
Proof.
intros D start fb Sys At Ready Order Buf Bh Sponge U P KeyGap After Work Run Good Low Rows Place Init Cache.
set(Snap:=fun x=>QdM.account_snapshot h x bs tx).
assert(Advance:forall x y,Rows x ->Snap x ->memaddrs y=memaddrs x ->be y=be x ->
(forall q,w2n q+8<=scratchStart ->memory y q=memory x q) ->Snap y).
{ intros x y(_ & (_ & _ & _ & _ & _ & RM & _) & _)Prior Dom Byte W.
refine(Ycb h x y bs tx Prior
(Y3D x y bs pl rows n bo arr tx log builder msg fence first
(YR bs pl rows n bo arr tx log builder fence first)RM(fun _ _ Z=>Z)Dom Byte _)).
intros q _ End _ _;exact(W q End). }
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct(Yh9C input ctxt s0 k YyH h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D Root Buf Bh U P Before After Cache Init Run Good Low)as[(SnapT & Done)|(Warm & x & last & a1 & b1 & SnapX & S & M & Bf & Ba & Bx & RowsX & CacheX & Addr & Rx & F)].
{ split;[|exact SnapT];exact(conj(proj1(proj1(proj1(proj1(proj2(proj1 Done))))))(proj2 Done)). }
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
pose proof(YfHa start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv floor kbuf address lo items
C Hit M Bx Bf Ba Ent Eval Before After RowsX)as RowsY.
pose proof(YcvG start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ws item kb
C Hit M Bx Bf Ba Ent Eval CacheX)as CacheY.
destruct(Y7u start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By & Bfy & Bay).
pose proof(YfT h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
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
pose proof(YfT h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & _ & _ & (RM & CodeCache & Idx) & _).
pose proof(Yn _ _ _ _ _ _ Root In)as CodeSite.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(Yak7 input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(YaVi input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(Yago input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
CodeSite U P ltac:(lia)Sponge Fr Gap Q RM Idx Order Kaddr(or_introl(conj Hi Fit))Body)as((_ & Bz) & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(Code:Yy2 fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;apply HighZ.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
destruct(YfQE input ctxt s0 k sys en z v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w ws item kb
D Sys(Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge KeyGap After
(YcK y en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Frame RowsY)
RM CodeCache Idx Order Kaddr Hi Fit Body Work
(YrP y en ws item kb bs pl rows n bo arr tx log builder msg fence first Frame CacheY))as(CacheZ & RowsZ & Sc).
assert(Sy:Snap y).
{ set(ue:=set_locals ls0(dec_clock x))in *.
assert(ReachedExp:reached QG.entry_call start YcX ue).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(Yrr start ue C ReachedExp)as(amount & Arg & Small).
destruct(YoQ ue y ev rec amount rv M Fr Gap Ba Bf(proj1(proj1(proj1(proj2 Bx))))Arg Small Eval)as(_ & _ & _ & _ & _ & LowY).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & Byte & _).
exact(Advance x y RowsX SnapX Dom Byte LowY). }
pose proof(Ycb h en z bs tx(YdM h y en bs tx Frame Sy)Sc)as Sz.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YJ site(strlit "buffer_read")args ->
Yab w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y49 h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Ready h eq_refl
(Y6A h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }
set(Qp:=fun st=>Rows st /\Place st /\Snap st).
assert(Keep:forall x y,Yk5 x y ->Qp x ->Qp y).
{ intros x0 y0 H(R0 & P0 & S0);split.
- exact(Yx7 x0 y0 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H R0).
- destruct H as(G & Dom & Byte & K).
split;[|exact(Advance x0 y0 R0 S0 Dom Byte K)].
refine(YeRA ws item kb bs pl rows n bo arr tx log builder msg fence first x0 y0 _ _ Dom Byte K P0);intros;now rewrite G. }
assert(Pc:forall x y r,Yd9(effect_function YcE 3)copy_pc=true ->
mapped x ->YG ev ->Ya0 x ev rec ->evaluate(copy_pc,x)=(r,y) ->YaU r ->Qp x ->Qp y).
{ intros x0 y0 r1 C1 M1 F1 St E1 L1(R1 & P1 & S1);split.
- exact(Yahz copy_pc x0 y0 ev rec 3 r1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items C1 M1 F1 St E1 L1 Before After R1).
- split.
2:{ destruct(evaluate_invariants _ _ _ _ E1)as(Dom & _ & Byte & _).
exact(Advance x0 y0 R1 S1 Dom Byte
(proj2(proj2(Ysx copy_pc x0 y0 ev rec 3 r1 C1 M1 F1 St E1 L1)))). }
exact(Yasu ws item kb bs pl rows n bo arr tx log builder msg fence first copy_pc x0 y0 ev rec 3 r1 C1 M1 F1 St E1 L1 P1). }
destruct(Yiaw h root stack ev rec tail l bs tx msg fence first N Qp Keep Pc u fin r
(path_mapped _ _ _ _ Mh Next)
(conj(Yi0 z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz
(conj(YcK z u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl RowsZ)
(conj(YrP z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)(YdM h z u bs tx eq_refl Sz)))))
Span Tail Good)as(Last & _ & Rf0 & Pf0 & Sf0).
pose proof(eq_trans F Ft)as EndFrame.
split;[|exact(YdM h fin t bs tx EndFrame Sf0)].
split;[exact(YhF fin t ev rec(f_equal(@Yx _)EndFrame)(proj1(proj1(proj1 Last))))|].
exact(conj(YcK fin t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After EndFrame Rf0)
(YrP fin t ws item kb bs pl rows n bo arr tx log builder msg fence first EndFrame Pf0)).
Qed.
End QdGH.

Module Qc67.
Import QcwA QdM QaG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import QjY Q4W QaGY QaRV QaVi QCE QT Qfq QVG QeJ Qan Qp7 QaK QZ Qaj QaD QaV QdN QQ QbZ Qa6 QbS Qbp Qgf Qab Qai Qcf QJ Qcn Qac QdGD Qc66 QeX Qaa QN QEZ QG Qaz Qae.
Import BBCopy QbQ QaE QdGH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.

Theorem YflR input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->YdU s) ->Yab s ev ->
reached QG.entry_call start Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n bs ->Yah bs tx ->
nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->lower<=clock t ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yba start ws ->
let Rows:=fun x=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let C:=fun x=>Yn8 x ws item kb bs pl rows n bo arr tx log builder msg fence first in
Rows s ->C s ->(Rows t /\C t) /\(QdM.account_snapshot s t bs tx).
Proof.
intros D start Kind Ready0 Buf At U V Floor Order N X0 R0 Ix L Fetch Call Time GapKey After Work Rows C Init Pc.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1 X0)as St.
pose proof(Ycz s ev rec St)as Lo.
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & _).
assert(Byte:List.In op Yz4)by(destruct Kind as[[->|[->| ->]]| ->];cbn;auto 8).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Branch:forall h y r,reached Yz s(Yh(Ytm op))h ->
Yl h=Yl s ->evaluate(Yh(Ytm op),h)=(r,y) ->Yaf r ->
(Ya0 y ev rec /\Rows y /\C y) /\(QdM.account_snapshot h y bs tx)).
2:{ pose(Q:=fun y=>dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first y).
assert(Return:Rows t /\Q t /\Ya0 t ev rec).
{ refine(Y6d Q(fun x y Frame W P0=>YdsA s bs pl rows n bo arr tx log builder msg fence first x y Frame W P0)
Yz s s t ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
Byte(reached_root _ _)Fetch Ms Fr Gap Lo Before After _ Call).
intros h y r Hit E Body Good.
destruct(Branch h y r Hit E Body Good)as((H & Ry & _) & Snap).
pose proof Ry as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(conj Ry(conj _ H)).
exact(conj RM(Ycb s h y bs tx(YdM s s h bs tx E(Yja s bs tx))Snap)). }
split;[split;[exact(proj1 Return)|]|exact(proj2(proj1(proj2 Return)))].
refine(YcBB Yz s s t op ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
Byte(reached_root _ _)Fetch Ms Fr Lo Gap _ Call).
intros h y r Hit E Body Good.
destruct(Branch h y r Hit E Body Good)as((H & _ & Cy) & _);exact(conj H Cy). }
intros h y r Site Eq Run Good.
pose proof(Ya4 _ _ _ _ _ _ _ _ Site Call Run)as Sub.
assert(Ty:lower<=clock y)by lia.
pose proof(YrP s h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Pc)as Ch0.
pose proof(YcK s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Init)as Rh.
destruct(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_ & (X & R & _) & LF & Ih).
assert(Bh:Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
destruct Kind as[Kind| ->].
2:{ pose proof(Ready0 eq_refl)as Ready.
assert(BufH:Yab h ev)by(change(Yab(Yl h)ev);rewrite Eq;exact Buf).
assert(ReadyH:YdU h).
{ intros child A;change(YxD(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YD(Yl s)child);rewrite <-Eq;exact A. }
exact(Yh9U input ctxt s0 k s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D At Site ReadyH Order BufH Bh Floor U V GapKey After Work Run Good Ty Rh Ch0). }
destruct Kind as[->|[->| ->]].
- exact(Yd7T input ctxt s0 k _ YCA YjM false s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D op_balance_shape(proj1 account_tails_checked)YxT At Site Work Bh Floor U V Run Good Ty Before After ltac:(intro E;discriminate E)Rh Ch0).
- exact(Yd7T input ctxt s0 k _ QjY.hash_tail YjM false s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D op_extcodehash_shape(proj2 account_tails_checked)YxT At Site Work Bh Floor U V Run Good Ty Before After ltac:(intro E;discriminate E)Rh Ch0).
- refine(Yd7T input ctxt s0 k _ size_tail YBq true s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)At Site Work Bh Floor U V Run Good Ty Before After _ Rh Ch0).
intros _ en z v aa ak AtCode Arena Ben Addr Body Low RowsEn CacheEn.
pose proof Ben as(_ & Jen & _ & (RM & CacheCode & Idx) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(Yak7 input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D(Qaa.Yn _ _ _ _ _ _ At AtCode)U V Low Floor N Jen RM CacheCode Idx Order Addr Hi Fit Body)as Jz.
destruct(YfQE input ctxt s0 k s en z v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w ws item kb
D At AtCode U V Low Floor GapKey After RowsEn RM CacheCode Idx Order Addr Hi Fit Body Work CacheEn)as(Cz & Rz & SnapZ).
exact(conj(conj(proj1(proj1(proj1 Jz)))(conj Rz Cz))SnapZ).
Qed.

Theorem Yhun input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->YdU s) ->Yab s ev ->
reached QG.entry_call start Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n bs ->Yah bs tx ->
nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->lower<=clock t ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yba start ws ->
let Rows:=fun x=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let C:=fun x=>Yn8 x ws item kb bs pl rows n bo arr tx log builder msg fence first in
Rows s ->C s ->Rows t /\C t.
Proof.
intros D start Kind Ready0 Buf At U V Floor Order N X0 R0 Ix L Fetch Call Time GapKey After Work Rows C Init Pc.
exact(proj1(YflR input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb floor kbuf address lo items
D Kind Ready0 Buf At U V Floor Order N X0 R0 Ix L Fetch Call Time GapKey After Work Init Pc)).
Qed.
End Qc67.

Module QaL3.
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
Import QiD Qkh QcH Qh0 Qf3 Qas QlJ QeJ Qan Qp7 QaK QaE Qaj QaD QQ QbS QlB Qai QJ Qc67 QgK QZ6 Qi0 QaH9 QA1 QeX QjA QN QG.
Import BBCopy QbQ.
Import QoU.
Import Q2T.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem Yfmy input ctxt s0 k lower op s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->
((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->YdU s) ->Yab s ev ->w2n YF<=w2n bs ->
YlD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yqc s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n log+YH<=w2n tx ->
lower<=clock t ->
eval s Yan=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->
YeG s t bs tx msg fence first ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yfm bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
YcJ t p b len ->YcJ s p b len) ->
Yfm bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\YqD s t.
Proof.
intros D start U P Site Kind Ready Buf Sponge(e & rr & aa & ak & _ & _ & _ & L)Core Journal After Time Fetch Run Move Nest X Reserved0 Old Back.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hi).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(Order & ws & item & _ & Work & _ & _ & Place & Cache & _).
pose proof L as((E & _) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YD in E,A;rewrite A in E;injection E as <-.
pose proof T as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(Yiw s _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(Yzs input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Step:forall address lo items,
Ybs s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items ->
Ybs t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items /\
Yb7 t ws bs /\YaA t ws item).
{ intros address lo items Prev.
destruct(Yhun input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak ws item kb first(n2w 0)address lo items
D Kind Ready Buf Site U P Sponge Order Nest X Reserved0 Handles(proj2 L)Fetch Run Time GapKey After Work Prev(conj Place Cache))as(Post & Pl & Live & _).
exact(conj Post(conj Pl Live)). }
refine(Yfbi s t bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _).
- intros w q Curr _ _.
destruct(live_cache_unique s ws item w q(proj1 Cache)Curr)as(-> & ->).
destruct Old as(_ & _ & _ & address & lo & prior & _ & Hist & Fl & _).
destruct(Y7N s bs pl rows n bo arr tx log buf address msg fence first lo prior Hist Fl)as(items & Prev & _).
destruct(Step address lo items Prev)as(_ & Pl & Live);exact(conj Live Pl).
- intros address lo items Prev;exact(proj1(Step address lo items Prev)).
- intros _ p0 r I b len Part;split;[exact Reserved0|exists p0,r;exact(conj I(Back p0 r I b len Part))].
Qed.
End QaL3.

Module QdGI.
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
Import QlV Qf3 Q4W Qo7.
Import QcH Qas QzN Qp7 QaD QbW QgK QZ6 Qi0 QeX QjA Qh6 QaG QmP Qaq Qar Qad Qa4.
Import QoU QaR.
Import Q2T.
Open Scope N_scope.

Theorem Yllo {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames ws item kb:
let builder:=BuilderKeyBuffer buf in
Yfm bs pl rows n bo arr tx log buf msg fence first s frames ->
88<=w2n log ->w2n log+YH<=w2n tx ->
Yn8 s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycn s bs tx msg fence first frames ->
(exists owns,YZ s bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,YcJ s p b len ->owns b len /\w2n msg+176<=w2n b) ->
(forall p r,List.In(p,r)frames ->forall b len,YcJ t p b len ->YcJ s p b len) ->
(forall address lo inner,
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
YsB bs tx msg item ->
(forall c k,YV item c k ->YS log YH c k) ->
(forall r,List.In r inner ->Yat(YV item)r) ->
Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner /\
exists post,Yn8 t ws post kb bs pl rows n bo arr tx log builder msg fence first /\
YsB bs tx msg post /\
forall hp,Yo s hp ->Yo6 hp item post) ->
Yfm bs pl rows n bo arr tx log buf msg fence first t frames /\YqD s t.
Proof.
intros builder Head LowLog After(_ & Live & _)Res Full Back Read.
destruct Head as((w & i & Gaps & _ & OldCache & _) & Loc & High & address & lo & prior & Low & R & Fl & Apart).
destruct(live_cache_unique s ws item w i Live OldCache)as(-> & ->).
destruct(Y7N s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner & Prev & Reg).
pose proof Prev as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof Lay as(Hp & _ & _ & _ & Tx & Fence & Msg & Bound & _).
assert(Inner:forall r,List.In r inner ->Yat(YV item)r).
{ intros r I b len c k Part Seg.
pose proof(proj1(YBL s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct(N.lt_ge_cases lo(w2n b+len))as[Large|Small].
- exact(Apart hp r Hp Rq(Reg r I)b len c k
(or_intror(conj Large(ex_intro _ ws(ex_intro _ item(conj Live Part)))))Seg).
- left;pose proof(Fl _(Reg r I))as Min.
pose proof(proj1(YHH s hp r c k Rq Seg));lia. }
destruct(Read address lo inner Prev Gaps(Loc ws item Live)Inner)as((nextP & (rn & Data) & Floor) & post & (Placed & Cache) & NewGaps & Step).
pose proof(proj1 Cache)as Curr.
pose proof(Step hp Hp)as Grow.
split;[|exact(Ychj s t ws item post Live Curr Step)].
split;[exists ws,post;exact(conj NewGaps(conj Placed(conj Curr(YDR t ws post kb bs pl rows n bo arr tx log builder msg fence first Cache))))|].
split.
{ intros w q Now;destruct(live_cache_unique t ws post w q Curr Now)as(-> & ->).
exact(Grow log YH LowLog ltac:(vm_compute;congruence)ltac:(lia) (Loc ws item Live)). }
split.
{ intros _ w q Now p r I b len Rel d size S Above.
destruct(live_cache_unique t ws post w q Curr Now)as(-> & ->).
pose proof(Back p r I b len Rel)as Prev0.
pose proof Full as(owns & (h & os & fs & hot & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B) & Areas).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
destruct(Areas p r I b len Prev0)as(Own & Hi).
destruct(B b len Own)as(Lb & Sz & EndB).
refine(Grow b len Lb ltac:(lia)EndB _ d size S).
intros c k Part.
destruct(Gaps c k Part)as(_ & _ & [Top|Below]).
- exact(High Res ws item Live p r I b len Prev0 c k Part Top).
- right;lia. }
exists address,lo,nextP;split;[exact Low|split;[exists rn,inner;exact Data|split;[exact Floor|]]].
destruct Data as(_ & _ & _ & _ & (top & os & fs & hot & Post) & _ & Et & Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q & I & Eq).
destruct(YBL t bs pl rows n bo arr tx log builder msg fence first inner q Et I top os fs hot Post)as(Q & _).
assert(q=r)by exact(Ya6 t top h q r Q Ready Eq);subst q.
pose proof(proj1(YBL s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct Alloc as[(_ & p0 & v & Hit & Rel)|(Above & w & it & Now & S)].
- exact(Apart hp r Hp Rq(Reg r I)b len c k(or_introl(conj Res(ex_intro _ p0(ex_intro _ v(conj Hit(Back p0 v Hit b len Rel))))))Seg).
- destruct(live_cache_unique t ws post w it Curr Now)as(-> & ->).
destruct(YHH s hp r c k Rq Seg)as(Lc & WidthC & BoundC).
pose proof(Fl _(Reg r I))as Min.
assert(Sep:forall d size,YV item d size ->YS c k d size).
{ intros d size Part;destruct(Inner r I d size c k Part Seg);[right|left];assumption. }
destruct(Grow c k ltac:(lia)ltac:(lia)BoundC Sep b len S);[right|left];assumption.
Qed.
End QdGI.

Module QbZg.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qd6 QaUx QjN QeL QT Qtr QxC Qap QaV Qbr QQ Qer Qab QjK Qcf Qao QJ Qac QN Qa3.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate Yi guestAst.

Lemma YeGg {F}(Q:state 64 F->Prop)(h t x z:state 64 F)ev rec site args body ls rt r v:
(forall a b,Yl b=Yl a ->Q a ->Q b) ->
(forall stmt a b o,Yd9(effect_function YcE 5)stmt=true ->
mapped a ->YG ev ->Ya0 a ev rec ->
evaluate(stmt,a)=(o,b) ->YaU o ->Q a ->Q b) ->
mapped h ->YG ev ->Ya0 z ev rec ->
evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->
lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Q z ->Q t.
Proof.
intros Frame Stack M Fr St Run Good At Here En Body PostZ.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(YP _ _ _ _ Body Mx)as Mz.
destruct(YBI YcCw(strlit "get_storage") (Yh guestFn_op_sload)
YayN h x site args eq_refl At Here)as(mid & Prefix & Rest).
unfold YayN in Rest.
apply Yhi in Rest;destruct Rest as[[-> ->]|(p & l & ty & w & u & _ & _ & _ & _ & Later)].
2:{ exfalso;refine(YnX _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
destruct(evaluate(YayN,mid))as[out last]eqn:Exit.
destruct(Yjy _ _ _ _ _ Prefix out last Exit)as(end_ & Whole & Same).
rewrite Run in Whole;injection Whole as <- <-.
cbn[YJ]in Here;destruct Here as(_ & Ha);subst args.
destruct En as(vs & Args & Look & Left).
unfold YayN in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
rewrite Args,Look in Exit;destruct(clock mid=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Body in Exit.
destruct(_ && _)%bool in Exit.
- lazymatch type of Exit with context[evaluate(?q,?s)]=>set(tail:=q)in *;set(entry:=s)in * end.
destruct(evaluate(tail,entry))as[result y]eqn:Post;injection Exit as <- <-.
refine(Frame y t Same(Stack tail entry y result ltac:(vm_compute;reflexivity)Mz Fr St Post _(Frame z entry eq_refl PostZ))).
destruct result;[exact Good|contradiction].
- injection Exit as <- <-;destruct Good.
Qed.
End QbZg.

Module QcMe.
Import QaO Qa7j QdM QTD QaA QaqX QBl.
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
Import Q4W QCE QT Qp7 Qap QaD QaV QQ Qcf Qao QJ QbZg QN Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YjvS {F}(h t x z:state 64 F)ev rec site args body ls rt r v bs pl rows n bo arr tx log builder msg fence first ws next kb prior kbuf address low inner:
let Rows:=fun st=>Ybs st bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner in
let Place:=fun st=>Yn8 st ws next kb bs pl rows n bo arr tx log builder msg fence first in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped h ->YG ev ->Ya0 z ev rec ->
evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->
lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Rows z ->Place z ->Rows t /\Place t /\QdM.account_snapshot z t bs tx.
Proof.
intros Rows Place B L M Fr St Run Good At Here En Body R P.
refine(YeGg(fun st=>Rows st /\Place st /\QdM.account_snapshot z st bs tx)h t x z ev rec site args body ls rt r v
_ _ M Fr St Run Good At Here En Body(conj R(conj P(Yja z bs tx)))).
- intros a b Eq(A & C & Snap);split.
+ exact(YcK a b bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Eq A).
+ split;[|exact(YdM z a b bs tx Eq Snap)].
exact(YrP a b ws next kb bs pl rows n bo arr tx log builder msg fence first Eq C).
- intros stmt a b o Check Map Frame Stack E Flow(A & C & Snap);split.
+ exact(Yahz stmt a b ev rec 5 o bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner Check Map Frame Stack E Flow B L A).
+ split.
2:{ pose proof A as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
refine(Ycb z a b bs tx Snap
(Y3D a b bs pl rows n bo arr tx log builder msg fence first
(YR bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)D Byte _)).
intros p _ End _ _;exact(proj2(proj2(Ysx stmt a b ev rec 5 o Check Map Frame Stack E Flow))p End). }
exact(Yasu ws next kb bs pl rows n bo arr tx log builder msg fence first stmt a b ev rec 5 o Check Map Frame Stack E Flow C).
Qed.
End QcMe.

Module QcwB.
Import QaO Qa7j QdM QTD QaA QaqX QBl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QjB Qh0 QvN Q84 QaJU QCE QaGd Quw Qbge QaCK QgW Qcj QT Qp7 Qap QaD QQ Qa6 Qac QN Qaq Qaz Qby Qad.
Import Qb9 Qh5 QayB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.

Lemma YeGp {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb prior kbuf address lo items:
mapped c ->YG ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
YeH c fl ev a b ->Ybf c ev msg ->Yah bs tx ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n ws ->Yb7 c ws bs ->88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Ybs c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items ->
evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
QdM.account_snapshot c t bs tx /\Ybs t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items /\
YbB t ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
Yb7 t ws bs /\(YfO c tx ->YfO t tx) /\
Yb1 c t bs tx msg fence first /\
(forall addr,Ygi c bs addr ->Ygi t bs addr) /\
forall h,Yo c h ->exists top,Yo t top /\w2n h<=w2n top.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Low Place K88 Fit Before Gap After Rows Run.
destruct(YcxL c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb
M Fr Ev Sk Car Links Order Prefix Run)
as((e & u & hp & rv & G & D & B & W & Me & Slot & Tr & H & Q & T & K & V & Body & E) & Records & _ & _ & Read & Post).
pose proof(YDo c e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items
(proj1 Order)Gap After G D B W Rows)as Re.
split.
{ pose proof Re as(_ & (_ & _ & _ & _ & _ & Te & _) & _).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tc & _) & _).
refine(YdM c u t bs tx E _).
refine(Ycb c e u bs tx _ _).
- refine(Y3D c e bs pl rows n bo arr tx log builder msg fence first
(YR bs pl rows n bo arr tx log builder fence first)Tc(fun _ _ R=>R)D B _).
intros p _ _ _ Safe;apply W;specialize(Safe(proj1 Order)Gap);lia.
- refine(YdHN e u bs pl rows n bo arr tx log builder msg fence first true
(Build_record_table 160 52 56 4)_ rv Te(or_intror(or_introl eq_refl))Slot Me T _).
left;exists(YE bs),(n2w 1);auto. }
split.
{ exact(YcK u t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After E
(Ydeu e u bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items b hp(YE bs) (n2w 1)rv
Me After Re(or_intror Slot)Tr H(or_intror Q)T K V Body)). }
pose proof Re as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
destruct(YaSE e u bs tx msg fence first b hp _ _ rv
(YR bs pl rows n bo arr tx log builder fence first)
ltac:(left;left;left;auto)ltac:(left;right;auto)ltac:(right;auto)Me Tables
(or_intror Slot)Tr H(or_intror Q)T K V Body)as(_ & Keep & _ & top & Ptr & Grow).
refine(conj Post(conj _(conj(proj2 Records)(conj _(conj Read _))))).
- refine(YgX c t ws bs cache kb pl rows n bo arr tx log builder msg fence first Prefix Place _).
intros x L U;change(memory(Yl t)x=memory c x);rewrite E;change(memory u x=memory c x).
rewrite(Keep(n2w 88)(w2n bs+80-88)x ltac:(left;left;do 5 right;auto)
ltac:(unfold YA;change(w2n(n2w 88:word 64))with 88;lia)).
apply W;left;destruct Order;lia.
- pose proof Rows as(_ & (_ & _ & _ & _ & _ & Base & _) & _).
refine(YeA c e t bs tx msg fence first
(YJG c e kb bs pl rows n bo arr tx log builder msg fence first Base K88 Fit Order G D B(fun ptr _ _ Safe=>W ptr Safe))_).
refine(YeA e u t bs tx msg fence first _(Ya1 u t bs tx msg fence first E)).
intros X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY e bs tx msg fence first base X Tables RX)as Joined.
apply(Yd4 u bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
exact(proj1(YaSE e u bs tx msg fence first b hp _ _ rv Ow
ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity)Me Joined
(or_intror Slot)Tr H(or_intror Q)T K V Body)).
- intros h Hp;unfold Yo in H,Hp;rewrite G,Hp in H;injection H as <-.
exists top;split;[change(Yo(Yl t)top);now rewrite E|exact Grow].
Qed.
End QcwB.

Module QbZh.
Import QaO Qa7j QdM QTD QaA QaqX QBl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QJf QGw Qa9B QvN Q4W Q84 QaJU QaAD QaA7 QCE QaGd Qaqw Quw QT QsA Qt5 Qp7 Qap Qij QaD QaV Qnf Qj9 QaTW QdN QQ Qa6 Qbc QeV Qab Qd7 Qao QJ QcwB QN Qa3 Qaz Qby Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.

Definition YbgR {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr(base:word 64):=
Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items /\
Yn8 x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
YfO x tx /\Ygi x bs addr /\exists hp,Yo x hp /\w2n base<=w2n hp.

Theorem YeGm {F}(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
ws cache prior kbuf address lo items addr base:
let P:=fun u=>YbgR u bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yah bs tx ->
YawD f=true ->lreach(Yh guestFn_op_sload)h site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
qbb h ev rec x ->P x ->
f<>strlit "get_storage" ->P z /\QdM.account_snapshot x z bs tx.
Proof.
intros P Floor Low Before Gap After M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank(Rows & (Place & Prefix) & Marks & Read & top & Ptr0 & Le)Get.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(hp & old & fresh & warm & Ptr & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof Order as(Lo & Hi).
pose proof(All _ _(Yac _ _ _ _ At))as Sx.
assert(Buf:globals z=globals x ->
(YdA x z(w2n kb)32 \/YdA x z(w2n(YE bs))52) ->P z /\QdM.account_snapshot x z bs tx).
{ intros G W.
destruct(Ybjk x z bs pl rows n bo arr tx log builder msg fence first ws cache kb
K88 KB Order Prefix G D B(or_intror W))as(Keep & _ & _ & Key & Post).
split.
2:{ refine(Y3D x z bs pl rows n bo arr tx log builder msg fence first
(YR bs pl rows n bo arr tx log builder fence first)RM(fun _ _ R=>R)D B _).
intros p Min _ _ Safe;destruct W as[Early|Block].
- apply Early;right;lia.
- apply Block;specialize(Safe Lo Gap);lia. }
refine(conj _(conj(conj _ Post)(conj(proj2 Keep Marks)(conj(Key addr Read)_)))).
- destruct W as[Early|Block].
+ exact(Yaae x z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items kb
K88 ltac:(lia)Before After G D B Early Rows).
+ exact(YDo x z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Lo Gap After G D B Block Rows).
- apply(YgX x z ws bs cache kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];lia.
- exists top;split;[unfold Yo;now rewrite G|exact Le]. }
unfold YawD in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(Ywn guestFn_op_sload h x z site args body ls rt r kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia)At Here En Body Flow)as(G & W).
exact(Buf G(or_introl W)).
- apply bool_decide_spec in Other.
assert(Quiet:Yeu f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Other as[->|[->| ->]].
+ pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YJT)as ->.
destruct(YKH(set_locals ls(dec_clock x))z v(YE bs)C Sx
ltac:(pose proof(w2n_lt tx);lia)Body)as(G & _ & _ & _ & W & _).
exact(Buf G(or_intror W)).
+ pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yv5)as ->.
pose proof(YXX h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YahP h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB(All _ _(reached_root _ _))Order Cold x site _ args At Here(or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
set(c:=set_locals ls(dec_clock x)).
destruct(YeGp c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ws cache kb prior kbuf address lo items
Mx Fr(proj1(proj1(proj1(proj1 Bank))))Sx(Yh5 x c fl ev a' b' eq_refl Car)L Order
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)
Low(proj1(YrP x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl(conj Place Prefix)))
K88 KB Before Gap After
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rows)Body)
as(Snap & Rz & Post & Pl & LinksZ & _ & Key & Grow).
split.
2:{ exact(Ycb x c z bs tx
(YdM x x c bs tx eq_refl(Yja x bs tx))Snap). }
destruct(Grow top Ptr0)as(stop & PtrZ & Ge).
refine(conj Rz(conj(conj Pl Post)(conj(LinksZ(proj2(Ygl x c tx msg eq_refl)Marks))(conj(Key addr(Yhx x c bs addr eq_refl Read))_)))).
exists stop;exact(conj PtrZ(N.le_trans _ _ _ Le Ge)).
+ contradiction Get;reflexivity.
Qed.
End QbZh.

Module QcwC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Q3j QGw QvN QCE QY Qp7 QZ QaD QbZh Qim QaS5 QN Qaq QdO Qad QeE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.

Lemma Ycry {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base:
let P:=fun u=>YbgR u bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(forall k,List.In k Ylu ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
FLOOKUP(globals z)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
(forall k,List.In k rollback_counter_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
memaddrs z=memaddrs x ->be z=be x ->
(forall a,w2n a+8<=scratchStart ->memory z a=memory x a) ->P x ->P z.
Proof.
intros P Before After Keys Ws Counters Dom Byte LowW(Rx & (Place & Cx) & Marks & Read & start & Init & Le).
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(top & _ & _ & _ & Hp & A & Lim & BT & TF & FM & MF & FH & _).
assert(Ptr:forall hp,Yo x hp ->Yo z hp)by(intros p H;unfold Yo;rewrite Keys by(cbn;tauto);exact H).
assert(Rz:Ybs z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items).
{ refine(Yv0 x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ Counters Before After).
constructor;[exact Hp|exact(Ptr _ Hp)|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros q End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
change(w2n top<=scratchStart)in Lim.
refine(conj Rz(conj(conj _(Yxj ws cache kb bs pl rows n bo arr tx log builder msg fence first x z Keys Ws Dom Byte LowW Cx))
(conj _(conj _(ex_intro _ start(conj(Ptr start Init)Le)))))).
- apply(YgX x z ws bs cache kb pl rows n bo arr tx log builder msg fence first Cx Place).
intros;apply LowW;lia.
- refine(proj2(Y9V x z bs pl rows n bo arr tx log builder msg fence first top RM RMz Hp Dom Byte _)Marks).
intros;apply LowW;lia.
- destruct Read as(hp & q & H & Slot & Row & Size & Pos).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
exists top,q;refine(conj(Ptr top Hp)(conj _(conj _(conj Size Pos)))).
+ split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite LowW;[exact(proj2 Slot)|]].
rewrite Yq by(pose proof(w2n_lt top);lia);lia.
+ apply(Yed x z top q Row Dom Byte).
intros b len a Seg Point;apply LowW;pose proof(Yil x top q b len Row Seg).
unfold YA in Point;lia.
Qed.
End QcwC.

Module Qb4S.
Import QaO Qa7j QdM QTD QaA QaqX QBl.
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
Import Qh9 Q4W QaIr QT Qa2 Qp7 Qap QaiY QaD QaV Qj9 Qsb QaTW QdN QQ Qa6 QeV Qab Qd7 Qao QJ QgK QcMe QbZh QcwC Qo7 QaS5 QN Qa3 QBl Qaz Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y01=true.
Proof. vm_compute;reflexivity. Qed.

Definition YdEz {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base:=
Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items /\
exists next,Yn8 x ws next kb bs pl rows n bo arr tx log builder msg fence first /\
YsB bs tx msg next /\Yo6 base cache next.

Theorem YjvL {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
ws cache prior kbuf address lo items addr base:
let P:=fun x=>YbgR x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
let Post:=fun x=>YdEz x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base in
w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
YsB bs tx msg cache ->P h ->
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yah bs tx ->YNs h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x z site args body ls rt v,
lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
qbb h ev rec x ->P x ->Post z /\QdM.account_snapshot x z bs tx) ->
qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(o,t) ->Yaf o ->Post t /\QdM.account_snapshot h t bs tx.
Proof.
intros P Post Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
set(Snap:=fun x=>QdM.account_snapshot h x bs tx).
assert(Advance:forall x y:state 64 F,P x ->Snap x ->memaddrs y=memaddrs x ->be y=be x ->
(forall q,w2n q+8<=scratchStart ->memory y q=memory x q) ->Snap y).
{ intros x y(Rows & _)Prior Dom Byte W.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(Ycb h x y bs tx Prior
(Y3D x y bs pl rows n bo arr tx log builder msg fence first
(YR bs pl rows n bo arr tx log builder fence first)RM(fun _ _ Z=>Z)Dom Byte _)).
intros q _ End _ _;exact(W q End). }
set(I:=fun x=>P x /\Snap x \/Post t /\Snap t).
assert(End:I t).
2:{ destruct End as[((R & Pl & _) & Finish)|Result];[|exact Result].
split;[|exact Finish].
split;[exact R|exists cache;split;[exact Pl|split;[exact Loc|]]].
intros ptr len _ _ _ Sep;exact Sep. }
refine(proj2(Yca8 I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _(or_introl(conj Init(Yja h bs tx)))Q Run Good)).
- intros x z E D B[(Prior & Path)|Result];[left|now right].
split.
2:{ refine(Advance x z Prior Path D B _);intros;now rewrite(f_equal fst E:memory z=memory x). }
refine(Ycry x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base
Before After _ _ _ D B _ Prior).
all:try(intros;now rewrite(f_equal snd E:globals z=globals x)).
intros;now rewrite(f_equal fst E:memory z=memory x).
- intros site f args Stack Here x body ls rt r z At(Bank & Prior)En Body Flow.
split;[exact(YTY _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
destruct Prior as[(Prior & Path)|Result];[left|now right].
destruct(YCm _ h x ev rec M Fr site f args Stack Here x body ls rt r z At
(conj(proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
split;[|exact(Advance x z Prior Path Dom Byte LowW)].
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(Ycry x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base
Before After _ _ _ Dom Byte LowW Prior).
+ intros k' In;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+ destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(Ybw _ 7 f((proj1(forallb_forall _ _))stack_ws f(YAd f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z r(proj1 Mx)Body).
+ intros key In;destruct En as(vs & _ & Lookup & _).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybw key 7 f((proj1(forallb_forall _ _))Check f(YAd f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z r(proj1 Mx)Body).
- intros x z(site & f & args & body & ls & rt & r & Writer & At & Here & En & Body & Flow)Bank[(Prior & Path)|Result]Keys Words;[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(YcV _ _ _ _(proj1 M)At)as C.
assert(Quiet:Yeu(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
pose proof(YBb h x z ev rec Fr Gap Keys Words(proj1 Bank)(proj2 Bank))as Bz.
destruct(Get x z site args body ls rt v At Here En Body Bank Prior)as((Rz & next & Pl & LocZ & Step) & ReadSnap).
destruct(YjvS h t x z ev rec site args body ls rt o v bs pl rows n bo arr tx log builder msg fence first ws next kb prior kbuf address lo items
Before After M Fr(proj1(proj1(proj1 Bz)))Run Good At Here En Body Rz Pl)as(Rt & Pt & ExitSnap).
split;[|exact(Ycb h x t bs tx Path(Ycb x z t bs tx ReadSnap ExitSnap))].
split;[exact Rt|exists next;exact(conj Pt(conj LocZ Step))]. }
left;destruct(YeGm h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
ws cache prior kbuf address lo items addr base Floor Low Before Buffer After M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior ltac:(intros ->;discriminate Test))as(Data & Step).
exact(conj Data(Ycb h x z bs tx Path Step)).
Qed.
End Qb4S.

Module QcMf.
Import QaO Qa7j QdM QTD QaA QaqX QBl.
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
Import Qig Q3j QjB QvN Q4W QaGY QT Qah Qp7 QaK Qap QaD QaV QQ Qbp Qcf QJ Qac QgK Qb4S Qo7 QN QdO.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Theorem YjvP(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base:
let Post:=fun x=>YdEz x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base in
eval s Yan=Some(ValWord(n2w 84)) ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YbB s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(forall h y r,reached Yz s(Yh guestFn_op_sload)h ->
Yl h=Yl s ->evaluate(Yh guestFn_op_sload,h)=(r,y) ->Yaf r ->
(Post y /\QdM.account_snapshot h y bs tx) /\Ya0 y ev rec) ->
evaluate(Yz,s)=(None,t) ->Post t /\QdM.account_snapshot s t bs tx.
Proof.
intros Post Fetch Ms Fr Gap Low Before After Prefix Handler Run.
set(End:=exists next,Yn8 t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
YsB bs tx msg next /\Yo6 base cache next).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name Ylu ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->End /\QdM.account_snapshot s t bs tx).
assert(KeepQ:forall x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H.
intros Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:Ybs t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items /\Q t /\Ya0 t ev rec).
2:{ destruct Result as(Rt & Qt & _);destruct(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))as(En & Snap);exact(conj(conj Rt En)Snap). }
refine(Y6d Q KeepQ Yz s s t ev rec 84 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9) (reached_root _ _)Fetch Ms Fr Gap Low Before After _ Run).
intros h y r Body Eq Eval Good.
destruct(Handler h y r Body Eq Eval Good)as(((Ry & next & (Py & Cy) & Gaps & Step) & Snap) & Sy).
split;[exact Ry|split;[|exact Sy]].
intros Dm Byte Keys Words.
split.
2:{ pose proof Ry as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(Ycb s h t bs tx(YdM s s h bs tx Eq(Yja s bs tx))_).
refine(Ycb h y t bs tx Snap
(Y3D y t bs pl rows n bo arr tx log builder msg fence first
(YR bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)Dm Byte _)).
intros p _ Last _ _;exact(Words p Last). }
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(Yao _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Ws & _).
pose proof(proj1 Cy)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)). }
exists next;split;[split|exact(conj Gaps Step)].
- apply(YgX y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
pose proof Prefix as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max;intros;apply Words;lia.
- exact(Yxj ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
Qed.
End QcMf.

Module QdGJ.
Import QaO QbnW QdM QTD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QdV QaA Qf8 Qamw QJf QjB Qh0 QaZ7 QvN Q84 QaGd QahW Quw QaQ8 QT QzQ QU Qbd Qdl FirstDirectRows Qt5 Qp7 Qij QaD QQ Qa6 Qbc Qac QbKI QbKJ QN Qaq Qa3 Qaz Qby QDy QaxV Qad Qav.
Import Qb9 Qh5 QayB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Theorem storage_read_prefix {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb prior kbuf address floor items:
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Ybs c bs pl rows n bo arr tx prior log kbuf address builder msg fence first floor items ->88<=w2n ws ->Yb7 c ws bs ->
mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
YfO c tx ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygi c bs addr ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach Yfg c YAo mid /\
evaluate(YAo,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last /\
Ya mid(strlit "addr")addr /\Ygi mid bs addr /\
YbB mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
Yb7 mid ws bs /\
Ybs mid bs pl rows n bo arr tx prior log kbuf address builder msg fence first floor items /\
QdM.account_snapshot c mid bs tx /\Yb1 c mid bs tx msg fence first /\
forall hp,Yo c hp ->exists top,Yo mid top /\w2n hp<=w2n top.
Proof.
intros Low Room Gap After Rows WS Place M Addr Sk Order Links Cache Key Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Rc0 & _) & _).
pose proof(proj1 M)as C.
cbn[Yfg Yh guestFn_get_storage body]in Run.
destruct(YvS Yfg c c t _ _ _ _ _ v(lr0 _ _)Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YDB)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YD8 c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjn c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(YbI _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(Ya x1(strlit "addr")addr);apply Yav;[discriminate|exact Addr].
- pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yhy z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
pose proof(Yaz0 c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(Yhx c c1 bs addr eq_refl Key))as Kz.
assert(Mx:mapped x1)by exact(YP _ _ _ _ Run1 M).
split;[exact(YaSj x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
Rx(Yhx z1 x1 bs addr eq_refl Kz)Mx(YaS _ _ _)Mark)|].
pose proof(YarJ c x1 bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)
G1 D1 B1 U1 Rc0)as Keep.
pose proof(proj2 Keep Links)as Lx.
pose proof(Y0N c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcD c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
destruct(YbJn x1 mid bs tx msg fence first
(YR bs pl rows n bo arr tx log builder fence first)
ltac:(left;left;left;auto)ltac:(left;right;auto)ltac:(right;auto)Mx Rx
(or_introl(active_key_region bs pl rows n bo arr tx log builder)) (proj1 Lx)Order(YaS _ _ _)Mark)
as(_ & Hold & Preserve).
split;[exact(Preserve ws cache kb pl rows n bo arr log builder
(YcD z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz))|].
assert(Buf:YdA c x1(w2n(YE bs))52)by exact U1.
split.
+ refine(YgX c mid ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros a LowA HighA.
transitivity(memory x1 a).
* apply(Hold(n2w 88)(w2n bs+80-88));[left;left;do 5 right;auto|].
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
* apply Buf;left;destruct Order;lia.
+ split.
* exact(YdD5 x1 mid bs pl rows n bo arr tx log builder msg fence first prior kbuf address floor items
Mx After Order(proj1 Lx)
(YDo c x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first floor items
(proj1 Order)Gap After G1 D1 B1 Buf Rows) (YaS _ _ _)Mark).
* split.
1:{ refine(Ycb c x1 mid bs tx _
(YccV x1 mid bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 24 52 56 32) "k" (YE bs)
Rx ltac:(cbn;auto 8)Mx(YaS _ _ _)Mark)).
refine(Y3D c x1 bs pl rows n bo arr tx log builder msg fence first
(YR bs pl rows n bo arr tx log builder fence first)Rc0(fun _ _ W=>W)D1 B1 _).
intros p _ _ _ Safe;apply Buf;specialize(Safe(proj1 Order)Gap);lia. }
split.
2:{ intros hp Hp.
destruct(proj1 Cache)as(h & H & A & Lim & _).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
assert(Hx:Yo x1 hp)by(unfold Yo;change(globals x1)with(globals z1);rewrite G1;exact Hp).
destruct(Y9X(YdR 24 "k")x1 mid hp None ltac:(vm_compute;reflexivity)Mx Hx A Lim Mark Logic.I)as(top & Ptr & _ & Grow & _).
exists top;exact(conj Ptr Grow). }
refine(YeA c x1 mid bs tx msg fence first
(YJG c x1 kb bs pl rows n bo arr tx log builder msg fence first Rc0 Low Room Order G1 D1 B1
(fun a _ _ W=>U1 a W))_).
intros X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY x1 bs tx msg fence first base X Rx RX)as Joined.
apply(Yd4 mid bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
exact(proj1(YbJn x1 mid bs tx msg fence first Ow
ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)
ltac:(left;right;split;reflexivity)Mx Joined
(or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder))) (proj1 Lx)Order(YaS _ _ _)Mark)).
Qed.
End QdGJ.

Module QdGK.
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
Import QcX Qar Qbx Qdp Qaq QbT Qah QaMP Qad Qae QU QZ QaI QY QQ QN QT.
Import QeQ QfL Qa4 Qe2 Qhy Qhg Qdk QI7 Qcb QbW.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Theorem Yjf5 {F}(s t:state 64 F)hp tab size stride lanes a owns key value ret:
Y2r s hp tab size stride a ->Ycar owns tab stride a ->
(forall b n,owns b n ->w2n b+n<=w2n hp) ->
(forall cell,Yct key size cell ->exists b n,owns b n /\YA b n cell) ->
w2n key+size<=dimword 64 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n tab ->
YkQ size ->stride=8*lanes ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
Y2r t stop tab size stride new /\Ycar owns tab stride new.
Proof.
intros(Min & Ak & An & Ao & End & Shape)Sep Bounds Query Fit H A High Base Width Str M T K V Run.
destruct Shape as[(Lay & Head & Empty)|(p & q & Ready & Range & Twice)].
- pose proof(YaGW s t tab(n2w 1)size stride(array_keys a) (array_nodes a) (array_order a) (n2w 0) (YcT a) (Word value)ret M T V
Empty Head ltac:(change(1<=2*array_half a);lia)ltac:(change(0<2*array_half a);lia)Lay Run)as(G & Ready).
exists hp,a;split;[unfold Yo;rewrite G;exact H|].
split;[exact A|split;[lia|split;[|exact Sep]]].
refine(conj Min(conj Ak(conj An(conj Ao(conj End _))))).
right;exists(n2w 1),(n2w 2);split.
+ apply Yca0;[unfold YcT;lia|exact Ready].
+ change(0<2<=2*array_half a /\2=2*1);lia.
- assert(L:YHO s hp tab size stride(Yvl owns tab stride)).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),p,q;exact(conj Sep(conj Ready(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))). }
assert(Post:exists stop,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
YHO t stop tab size stride(Yvl owns tab stride)).
{ eapply Yb1z;[exact L| |exact H|exact A|exact High|exact Base|exact Width|exact Str| |exact M|exact T|exact K|exact V|exact Run].
+ intros ks ns os cap ns' os' Gap Nodes Order b len Hb.
destruct(Gap b len Hb)as(Header & _);pose proof(Bounds b len Hb)as Bound.
split;[exact Header|split;[left;exact Bound|split;left;lia]].
+ intros ks ns os cap pos next Fresh Gap.
pose proof Fresh as(((_ & _ & _ & _ & Small & _) & _) & _).
apply Ycy9;[unfold YkQ in Width;lia|exact Small|exact Fit| |].
* intros cell Kind;destruct(Query cell Kind)as(b & len & Hb & [_ Last]);specialize(Bounds b len Hb);lia.
* intros cell Kind;destruct(Query cell Kind)as(b & len & Hb & Own).
destruct(Gap b len Hb)as(A1 & B & C & D);unfold YbRt.
pose proof(contained_outside _ _ _ _ _ Own A1);pose proof(contained_outside _ _ _ _ _ Own B);
pose proof(contained_outside _ _ _ _ _ Own C);pose proof(contained_outside _ _ _ _ _ Own D);tauto.
}
destruct Post as(stop & P & Al & Span & R).
destruct(Yd3C _ _ _ _ _ _ R)as(new & Contents & S).
exists stop,new;exact(conj P(conj Al(conj Span(conj Contents S)))).
Qed.
End QdGK.

Module Qc68.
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
Import QcX Qar Qbx Qdp Qaq QbT Qah QaMP Qad Qae QU QZ QaI QY QQ QN QT.
Import QaMS QdGK QbW Qcb.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YbVg(hp:word 64)item next:=
forall b len,w2n b+len<=w2n hp ->
(forall c k,YV item c k ->YS b len c k) ->
forall c k,YV next c k ->YS b len c k.

Lemma YfyR hp item:YbVg hp item item.
Proof. intros b len _ D;exact D. Qed.

Lemma YfyQ(hp h:word 64)item next:
w2n hp<=w2n h ->YbVg h item next ->YbVg hp item next.
Proof. intros G Step b len L;exact(Step b len ltac:(lia)). Qed.

 
Theorem YhS7 {F}(s t:state 64 F)hp ws item owns key value ret:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
sourceBase<=w2n ws ->YbR s hp ws item ->Yat owns item ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
Yb5 32(Ya1q ws owns)key ->
Ya s(strlit "t")(Yv item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop arrays,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
YbR t stop ws(Ydt item arrays) /\Yat owns(Ydt item arrays) /\
YbVg hp item(Ydt item arrays) /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M H A Limit Low Cache Away Bounds Query T K V Run.
destruct(Yfjy s t hp ws item owns key value ret M H A Limit Low Cache Away Bounds Query T K V Run)
as(stop & arrays & Ptr & Al & Span & Next & Clear & Keep).
exists stop,arrays;refine(conj Ptr(conj Al(conj Span(conj Next(conj Clear(conj _ Keep)))))).
destruct Cache as(_ & _ & Width & Older & Ready).
destruct Query as(Fit & Cover).
set(regions:=Ya1q ws owns).
assert(Header:YV item(Yv item)88)by(left;auto).
pose proof(proj2(Yc1 s hp item _ _ Ready Header))as Room.
assert(Apart:Yat regions item).
{ intros b len c n[(-> & ->)|Own]Seg;[left|exact(Away b len c n Own Seg)].
pose proof(proj1(Yc1 s hp item _ _ Ready Seg));lia. }
assert(RegionBounds:forall b len,regions b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[(-> & ->)|Own];[unfold sourceBase in Low;lia|exact(Bounds b len Own)]. }
intros b n Before Gap.
set(X:=fun(c:word 64)k=>regions c k \/ (c=b /\k=n)).
assert(Sep:Yat X item).
{ intros c k d j[R|(-> & ->)];[exact(Apart c k d j R)|exact(Gap d j)]. }
destruct Ready as(Base & Key & Wide & Contents).
destruct(Yjf5 s t hp(Yv item)(Yas item)(table_stride item)(table_lanes item)
(table_arrays_at item)X key value ret Contents(proj1(YeZ X item)Sep)
ltac:(intros c k[R|(-> & ->)];[exact(proj2(proj2(RegionBounds c k R)))|exact Before])
ltac:(intros a W;rewrite Width in W;destruct(Cover a W)as(c & k & R & Cell);exists c,k;exact(conj(or_introl R)Cell))
ltac:(now rewrite Width)H A Limit Base Key eq_refl M T K V Run)
as(top & other & _ & _ & _ & New & S).
assert(R:Yay t top(Ydt item other))by exact(conj Base(conj Key(conj Wide New))).
destruct Next as(_ & _ & _ & _ & Actual).
pose proof(Ya6 t stop top(Ydt item arrays)(Ydt item other)
(YaO _ _ _ Actual)(YaO _ _ _ R)eq_refl)as E.
rewrite E;intros c k;exact(proj2(YeZ X(Ydt item other))S b n c k(or_intror(conj eq_refl eq_refl))).
Qed.
End Qc68.

Module QdGL.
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
Import Qbe QaB QlG QY QT QU Qcr QgM FirstDirectRows QBT QQ Qdp QDY Qbjp Qch8 Qao QJ Qag Qaff QN Qaq Qar Qa3 Qad Qa4 Qaw QaQ3 QaMS Qae QcX.
Import QbXU Qc68.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Definition Yddo {F}(t:state 64 F)(hp ws:word 64)item:=
exists stop next,Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\
YbR t stop ws next /\YbVg hp item next.

Lemma Yhkj {F}(x y:state 64 F)hp ws item:
Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->
Yddo x hp ws item ->Yddo y hp ws item.
Proof.
intros E D B(stop & it & P & S & C & Step).
pose proof(f_equal snd E)as Gg;cbn in Gg.
exists stop,it;split;[unfold Yo in *;rewrite Gg;exact P|].
exact(conj S(conj(cache_transfer x y stop ws it E D B C)Step)).
Qed.

Theorem YlTt {F}(e t:state 64 F)root hp fp sp ws item owns v:
mapped e ->Ya e(strlit "root")root ->YbR e hp ws item ->YaL e hp fp sp ->YbK hp fp sp ->
w2n hp<=w2n Yy ->sourceBase<=w2n ws ->Yat owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
Yb5 32(Ya1q ws owns)root ->
evaluate(Yh guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->
Yddo t hp ws item.
Proof.
intros M Hr Cache P O Lim Ws Ap Bound Key Run.
destruct trie_tables as(Tdec & Tset & Rget).
unfold guestFn_ws_storage_trie in Run;cbn[Yh]in Run.
destruct(Ybp8 _ _ _ _ e t _ Run ltac:(discriminate))as(val & u & Ev & _ & Run1 & Et).
rewrite(ws_slot_eval e hp ws item Cache)in Ev;injection Ev as <-.
set(e1:=set_var(strlit "t")(ValWord(Yv item))e)in *.
destruct(Y8W _ _ _ _ _ e1 u v Run1)as(b1 & ls1 & rt1 & mv & mid & last & En1 & G1 & Edge1 & Tail1 & Eu).
destruct(FirstDirectRows.reader_entry e1 mid(strlit "htab_get")_ _ _ _ _(proj1 M)Rget En1 G1)as(Mm1 & Gm1 & Dm1 & Bm1 & Cm1).
lazymatch type of Tail1 with evaluate(_,?st0)=_=>set(n1:=st0)in * end.
assert(Mn1:Yx n1=Yx e)by(unfold n1,Yx;cbn;rewrite Mm1,Gm1;reflexivity).
assert(Dn1:memaddrs n1=memaddrs e)by exact Dm1.
assert(Bn1:be n1=be e)by exact Bm1.
assert(Cn1:code n1=Yi)by exact Cm1.
assert(Base:Yddo e hp ws item).
{ exists hp,item;split;[exact(proj1 P)|split;[lia|split;[exact Cache|apply YfyR]]]. }
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(Yf6(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
destruct(evaluate_invariants _ _ _ _ B1)as(Du1 & _ & Bu1 & _).
subst t u;apply(Yhkj e);[unfold Yx in *;cbn;rewrite Du;exact Mn1|cbn;rewrite Du1;exact Dn1|cbn;rewrite Bu1;exact Bn1|exact Base].
- assert(Eu1:u1=n1).
{ revert B1;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval n1(Cmp _ _ _))as[x|];[destruct x;try match goal with w:word_lab _ _ |-_=>destruct w end|];try(intros B;injection B as E0 _;discriminate E0).
match goal with|-match ?w with Word _=>_ end=_ ->_=>destruct w end.
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end;rewrite evaluate_eqn;cbn[evaluate_body];[|intros B;injection B as <-;reflexivity].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros B;try discriminate B. }
subst u1.
destruct(Y8W _ _ _ _ _ n1 last v Tail1)as(b2 & ls2 & rt2 & nv & mid2 & last2 & En2 & G2 & Edge2 & Tail2 & Elast).
destruct(Ydi n1(strlit "decode_witness_to_mpt")_ b2 ls2 rt2 _ _ _ 1%nat(strlit "root_hash")(Var Local(strlit "root"))Cn1 En2 Tdec eq_refl eq_refl)
as(o2 & Eb2 & _ & _);subst b2.
set(e2:=set_locals ls2(dec_clock n1))in *.
assert(Me2:mapped e2)by(split;[exact Cn1|change(memaddrs n1=ordinaryDomain);rewrite Dn1;exact(proj2 M)]).
assert(Ge2:globals e2=globals e)by exact(f_equal snd Mn1).
assert(P2:YaL e2 hp fp sp)by(unfold YaL in *;rewrite Ge2;exact P).
assert(Cache2:YbR e2 hp ws item)by exact(cache_transfer e e2 hp ws item Mn1 Dn1 Bn1 Cache).
destruct(YcNJ e2 mid2 hp fp sp ws item nv Me2 P2 O Ws Cache2 G2)as(stop & Pstop & Span & CacheM).
destruct(YeTZ e2 mid2 hp fp sp nv Me2 P2 O G2)as(stop' & Pstop' & Al & _).
assert(Es:stop'=stop)by(unfold Yo in *;rewrite Pstop in Pstop';injection Pstop' as ->;reflexivity).
subst stop'.
pose proof(YP _ e2 _ _ G2 Me2)as Mm2.
lazymatch type of Tail2 with evaluate(_,?st0)=_=>set(n2:=st0)in * end.
assert(Cn2:code n2=Yi)by exact(proj1 Mm2).
pose proof(fun Hf=>YaB _ _ n2 last2 v Hf Tail2)as RS;destruct(RS eq_refl)as(u3 & Dc & Rt).
destruct(call_none _ _ n2 u3 Dc)as(b3 & ls3 & rt3 & v3 & z3 & En3 & Run3 & Eu3).
destruct(Ydi n2(strlit "htab_set")_ b3 ls3 rt3 _ _ _ 0%nat(strlit "t")(Var Local(strlit "t"))Cn2 En3 Tset eq_refl eq_refl)
as(ot & Eb3 & Eot & Hot);subst b3.
destruct(Ydi n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 1%nat(strlit "key")(Var Local(strlit "root"))Cn2 En3 Tset eq_refl eq_refl)
as(ok & _ & Eok & Hok).
destruct(Ydi n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 2%nat(strlit "value")(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 1)])Cn2 En3 Tset eq_refl eq_refl)
as(ov & _ & _ & Hov).
assert(Lt:FLOOKUP(locals n2)(strlit "t")=Some(ValWord(Yv item))).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;reflexivity. }
assert(Lr0:FLOOKUP(locals n2)(strlit "root")=Some(ValWord root)).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;exact Hr. }
cbn[eval lookup_kvar]in Eot,Eok;rewrite Lt in Eot;rewrite Lr0 in Eok;injection Eot as <-;injection Eok as <-.
set(e3:=set_locals ls3(dec_clock n2))in *.
assert(Me3:mapped e3)by exact Mm2.
assert(Cache3:YbR e3 stop ws item)by exact(cache_transfer mid2 e3 stop ws item eq_refl eq_refl eq_refl CacheM).
assert(P3:Yo e3 stop)by exact Pstop.
assert(Bound3:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n stop)
by(intros b len Ob;destruct(Bound b len Ob)as(X1 & X2 & X3);repeat split;lia).
destruct(YhS7 e3 z3 stop ws item owns root ov v3 Me3 P3 Al(proj2 Span)Ws Cache3 Ap Bound3 Key Hot Hok Hov Run3)
as(stop3 & arrays & P3' & Al3 & Span3 & CacheZ & _ & Step & _).
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(Yf6(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(YP _ e3 _ _ Run3 Me3)))Rt)as Dr end.
destruct(evaluate_invariants _ _ _ _ Rt)as(Dr1 & _ & Br1 & _).
subst t u last u3.
apply(Yhkj z3);[unfold Yx in *;cbn;rewrite Dr;reflexivity|cbn;rewrite Dr1;reflexivity|cbn;rewrite Br1;reflexivity|].
exists stop3,(Ydt item arrays);split;[exact P3'|split;[lia|exact(conj CacheZ(YfyQ hp stop item _(proj1 Span)Step))]].
Qed.
End QdGL.

Module QdGM.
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
Import QaKE QbJX Qbgh QbOC QbJY Qcaa Qctc Qah QSM Qau QaK Qaj Qai QcL QXN Qcn Qac Qaff Qcm Qaa QG QaAi.
Import Qck5.
Import Qbx QU Qan QbY QQ Qab Qctb QaU5 QJ QN Qar Qanc Qcta QbaX Qad Qaw Qae QcX QbXU.
Import QbT Qdp QaMS Qaq.
Import QbTT QdGL Qc68.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YkkM {F}(s e t:state 64 F)hp fp sp lo hi ws nib empty code_hash item v:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
YbY s Yc3 Yc2 YF ->
Y1N s ws lo hi ->w2n YF<=w2n ws ->
FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->
88<=lo ->hi<=w2n ws ->w2n ws<=w2n hp ->
88<=w2n empty ->w2n empty+32<=w2n ws ->
reached Yxk s Yvb e ->
Y7 e ->(exists h,Yo e h /\w2n hp<=w2n h /\YbR e h ws item) ->
evaluate(Yvb,e)=(Some(panSem.Return v),t) ->
Yddo t hp ws item.
Proof.
intros M A O Layout Forest Floor Nib Room Default Hash Lo Hi Ws EL EH Into
(h & f & p & Ar & Ord) (h' & P & Span & C)Run.
unfold Yo in P;rewrite(proj1 Ar)in P;injection P as <-.
pose proof(YdN5 s hp ws nib lo hi M(proj1 A)
(proj1(proj2 O))Layout Forest Floor Nib Room)as Leaf.
destruct(Yd2P s e hp fp sp lo hi ws empty code_hash M A O ltac:(lia)
Default Hash Leaf Lo Hi EL EH Into)as(root & R & L & U).
assert(Low:sourceBase<=w2n ws)by(change(2701132496<=w2n ws)in Floor;unfold sourceBase;lia).
set(X:=fun(b:word 64)len=>b=n2w 88 /\len=w2n ws+40-88).
pose proof C as(_ & _ & _ & Before & Ready).
assert(Apart:Yat X item).
{ intros b len c k(-> & ->)Sg;left;pose proof(proj1(Yc1 e h item c k Ready Sg)).
change(w2n(n2w 88:word 64))with 88;lia. }
assert(Valid:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros b len(-> & ->).
pose proof(proj2(Yc1 e h item _ _ Ready(or_introl(conj eq_refl eq_refl)))).
change(w2n(n2w 88:word 64))with 88;lia. }
assert(Query:Yb5 32(Ya1q ws X)root).
{ assert(Fit:w2n root+32<=dimword 64)by(pose proof(w2n_lt ws);lia).
split;[exact Fit|intros a(j & J & ->)].
exists(n2w 88),(w2n ws+40-88);split;[right;split;reflexivity|].
unfold YA;rewrite(Ynn root 32 j Fit J).
change(w2n(n2w 88:word 64))with 88.
assert(First:11<=(w2n root+j)/8)by(change(88/8<=(w2n root+j)/8);apply N.Div0.div_le_mono;lia).
pose proof(N.div_mod(w2n root+j)8 ltac:(discriminate));lia. }
destruct(YlTt e t root h f p ws item X v(path_mapped _ _ _ _ M Into)R C Ar Ord
(proj1(proj2 Ord))Low Apart Valid Query Run)as(top & next & Ptr & Grow & Cache & Step).
exists top,next;split;[exact Ptr|split;[lia|exact(conj Cache(YfyQ hp h item next Span Step))]].
Qed.

Theorem Yiw6 input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
reached QG.entry_call start main sys ->reached main sys Yxk s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->YbR s hp ws item ->
YaL s hp fp sp ->YbK hp fp sp ->
YbY s Yc3 Yc2 YF ->
Y1N s ws lo hi ->
FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->
88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->
evaluate(Yxk,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,Yo t top /\YbR t top ws next /\YbVg hp item next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YcEj s t ret(proj1 Ms)Run)as(x & z & v & Read & Frame & Get & Cases).
assert(H:Yo x hp)by(change(Yo(Yl x)hp);rewrite Frame;exact(proj1 A)).
destruct(Yepq input ctxt s0 k sys x z lower hp hp ws item v D Sys
(Yn _ _ _ _ _ _ At Read)U P H(conj(N.le_refl _)(proj1(proj2 O)))Work(Yv3 s x hp ws item Frame WC)Get
(N.le_trans _ _ _ Time(Y6R _ _ _ _ _ _ _ _ Read Run Get)))as(h & Hz & Bz & Cz & _).
destruct Cases as[Done|(e & y & u & last & out & Into & Entry & Call & Site & Next & Body & Exit)].
- exists h,item;split;[change(Yo(Yl t)h);rewrite Done;exact Hz|exact(conj(Yv3 z t h ws item Done Cz)(YfyR hp item))].
- assert(Ae:Y7 e).
{ refine(YkX Yafi start e Yvb lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)
eq_refl eq_refl _ _ _ M(Yad _ _ _ D)U P _(Yn _ _ _ _ _ _ Root Into)_).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Y6R _ _ _ _ _ _ _ _ Into Run Call)(evaluate_clock _ _ _ _ Call))). }
assert(W:w2n ws<=w2n hp).
{ destruct WC as(_ & _ & _ & Weak & Ready).
pose proof(proj2(Yc1 s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia. }
assert(He:Yo e h)by(change(Yo(Yl e)h);rewrite Entry;exact Hz).
destruct(YkkM s e y hp fp sp lo hi ws nib empty code_hash item out Ms A O Layout Forest(proj1 Work)
Nib Room Default Hash Lo Hi W EL EH Into Ae(ex_intro _ h(conj He(conj(proj1 Bz)(Yv3 z e h ws item Entry Cz))))
Call)as(top & next & Hy & Grow & Cy & Away).
assert(Hu:Yo u top)by(change(Yo(Yl u)top);rewrite Next;exact Hy).
destruct(YfRa input ctxt s0 k sys u last lower top ws next ret D Sys(Yn _ _ _ _ _ _ At Site)U P Work Hu(proj2 Grow)(Yv3 y u top ws next Next Cy)Body
(N.le_trans _ _ _ Time(Y6R _ _ _ _ _ _ _ _ Site Run Body)))as(fin & Hf & Cf).
exists fin,next;split;[change(Yo(Yl t)fin);rewrite Exit;exact Hf|exact(conj(Yv3 last t fin ws next Exit Cf)Away)].
Qed.

Theorem Yivu input ctxt s0 k sys s t lower hp ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
reached QG.entry_call start main sys ->reached main sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->Yo s hp ->YbR s hp ws item ->
YakV s ws ->
evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,Yo t top /\YbR t top ws next /\YbVg hp item next.
Proof.
intros D start main Sys At U P Work H WC((h & fp & sp & A & O) & Layout & lo & hi & empty & code_hash & Forest & Default & Hash & Lo & Hi & EL & EH)Run Time.
unfold Yo in H.
assert(Same:h=hp)by(unfold YaL in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_ & _ & _ & nib & K & Room).
pose proof(YafL input ctxt s0 k sys Yck s D Sys At)as Eq.
destruct(Y8W _ _ _ _ _ s t ret Run)as(b & ls & rt & v & z & last & En & Get & Edge & Tail & Exit).
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(Yxk,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs & _ & L & _);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in *.
assert(Path:reached Yck s Yxk e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(Y6R _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:Y1N e ws lo hi).
{ apply(Yb7m s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(Yiw6 input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item v D Sys
(Yn _ _ _ _ _ _ At Path)U P Work(Yv3 s e hp ws item eq_refl WC)A O Layout Fe
(eq_trans Eq K)Room Default Hash Lo Hi EL EH Get Cut)as(top & next & Ptr & Ready & Away).
assert(Frame:Yl t=Yl z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;reflexivity. }
exists top,next;split;[change(Yo(Yl t)top);rewrite Frame;exact Ptr|split;[exact(Yv3 z t top ws next Frame Ready)|exact Away]].
Qed.
End QdGM.

Module QdGN.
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
Import QYI QcH Qh0 Qf3 Q4W Qbgh QaK QdL Qa6 Qai QXN QJ Qcn QgK QbY2 Qo7 QbTT QN Qaq Qar QG Qad.
Import QdGM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiwI input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
let tables:=(old++fresh)++warm in let X:=Ye03 bs tx msg kb tables in
reached QG.entry_call start Yz sys ->reached Yz sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n ws<=w2n msg ->Yah bs tx ->
YaA s ws item ->Yamg ws item bs ->
(forall b len,YnD ws item b len ->YS b len kb 32) ->
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall r,List.In r tables ->Yat(YnD ws item)r) ->
YakV s ws ->YsB bs tx msg item ->
w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->
evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yb7 s ws bs ->
exists next,Yn8 t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
YsB bs tx msg next /\Yo6 hp item next.
Proof.
intros D start tables X Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time Place.
destruct(Yepp input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret
D Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time)as(_ & next & Gap & Keep & Cache).
exists next;split;[exact(conj(Keep Place)Cache)|split;[exact Gap|]].
destruct Live as(h & H & _ & _ & Min & Ready).
pose proof(proj1 Lay)as Ptr;unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(Yivu input ctxt s0 fuel sys s t lower hp ws item ret
D Sys At U P Work Ptr Ready Reader Run Time)as(top & other & Pt & New & Apart).
pose proof Cache as((hp' & Ptr' & Al & Max & _) & _).
unfold Yo in Pt,Ptr';rewrite Pt in Ptr';injection Ptr' as <-.
assert(Curr:YaA t ws other)by(exists top;exact(conj Pt(conj Al(conj Max(conj Min New))))).
destruct(live_cache_unique t ws next ws other(proj1 Cache)Curr)as(_ & ->).
intros b len _ _ Bound;exact(Apart b len Bound).
Qed.
End QdGN.

Module QcwD.
Import QaqX QdM QZ QY.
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
Import QbOX QaBF Q4W QaLN Qbzj Qbgh QcA Qah QSM Qau QaOF Qan Qp7 QaK Qaj QaD QfE Qj8 QQ Qa6 Qab Qai QXN Qao QJ Qcn QaMo QgK QdGN Qo7 QbTT Qcm Qaa Qbf QN Qaq Qar QG Qad.
Import Qb9 QdL.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem YiwH input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first ret prior kbuf address lo inner:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
reached QG.entry_call start Yz sys ->reached Yz sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n ws<=w2n bs ->
Yah bs tx ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yn8 s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YsB bs tx msg item ->YakV s ws ->
Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo inner ->
(forall c k,YV item c k ->YS log YH c k) ->
(forall r,List.In r inner ->Yat(YV item)r) ->
evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(QdM.account_snapshot s t bs tx /\Yb1 s t bs tx msg fence first /\Ybs t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo inner) /\
exists next,Yn8 t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
YsB bs tx msg next /\forall hp,Yo s hp ->Yo6 hp item next.
Proof.
intros D start Sys At U P Work WS Order K88 KB Before After
(Place & Live & Key & Kb & hp & old & fresh & warm & Lay & Sep)Loc Reader Rows Journal ClearInner Run Time.
pose proof Lay as(H & Align & Limit & BT & TF & FM & MF & FH & _).
split.
2:{ destruct(YiwI input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret
D Sys At U P Work ltac:(lia)Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time Place)as(next & Post & Gaps & Step).
exists next;split;[exact Post|split;[exact Gaps|]].
intros h0 P0;unfold Yo in H,P0;rewrite H in P0;injection P0 as <-;exact Step. }
destruct Live as(h & Ptr & _ & _ & Min & WC).
set(tables:=inner++(old++fresh)++warm)in *.
set(X:=Ye6J bs tx msg log tables)in *.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(proj1(Ext hp old fresh warm Lay))as Group.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Sponge & _ & _ & nib & K & Space).
pose proof(YafL input ctxt s0 fuel sys Yck s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(Fit:forall b len,X b len ->w2n bs<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & Sg)]]]|(-> & ->)];try solve[lia].
2:{ change(YH)with 16777216;change(YH)with 16777216 in After;lia. }
pose proof(YaoZ s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base & _ & Stride & Ready) & _).
pose proof(Ycu s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Width:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len I;specialize(Fit b len I);change(w2n YF)with 2701132496 in Sponge;lia. }
assert(Clear:Yat X item).
{ intros b len c k[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & Part)]]]|(-> & ->)]Seg.
- destruct(proj1(Loc c k Seg));destruct Order;unfold YS;lia.
- exact(proj1(proj2(Loc c k Seg))).
- exact(proj2(proj2(Loc c k Seg))).
- unfold tables in I;apply in_app_or in I as[I|I].
+ destruct(ClearInner r I c k b len Seg Part);[right|left];assumption.
+ destruct(Sep r I c k b len(or_intror Seg)Part);[right|left];assumption.
- exact(Journal c k Seg). }
destruct(Ydsn input ctxt s0 fuel sys s t lower hp ws item X ret D Sys At U P Work H WC Reader Clear Width Run Time)
as(stop & next & Top & Ready & Away & Keep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:Yf4 s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(Yck,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other & Ptr & _ & _ & Al).
unfold Yo in Top;rewrite Top in Ptr;injection Ptr as <-.
assert(Names:forall k,List.In k YaEz ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.QaLN.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(Yao _ _ Closed(Yck,s)(proj1 Ms)AtKey _ _ Run). }
pose proof(Names(strlit "bs") (or_introl eq_refl))as Bs.
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
destruct(Yhk Yck s t(w2n hp)ret Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q & Q & Span).
unfold Yo in Q;rewrite Top in Q;injection Q as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Counters:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name I;apply Names;destruct I as[<-|[<-|[<-|[]]]];unfold YaEz;cbn[List.In];tauto. }
assert(Cells:forall a,Y5W bs tx msg log tables a ->memory t a=memory s a).
{
assert(Frame:forall b len a,X b len ->YA b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(Fit b len I).
refine(Keep b len a I Cell _ _);unfold YA in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as <-;lia. }
intros a[[C|[C|[C|(r & b & len & I & Sg & C)]]]|C].
+ apply(Frame bs 80 a);[left;left;auto|exact C].
+ apply(Frame tx 72 a);[left;right;left;auto|exact C].
+ apply(Frame msg 176 a);[left;right;right;left;auto|exact C].
+ apply(Frame b len a);[left;do 3 right;exists r;auto|exact C].
+ apply(Frame log YH a);[right;auto|exact C].
}
assert(KeepLayout:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a A;apply Cells;left.
destruct A as[Part|[Part|[Part|(r & b & len & I & Sg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now right|exact(conj Sg Cell)]. }
split.
{ pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & _).
refine(Ydaa s t bs tx hp old Dom Byte Bl _ _).
- intros i J;unfold Yj;apply KeepLayout;left.
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros row Member.
assert(InGroup:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
split;[exact(proj1(proj1 Group row(in_or_app _ _ _(or_intror InGroup))))|].
intros b len a Part Cell;apply KeepLayout;right;right;right;exists row,b,len;auto. }
split;[exact(YXT s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay Top Al Span Bs Ts Dom Byte KeepLayout)|].
exact(YclP s t stop bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp old fresh warm inner
Rows Lay After Dom Byte Counters Bs Ts Cells Top Al Span).
Qed.
End QcwD.

Module QclS.
Import QbgQ QdM QfY.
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
Import QJf QjB Qh0 QvN Qa24 Q4W Q84 QbeH QbeG QCE QahW Qa4i QT QU Qp7 QaK Qaj QaD QQ Qa6 Qab Qai QXN Qaf QJ QaW Qcn Qac QgK Qcb1 Qcb2 QcwD Qo7 Qcm QaG QN Qaq Qar QG Qad.
Import Qb9 Qh5 QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yhct body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v prior kbuf address low inner:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(body=Yh guestFn_get_storage_original \/body=YAo) ->
reached QG.entry_call start Yz sys ->
reached Yz sys body c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yb7 c ws bs ->YsB bs tx msg item ->Yah bs tx ->
Ygi c bs addr ->Ya c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+32<=w2n bs ->
Ybs c bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner ->
(forall u len,YV item u len ->YS log YH u len) ->
(forall r,List.In r inner ->Yat(YV item)r) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->
QdM.account_snapshot c t bs tx /\
Yb1 c t bs tx msg fence first /\
Ybs t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner /\
exists next,Yn8 t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
YsB bs tx msg next /\forall hp,Yo c hp ->Yo6 hp item next.
Proof.
intros D start Choice Sys At U P Work WS B L Cache Placed Loc Order Key Addr K88 KB Rows Log Sep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(PathCases:Yl t=Yl c \/exists en fin before last rv,
reached Yz sys(Yh guestFn_record_pre_state_read)en /\Yl en=Yl c /\Ya en(strlit "addr")addr /\
evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
Yl before=Yl fin /\Ya before(strlit "addr")addr /\
reached Yz sys Yck before /\evaluate(Yck,before)=(Some(panSem.Return v),last) /\Yl t=Yl last).
{ destruct Choice as[->| ->].
- exact(YYe _ sys c t addr v At(YN _ _(proj1 Ms)_ _ At)Addr Run).
- exact(Yaey _ sys c t addr v At(YN _ _(proj1 Ms)_ _ At)Addr Run). }
destruct PathCases
as[E|(mark & marked & before & done_ & val & AtMark & Entry & A & Write & Next & _ & Path & Read & Exit)].
- split;[exact(YdM c c t bs tx E(Yja c bs tx))|].
split;[exact(Ya1 c t bs tx msg fence first E)|].
split;[exact(YcK c t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L E Rows)|].
exists item;split;[exact(YrP c t ws item kb bs pl rows n bo arr tx log builder msg fence first E(conj Placed Cache))|].
split;[exact Loc|intros hp H q len _ _ _ Clear;exact Clear].
- pose proof(path_mapped _ _ _ _ Ms AtMark)as Mm.
pose proof(Yhx c mark bs addr Entry Key)as Rk.
pose proof(Y0b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val
(YcD c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)Rk Mm A Write)as Ck.
pose proof(YcD marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
destruct(YdJr c mark marked before ws item kb bs pl rows n bo arr tx log builder msg fence first addr val
Cache Placed Mm Entry A Write Next Cb)as(lo & hi & Minimum & Bound & Forest).
assert(Time:lower<=clock done_).
{ pose proof(YaN _ _ _ _ Path)as Time;rewrite Read in Time;exact(N.le_trans _ _ _ Cut Time). }
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Read)).
pose proof(Ydsv input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
assert(RowsB:Ybs before bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner).
{
apply(YcK marked before bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Next).
exact(proj2(YdPM mark marked bs pl rows n bo arr tx log builder msg fence first prior kbuf address low inner addr val
Mm L Rk(YcK c mark bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Entry Rows)A Write)).
}
assert(Place:Yb7 before ws bs).
{
apply(YgX c before ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
assert(R:Yak mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(YcD c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
as(_ & _ & _ & h0 & o0 & f0 & w0 & Lay0 & _);exists h0,o0,f0,w0;exact Lay0. }
pose proof(YeNx mark marked bs pl rows n bo arr tx log builder msg fence first addr val Mm R A Write)as Keep.
pose proof Work as(Sponge & _);change(2701132496<=w2n ws)in Sponge.
intros a La Ua;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal(@memory 64 _)Entry:memory mark=memory c).
}
destruct(YiwH input ctxt s0 k sys before done_ lower ws item kb bs pl rows n bo arr tx log builder msg fence first v prior kbuf address low inner
D Sys Path U P Work WS Order K88 KB B L(conj Place Cb)Loc Ready RowsB Log Sep Read Time)
as((AfterMark & Resume & Rt) & next & Pc & Gaps & Grow).
split.
{ pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM0 & _) & _).
refine(YdM c done_ t bs tx Exit _).
refine(Ycb c before done_ bs tx _ AfterMark).
refine(YdM c marked before bs tx Next _).
refine(Ycb c mark marked bs tx
(YdM c c mark bs tx Entry(Yja c bs tx))_).
refine(Ycse mark marked bs pl rows n bo arr tx log builder msg fence first addr val
(Ycd c mark _ _ _ _ _ _ _ _ _ _ _ _ Entry RM0)_ Mm A Write).
destruct Rk as(h0 & row & Hp0 & Slot0 & R0 & Size0 & [(Hi & Fit0)|Resident]).
- left;left;split;[exists h0,row;auto|rewrite Size0 in Fit0;auto].
- right;exists h0,row;auto 6. }
split.
{ refine(YeA c mark t bs tx msg fence first
(Ya1 c mark bs tx msg fence first Entry)_).
refine(YeA mark marked t bs tx msg fence first _
(YeA marked before t bs tx msg fence first
(Ya1 marked before bs tx msg fence first Next)
(YeA before done_ t bs tx msg fence first Resume
(Ya1 done_ t bs tx msg fence first Exit)))).
destruct(YcD c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
as(_ & _ & _ & h0 & o0 & f0 & w0 & Lay0 & _).
assert(Tables:Yak mark bs pl rows n bo arr tx log builder msg fence first)
by(exists h0,o0,f0,w0;exact Lay0).
intros X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY mark bs tx msg fence first base X Tables RX)as Joined.
apply(Yd4 marked bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
exact(proj1(YcxK mark marked bs tx msg fence first addr val Ow Mm Rk A Write Joined
ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)
ltac:(left;right;split;reflexivity))). }
split;[exact(YcK done_ t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Exit Rt)|].
exists next;split;[exact(YrP done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first Exit Pc)|].
split;[exact Gaps|].
intros hp H.
destruct(proj1 Cache)as(h0 & Hp & _ & Limit & _).
unfold Yo in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Init:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite Entry;exact H).
destruct(Yhk(Yh guestFn_record_pre_state_read)mark marked(w2n hp)val(proj1 Mm)eq_refl eq_refl eq_refl
(ex_intro _ hp(conj Init(conj(N.le_refl _)Limit)))Write)as(top & Ptr & BoundTop).
assert(Top:Yo before top)by(change(Yo(Yl before)top);rewrite Next;exact Ptr).
intros u len Lo Sz Fit;exact(Grow top Top u len Lo Sz ltac:(lia)).
Qed.
End QclS.

Module QbAr.
Import QbgQ QdM QfY.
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
Import QjB Qh0 Q4W Q84 QCE QahW Quw QU Qp7 QaK Qaj QaD QQ Qa6 Qab Qai QJ Qcn QgK Qo7 QdGJ QclS Qaa QN Qaq Qar Qa3 QG Qaz Qby Qad.
Import Qb9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YdZA input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v prior kbuf address low inner:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let body:=Yfg in
reached QG.entry_call start Yz sys ->
reached Yz sys body c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yb7 c ws bs ->YsB bs tx msg item ->Yah bs tx ->
Ygi c bs addr ->Ya c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n(YE bs)+64<=w2n log ->YfO c tx ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
Ybs c bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner ->
(forall u len,YV item u len ->YS log YH u len) ->
(forall r,List.In r inner ->Yat(YV item)r) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->
QdM.account_snapshot c t bs tx /\
Yb1 c t bs tx msg fence first /\
Ybs t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner /\
exists next,Yn8 t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
YsB bs tx msg next /\forall hp,Yo c hp ->Yo6 hp item next.
Proof.
intros D start body Sys At U P Work WS B L Cache Placed Loc Order Key Addr K88 KB Gap Links Sk Rows Log Sep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)as Mc.
assert(W88:88<=w2n ws)by(pose proof Work as(Sponge & _);change(2701132496<=w2n ws)in Sponge;lia).
destruct(storage_read_prefix c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb prior kbuf address low inner
K88 KB Gap L Rows W88 Placed Mc Addr Sk Order Links Cache Key Run)
as(mid & last & Lex & End & Exit & Arg & Readable & Prefix & Place & R & FromKey & Early & Grow).
destruct(Yhct YAo input ctxt s0 k lower sys mid last bs pl rows n bo arr tx log builder msg fence first kb addr ws item v prior kbuf address low inner
D(or_intror eq_refl)Sys(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Lex))U P Work WS B L Prefix Place Loc Order Readable Arg K88 ltac:(lia)
R Log Sep End Cut)as(FromRead & Late & Last & post & Pc & Gaps & Step).
split;[exact(YdM c last t bs tx Exit(Ycb c mid last bs tx FromKey FromRead))|].
split;[exact(YeA c mid t bs tx msg fence first Early
(YeA mid last t bs tx msg fence first Late
(Ya1 last t bs tx msg fence first Exit)))|].
split;[exact(YcK last t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Exit Last)|].
exists post;split;[exact(YrP last t ws post kb bs pl rows n bo arr tx log builder msg fence first Exit Pc)|].
split;[exact Gaps|].
intros hp H b len Low Sz Bound;destruct(Grow hp H)as(top & Ptr & Le).
exact(Step top Ptr b len Low Sz ltac:(lia)).
Qed.
End QbAr.

Module QcMg.
Import QaO Qa7j QdM QTD QaA QaqX QBl.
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
Import QGw Q4W Q84 QaUx QaIr Qbwx QCE Qiw QY QT QaK Qap QaD QaV QeP Qj9 QdN QQ Qa6 Qai QJ Qcn QgK Qb4S QbZh QbAr Qaa QN Qaq Qar Qa3 QG Qaz Qby.
Import Qan5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YjvU input ctxt s0 k lower sys h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
ws cache prior kbuf address lo items addr base cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys(Yh guestFn_op_sload)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n ws<=w2n bs ->
lower<=clock(snd(evaluate(Yz,sys))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word addr ->
(forall u len,YV cache u len ->YS log YH u len) ->
(forall r,List.In r items ->Yat(YV cache)r) ->
let P:=fun x=>YbgR x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
let Post:=fun x=>YdEz x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base in
w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
YsB bs tx msg cache ->P h ->
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yah bs tx ->YNs h rec bs pl rows n bo arr tx log builder msg fence first ev ->
qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(o,t) ->Yaf o ->Post t /\QdM.account_snapshot h t bs tx.
Proof.
intros D start Sys At U Pair Work WS Cut Safe Ptr Cell Sep Inner P Post Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames Q Run Good.
refine(YjvL h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o ws cache prior kbuf address lo items addr base
Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames _ Q Run Good).
intros x z site args body ls rt v Lex Here En Body _(Rows & Pl & Marks & Read & hp & H & Bound).
pose proof(proj2(Ya9L h x(fun _=>True)site args(proj1 M)Logic.I
ltac:(unfold YlA;intros;exact Logic.I)Lex Here))as ->.
pose proof(proj1 Links)as(top & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n top<=scratchStart)in Lim;lia).
pose proof(Ya9N h x ev cm addr kb M Fr Ev Kb Fit Safe Ptr Cell Lex)as Target.
destruct(YaRR x addr args body ls rt(YcV _ _ _ _(proj1 M)Lex)Target Here En)as(-> & Arg).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Hit.
destruct(YrP x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pl)as(Place & Prefix).
destruct(YdZA input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first kb addr ws cache v prior kbuf address lo items
D Sys(Yn _ _ _ _ _ _ At Hit)U Pair Work WS Before After Prefix Place Loc Order
(Yhx x c bs addr eq_refl Read)Arg Lo Hi Buffer(proj2(Ygl x c tx msg eq_refl)Marks)
(All _ _(Yac _ _ _ _ Lex))
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rows)
Sep Inner Body Cut)as(Snap & _ & Rz & next & Pc & Gaps & Step).
split;[|exact(Ycb x c z bs tx
(YdM x x c bs tx eq_refl(Yja x bs tx))Snap)].
split;[exact Rz|exists next;split;[exact Pc|split;[exact Gaps|]]].
intros p len Min Size End;exact(Step hp H p len Min Size ltac:(lia)).
Qed.
End QcMg.

Module Qc69.
Import QaO Qa7j QdM QTD QaA QaqX QBl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QGw Q4W Q84 QeD QCE Quw QY QT Qah QlJ QvU QaJl QR6 Qfq QeJ Qp7 QaK Qap QbQ Qaj Qba QuH QGB QaD Qj9 Qsb QaTW QdN QQ Qab Qai Qc8 QJ Qcn Qac Qag QgK Qb4S QcMf QcMg QaAs QP7 Qo7 Qaa QN Qaq Qar QG Qaz Qby Qad QcC.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Local Example load_keeps_bs:keeps_key(strlit "bs")Ydm Yz=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ygka input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b
ws cache kb prior kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 84)) ->
evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->
YG ev ->w2n rec+104<=w2n ev ->YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->Yab s ev ->
Ykh s bs pl rows n bo arr tx log builder msg fence first ->
Yau s ->Ycx bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yba start ws ->w2n ws<=w2n bs ->w2n kb+128<=w2n ws ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yn8 s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items ->
YsB bs tx msg cache ->
(forall u len,YV cache u len ->YS log YH u len) ->
(forall r,List.In r items ->Yat(YV cache)r) ->
QdM.account_snapshot s t bs tx /\Ybs t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items /\
exists next,Yn8 t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
YsB bs tx msg next /\forall base,Yo s base ->Yo6 base cache next.
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Buf Owner Links Target Kb Work WS Floor Before Buffer After Pl Rows Loc Sep Inner.
destruct(YaDx input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site L Owner)as(Head & _).
pose proof X as(St & _ & Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb0 & Lo & Al & B & Key & Space).
unfold QR6.Yd2 in Key;rewrite Kb in Key;injection Key as <-.
rename Kb into Key.
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YaqT input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(YaqS input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached Yz s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u R.
destruct(Ylm input ctxt s0 k s p u D Site R)as(block & B & K).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as <-;exact K. }

assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
pose proof(Yu5 s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)
as(cm & addr & Ptr & Cell & Safe & Read).
destruct(Links bs tx Bs Ts)as(_ & Marks & _).
assert(Re:YfO s tx)by(split;apply Marks;cbn;tauto).
assert(Result:YdEz t bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items hp /\QdM.account_snapshot s t bs tx).
2:{ destruct Result as((R & next & Pc & Gaps & Step) & Snap).
split;[exact Snap|].
split;[exact R|exists next;split;[exact Pc|split;[exact Gaps|]]].
intros base H;unfold Yo in H,Hp;rewrite Hp in H;injection H as <-;exact Step. }
refine(YjvP s t ev rec bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items hp
Fetch Ms Fr Gap(Ycz s ev rec St)Before After(proj2 Pl)_ Run).
intros g y r Hit E Act Flow.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(Yoe s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(YgC s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg & _) & Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))
by(rewrite(f_equal(@globals _ _)E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(Yh guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(intros p u At;exact(Sk p u(Yn _ _ _ _ _ _ Hit At))).
pose proof(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)as Fg.
split.
- refine(YjvU input ctxt s0 k lower s g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
ws cache prior kbuf address lo items addr hp cm D Site Hit U P Work WS _ Safe _ _ Sep Inner ltac:(lia)ltac:(lia)Before Buffer After Loc _
Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order Fg Q Act Flow).
+ rewrite Run;exact Time.
+ change(Yj(Yl g)ev 112=Word cm);rewrite E;exact Ptr.
+ change(Yj(Yl g)cm 32=Word addr);rewrite E;exact Cell.
+ refine(conj(YcK s g bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After E Rows)
(conj(YrP s g ws cache kb bs pl rows n bo arr tx log builder msg fence first E Pl)
(conj(proj2(Ygl s g tx msg E)Re)(conj(Yhx s g bs addr E Read)_)))).
exists hp;split;[change(Yo(Yl g)hp);now rewrite E|lia].
- refine(proj1(proj1(proj1(proj1(Yc9X(fun _=>True)g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order Fg
(fun _ _ _ _=>Logic.I)_(fun _ _ _ _ _ _=>Logic.I)Logic.I Q Act Flow))))).
intros site f args Stack Here x body ls rt o z At(Bank & _)En Body Good.
exact(conj(YTY _ g g ev rec site f args Mg Fr Gap Stack Here x body ls rt o z At Bank En Body Good)Logic.I).
Qed.
End Qc69.

Module QaJm.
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
Import QiD Qkh QeD Qas QlJ QeJ Qan QaK Qcc QaE QbQ Qaj QaD QQ QbS Qai QJ Qac QgK QdGI Qlc Qc69 Qot Qi0 QkL Qlr QA1 QeX QjA QaR QN QG QcC.
Import QoU.
Import Qmz QGU Qb9 QY.
Import Q2T.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YdEA input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YiM head msg owns ->YZ x bs tx msg fence first owns ->
YaK x ev rec tail ->Ym4 bs tx msg fence first x ->Yob head bs msg x ->
YlD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
Yab s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
YrE x msg ->Yrv x bs tx msg fence first ->Yau s ->lower<=clock t ->
eval s Yan=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->
YeG s t bs tx msg fence first ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yfm bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
YcJ t p b len ->YcJ s p b len) ->
Yfm bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\YqD s t.
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets(e & rr & aa & ak & _ & _ & _ & L)Buf Journal Stack(regions & Owned & All)Links Time Fetch Run Move Nest X Reserved0 Old Back.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hi).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(Order & ws & item & WS & Work & Floor & _ & Place & Cache & _).
pose proof L as((E & _) & Runtime & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YD in E,A;rewrite A in E;injection E as <-.
pose proof Runtime as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(Yzs input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:Yl5 bs tx msg fence first x ev).
{ destruct(classic(Ysu x ev rec tail))as[Saved|Missing].
- exact(YtE x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YtR head x bs tx msg fence first ev owns Query Rt
(YtT head bs msg x ev rec tail Targets Chain Missing)). }
pose proof(YfS bs tx msg fence first x s ev Eq Target)as T.
refine(Yllo s t bs pl rows n bo arr tx log buf msg fence first _ ws item kb Old _ After(conj Place Cache)Reserved0 _ Back _).
- change(2701132496<=w2n bs)in Sponge;lia.
- exists regions;split;[exact(Ya1 x s bs tx msg fence first Eq regions Owned)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Eq in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
- intros address lo items Prev Loc Sep Inner.
exact(proj2(Ygka input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tail l aa ak
ws item kb first(n2w 0)address lo items D Site Fetch Run X Fr Gap(proj2 L)U P Time Buf(proj1 Old)Links T Key Work WS Floor Before GapKey After
(conj Place Cache)Prev Loc Sep Inner)).
Qed.
End QaJm.

Module QaTn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qig QcH QJf Qavd Qug Qbt5 Qto QY Qah QR6 QeJ QcK QaK QaxW Qf7 QaE QbQ QdL QQ QbS Qbp Qab QJ Qac Q6C QN Qaq QG Qad Qaw.
Import QvN Qh0 QGm QgK Qi0 QjB QoU.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.



Import ListNotations.

Theorem Yc4q {F}(start s t:state 64 F)root stack ev rec tail l op bs pl rows n bo arr tx log builder msg fence first ws item kb:
mapped start ->reached QG.entry_call start Yz s ->
160<=op<=164 ->eval s Yan=Some(ValWord(n2w op)) ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Yab s ev ->Y7 s ->YdU s ->
Yjs s bs tx msg fence first ev ->
YYf msg s((ev,rec)::tail) ->
w2n ws+40<=w2n bs ->YsB bs tx msg item ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yb7 s ws bs ->evaluate(Yz,s)=(None,t) ->
Yb7 t ws bs /\YaA t ws item.
Proof.
intros M Site Range Fetch N X Buf Arena Ready Res Clear Room Loc Cache Place Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof X as(((E & _) & _) & (Act & _) & _ & L88).
destruct(Yub s ev Buf Arena(Ready ev E))as(H32 & H64 & Gas & Align & _).
pose proof Cache as(Live & _ & _ & hp & old & fresh & warm & Layout & _).
assert(Storage:YFi s ev l hp(fun a=>w2n a+8<=w2n bs \/
exists base len,YnD ws item base len /\YA base len a)).
{ destruct(Ycy3 s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm
Act L88 Res Layout)as(data & count & cap & H & Hi & Vec & Pos & Fit & Low & Top & Gap & _).
pose proof Layout as(_ & _ & _ & F1 & F2 & F3 & F4 & F5 & _).
exists data,count,cap;split;[exact H|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
assert(Below:forall base len,YnD ws item base len ->w2n base+len<=w2n hp).
{ pose proof Live as(h & Hh & _ & _ & Ws & C).
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as <-.
intros b k I;exact(proj2(proj2(Ykw s hp ws item Ws C b k I))). }
intros a A.
assert(FitA:w2n a+8<=w2n hp).
{ destruct A as[| (b & k & I & W)];[lia|specialize(Below b k I);unfold YA in W;lia]. }
split;[exact FitA|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
destruct(Res l data cap L88(proj1 Vec)(proj2(proj2 Vec))Small D)as(Above & _).
destruct A as[|(b & k & I & W)];[lia|].
unfold YA in W;destruct I as[(-> & ->)|Seg];[lia|].
destruct(proj2(proj2(Loc b k Seg)))as[High|End];[|lia].
assert(Alloc:YcJ s ev data(8*cap)).
{ right;exists l,cap;exact(conj L88(conj(proj1 Vec)(conj(proj2(proj2 Vec))(conj Small(conj D eq_refl))))). }
specialize(Clear ws item Live ev rec(or_introl eq_refl)data(8*cap)Alloc b k Seg High).
unfold YS in Clear;lia. }
destruct(Y3N start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch
Ms N X Buf Arena(Ybo _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)
as(_ & Bs & Ts & Keep & _ & stop & Ptr & Al & Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
split.
- refine(YgX s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros x _ Bound;apply Keep;now left.
- destruct Live as(h & H & _ & _ & Low & C).
pose proof(proj1 Layout)as H0;unfold Yo in H,H0;rewrite H0 in H;injection H as <-.
exists stop;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Bounds)|split;[exact Low|]]]].
refine(Yh4 s t hp stop ws item C(proj1 Bounds)_ D B _).
+ exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Call).
+ intros base len a R W;apply Keep;right;exists base,len;auto.
Qed.
End QaTn.

Module QavV.
Import QaR.
Import QqV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgj BBCopy Qatc Qavd Quj QaJS Qb9 QGm QY Qgw QeJ QcK QaK Qcc QbQ QQ QbS Qab Qkv Qxg QJ Qac Qag QatZ Q3O QV4 Qmz QGU QeX QjA QN QG Qad Qaw.
Import QcH Qh0 Qf3 Qas QlJ Qan Qp7 QaD QgK Qi0 QaH9 QB7 QaTn QaH8 QaBF Qakg Qqx QiF QaQ QjB QdL Qaq Qkh QaKF.
Import extra.
Import ListNotations.
Import QdA Qje.
Import Q2T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YjxP input ctxt s0 k(en u:S)root stack ev rec tail l op bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz en ->
160<=op<=164 ->eval en Yan=Some(ValWord(n2w op)) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
YaK en ev rec tail ->Ycn en bs tx msg fence first((ev,rec)::tail) ->
Yab en ev ->Y7 en ->YdU en ->Yjs en bs tx msg fence first ev ->
YtQ en ->w2n log+YH<=w2n tx ->
evaluate(Yz,en)=(None,u) ->YdV en u ev rec ->
YeG en u bs tx msg fence first ->
Yfm bs pl rows n bo arr tx log buf msg fence first en((ev,rec)::tail) ->
Yfm bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\YqD en u.
Proof.
intros D start M Site Range Fetch N X Chain C Buf Arena Ready Res Order After Call Obs Move Old.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct(Yj5 input ctxt s0 k en D Site)as(block & kb & Low & Al & B & Key & Hb).
destruct(YnJ input ctxt s0 k en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_ & ws & item & W & _ & _ & Loc & Place & Cache & Sep).
pose proof Cache as(Live & _ & _ & hp & old & fresh & warm & Lay & _).
pose proof Lay as(Ptr & _ & Hi & _).
destruct(YakX en ev rec tail l Order Chain X)as(Tail & Big).
change(w2n hp<=scratchStart)in Hi.
pose proof X as(_ & Pen & _ & L).
destruct(Yub en ev Buf Arena(Ready ev(proj1(proj1(proj1 X)))))as(H32 & H64 & Gas & Align & _).
assert(Origin:YaIj en u ev rec tail l hp).
{ refine(YcrF start en u root stack ev rec tail l op _ _ bs tx msg fence first hp C Ptr Hi _
M Site Range Fetch Men N X Buf Arena(Ybo _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
intros x more Eq Rtx Px.
assert(Top:Yo x hp)by(change(Yo(Yl x)hp);rewrite Eq;exact Ptr).
assert(Lx:Yj x ev 88=panSem.Word l)by(change(Yj(Yl x)ev 88=panSem.Word l);rewrite Eq;exact L).
assert(Tx:YSa x ev tail)by(change(YSa(Yl x)ev tail);rewrite Eq;exact Tail).
exact(YaoN x ev rec tail l bs tx msg fence first hp more Px Lx
(Ysf en x bs tx msg fence first ev Eq Res)Tx Rtx Top Hi). }
assert(Room:w2n ws+40<=w2n bs).
{ specialize(Sep ws 40(or_introl(conj eq_refl eq_refl)));unfold YS in Sep;lia. }
destruct(Yc4q start en u root stack ev rec tail l op bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb
M Site Range Fetch N X Buf Arena Ready Res(proj1(proj2(proj2 Old))C)Room Loc Cache Place Call)as(Pl & Li).
split.
2:{ refine(Ychj en u ws item item Live Li _).
intros base T b len _ _ _ Clear;exact Clear. }
refine(proj1(YhcE en u bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _)).
- intros w q Curr _ _.
destruct(live_cache_unique en ws item w q Live Curr)as(-> & ->).
exact(conj Li Pl).
- intros address lo items Rows Clear.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(YcWW en ev rec l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm items
(proj1 Pen)L Res Lay After Ext(Clear C ev rec(or_introl eq_refl)))as Storage.
pose proof(YQp en u _ Men Fetch(YbJu op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
refine(Ybue en u ev rec bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp old fresh warm items
Rows Lay After Dom Byte J _).
exact(Y3N start en u root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Men N X Buf Arena(Ybo _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
- intros _ p r I b len Item.
pose proof Origin as(St & _ & stop & Top & _).
pose proof(YcrI en u ev rec tail l hp stop root stack _ Chain N X Obs Top Origin Big
(YbDS en ev rec tail Chain))as More.
destruct(More ev rec tail(YaMS en u ev rec tail root stack Chain N(proj1(proj1 St))Obs)p r I b len Item)as[Prev|(Fresh & _)].
+ left;exact(conj C Prev).
+ right;intros base A;unfold Yo in A,Ptr;rewrite Ptr in A;injection A as <-;exact Fresh.
Qed.

Theorem YeG3 input ctxt s0 k(x a u y:S)bs pl rows n bo arr tx log buf msg fence first(op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz a ->
List.In(w2n op)YmA ->eval a Yan=Some(ValWord(w2w op)) ->
Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->
YbL start x ->YqW start bs pl rows n bo arr tx log buf msg fence first x ->
Y7 x ->YdU a ->w2n log+YH<=w2n tx ->
evaluate(Yz,a)=(None,u) ->YeG a u bs tx msg fence first ->
Yhu bs pl rows n bo arr tx log buf msg fence first y /\YqD x y.
Proof.
intros D start M Site Hit Fetch Begin End Time
(ev & rec & tail & root & stack & Exec & Nest & Spill & Launch & _ & Buf & _)
(Full & Floor & Own & Order & Store)Arena Ready After Call Move.
pose proof(proj1 Exec)as(E & Cur & _).
assert(Chain:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X) & _).
pose proof(Yhz x a root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X)as Xa.
assert(C:YaK a ev rec tail).
{ destruct Chain as(E1 & R1 & Ch).
rewrite <-(f_equal(@globals 64 _)Begin:globals a=globals x)in E1,R1.
exact(conj E1(conj R1(Yim x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
assert(Range:160<=w2n op<=164).
{ generalize Hit;generalize(w2n op);clear;intros v H;cbn in H;lia. }
destruct(Yir start x bs tx msg fence first Full Floor Own)as(Res & Logs).
assert(R:Ycn a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns & Rt & All).
exists owns;split;[exact(Ya1 x a bs tx msg fence first Begin owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(Yef(Yl x)p b len);rewrite <-Begin;exact Item. }
assert(Ba:Yab a ev)by(change(Yab(Yl a)ev);rewrite Begin;exact Buf).
assert(Aa:Y7 a)by(change(Y7(Yl a));rewrite Begin;exact Arena).
pose proof(YD6 x a Begin Order)as Oa.
destruct(YakX a ev rec tail l Oa C Xa)as(Tail & Big).
destruct(YeOU start a u root stack ev rec tail l(w2n op)bs tx msg fence first
M Site Range Fetch(path_mapped _ _ _ _ M Site)Nest Xa C R Ba Aa Ready
(Ysf x a bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))
Tail Big(YxI x a msg Begin Floor)(Yz0 x a bs tx msg fence first Begin Own)Oa Call)
as(Xu & Obs & NewFloor & NewOwner & Ou).

enough(Post:Yfm bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\YqD a u).
{ exact(conj(Ybll start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Begin End Time Nest Spill Launch Xu Obs(proj1 Post))(Ya2I x a u y Begin End(proj2 Post))). }
exact(YjxP input ctxt s0 k a u root stack ev rec tail l(w2n op)bs pl rows n bo arr tx log buf msg fence first
D M Site Range Fetch Nest Xa C R Ba Aa Ready
(Ysf x a bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))
Oa After Call Obs Move(YiB bs pl rows n bo arr tx log buf msg fence first x a _ Begin(Store ev rec tail Chain))).
Qed.
End QavV.

Module QdGO.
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
Import Qi7 QbL QaB QjB QYd QaBY Qh0 QJ3 QeD Qao2 QCE QT QU QaZ9 Qau Qan Qp7 QaK Qaj QaD Qhk QQ QbZ Qc2 Qab Qai QbN QJ Qcn Qac QcMd Qe4 Qgh Qnu Qaa QN QoD QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If YpQ YfY panLang.Skip).

Local Lemma Yktu input ctxt s0 k lower s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in
mapped start ->reached QG.entry_call start(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n YF<=w2n bs ->
YeR s tx 8 20 key ->YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G Map Root U P Tables B After Sponge Phase Block Addr Run Time.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,Yl b=Yl a ->G a ->G b).
{ intros a b E;exact(YcK a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E). }
assert(Optional:forall en last v,reached(Yh guestFn_get_account)s(Yh guestFn_get_account_optional)en ->Yl en=Yl s ->
(forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->
evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
pose proof(Ynf s en tx 8 20 key E Phase)as Tx.
pose proof(Ynf s en bs 72 20 key E Block)as Bs.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Get)as Cut.
exact(Yax1 input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D(Qaa.Yn _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge B After key Tx Bs(Ad _ Addr)GE). }
pose proof(reached_root(Yh guestFn_get_account)s)as Visit.
rewrite Yvf in Visit,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(YdY _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaB empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(Same u t(eq_trans Frame(Yjk _ _ _ _ End))).
destruct(YpI _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached(Yh guestFn_get_account)s YfY b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run YpQ YfY panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof Tb as(_ & (_ & _ & _ & _ & _ & (hp & os & fs & ws & H & A & Hi & BT & TF & FM & MF & FH & _) & _) & _).
pose proof(Qaa.Yn _ _ _ _ _ _ Root At)as Site.
destruct(Ya8N start b u hp Map(Yad _ _ _ D)
Site H A Hi ltac:(lia)Empty)as(next & Alloc & Keys).
exact(Yv0 b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Tb Alloc
(fun k I=>Ybeh b u(path_mapped _ _ _ _ Map Site)Empty k
ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate))B After).
Qed.

Theorem Yivs input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start Yz sys ->
reached Yz sys(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yba start ws ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
forall key,Ycv bs tx msg fence first s key ->Ya s(strlit "addr")key ->
let R:=fun x=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
R s ->YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yb7 s ws bs ->R t /\Yb7 t ws bs /\YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge Before After Ix key Key Addr R Rows Prefix Placed.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(Yeo0 input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P Run Time Work Sponge key)as Cache.
destruct(YvE bs tx msg fence first s key Key(proj2(proj2 Ix)))as[Sep|Resident].
- assert(Mode:YdQ s bs tx key).
{ destruct Sep as[Lo|Hi];[exact(Yog s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
pose proof(YfL s bs tx key(proj2(proj2 Ix))Mode)as Pair.
split;[|exact(Cache(or_introl Pair)Addr Prefix Placed)].
exact(YavV input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
D Root U P Run Time Sponge Before After key(proj1 Pair)(proj2 Pair)Addr Rows).
- split;[|exact(Cache(or_intror Resident)Addr Prefix Placed)].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qaj.YQ guestAst _ initial D)).
exact(Yktu input ctxt initial k lower s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items key ret
D M Root U P Rows Before After Sponge(proj1 Resident)(proj2 Resident)Addr Run Time).
Qed.
End QdGO.

Module Qc7a.
Import Qcf.
Import QZj QcwA QTD QdM QaA.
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
Import QJf Q3j QjB Qh0 QvN QeD QaGY QajX QaRV QCE QT QQC Qfq Qb8 QsG Qan Qp7 QaK Qap QTN QFC Qaj QaD Qhk QaV QvG QQ QbZ Qbp Qab QFb QXQ Q8P Qai QJ Qcn Qac Qag QdGO Qaa QN QkW QacP QG QBl Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yg3L input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first ws item kb floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->
YdG a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yba start ws ->
let R:=fun x=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let C:=fun x=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first in
R a ->Yb7 a ws bs ->C a ->(R u /\Yb7 u ws bs /\C u) /\ QdM.account_snapshot a u bs tx.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T Sponge Before After Work R C Rows Placed Cache.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(Ycz a ev rec St)as Floor.
set(Inv:=fun x=>R x /\Yb7 x ws bs /\C x /\Yaw x ev rec /\QdM.account_snapshot a x bs tx).
assert(Same:forall x y,Yl y=Yl x ->Inv x ->Inv y).
{ intros x y F(Ry & Place & Cc & Stack & Snap).
split;[exact(YcK x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F Ry)|].
split;[exact(YnS x y ws bs F Place)|].
split;[exact(YcD x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
split;[|exact(YdM a x y bs tx F Snap)].
exact(Yei x y ev rec(f_equal(@Yx _)F)Stack). }
assert(BodyStep:forall h t r,reached Yz a(Yh guestFn_op_selfbalance)h ->
Yl h=Yl a ->evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yaf r ->Inv t).
2:{ assert(Return:R u /\dispatch_snapshot a bs pl rows n bo arr tx log builder msg fence first u /\ Ya0 u ev rec).
{ refine(Y6d _(YdsA a bs pl rows n bo arr tx log builder msg fence first)
Yz a a u ev rec 71 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
(or_introl eq_refl) (reached_root _ _)Fetch M Fr Gap Floor Before After _ Run).
intros h y r Hit E Body Good.
destruct(BodyStep h y r Hit E Body Good)as(H & _ & _ & X & Snap).
pose proof H as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
exact(conj H(conj(conj RM Snap)(proj1 X))). }
split;[split;[exact(proj1 Return)|]|exact(proj2(proj1(proj2 Return)))].
refine(YcBB Yz a a u 71 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) (reached_root _ _)Fetch M Fr Floor Gap _ Run).
intros h y r Hit E Body Good.
destruct(BodyStep h y r Hit E Body Good)as(_ & L & H & X & _);exact(conj(proj1 X)(conj L H)). }
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Same a h E(conj Rows(conj Placed(conj Cache(conj St(Yja a bs tx))))))as I.
destruct(YfS bs tx msg fence first a h ev E T)as(cm & target & Ptr & Name & Key & Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Cap & _ & _ & _ & Fit & Top & _).
change(w2n Yy)with scratchStart in Cap;lia. }
refine(YaD3 Yz a h t ev cm target r
Inv At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1(proj2(proj2(proj2 Q))))))Same _ _ I Body Good).
- intros stmt x y o fuel Check Mx(Ry & Place & Cc & Stack & Snap)Call Flow.
pose proof(proj1 Stack)as Sx.
split;[exact(Yahz stmt x y ev rec fuel o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Check Mx Fr Sx Call Flow Before After Ry)|].
split.
{ apply(YgX x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cc Place).
destruct(Ysx stmt x y ev rec fuel o Check Mx Fr Sx Call Flow)as(_ & _ & Keep).
pose proof Cc as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q _ Bound;apply Keep;change(w2n Yy)with scratchStart in Max;lia. }
split;[exact(YaMI ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr Sx Call Flow Cc)|].
split.
2:{ destruct(Ysx stmt x y ev rec fuel o Check Mx Fr Sx Call Flow)as(_ & _ & Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
pose proof Ry as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(Ycb a x y bs tx Snap
(Y3D x y bs pl rows n bo arr tx log builder msg fence first
(YR bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)Dom Byte _)).
intros addr _ End _ _;exact(Keep addr End). }
exact(YXv stmt x y ev rec fuel o Check Mx Fr Sx(proj1(proj2 Stack))(proj2(proj2 Stack))Call Flow).
- intros en z v Site(mid & Fee & Eq)Arg(Ry & Place & Cc & Q & Snap)Get.
pose proof(Yal4 h mid en ev Mh(proj1(proj1(proj1(proj2(proj2(proj2 I))))))Fr Fee Eq)as Outer.
pose proof(Yaa1 a h en ev(YQL a h ev(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1 Q))as Ae.
destruct(All)as(Dom & B & Keys & Words).
pose proof(YEf ev bs pl rows n bo arr tx log builder msg fence first a en
(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_ & Live & _ & Reads).
pose proof(proj2(YAN h en ev bs pl rows n bo arr tx log builder msg fence first
(proj1(Yfh a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(YvE bs tx msg fence first en target
(Yk7 bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YFw true en tx target).
{ destruct Query as[[L|H]|[resident _]].
- left;right;exact(Yav7 en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact resident. }
destruct(YeK en ev rec Q)as(sp & Sp & Bound & Cap).
pose proof(Ya4 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)
by(intros x X;exact(YHS input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(Ysn en z _(proj1 Men)Get _(or_introl eq_refl)).
+ exact(Ysn en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+ exact(Ysn en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+ exact(Ysn en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+ pose proof(YJO en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YIs en z ev rec Fr Gap Gk High Q)as Stack.
destruct(Yivs input ctxt s0 k a en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo items
D Root Site U P Get ltac:(lia)Work Sponge Before After(proj2 EnIx)target
(Yk7 bs tx msg fence first h en target Pass Key)Arg Ry Cc Place)as(New & Pl & Ca).
refine(conj New(conj Pl(conj Ca(conj Stack(Ycb a en z bs tx Snap _))))).
exact(Yewb input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Get
ltac:(lia)Sponge(proj2 EnIx)target(Yk7 bs tx msg fence first h en target Pass Key)Arg).
Qed.

Theorem Yk5U input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first ws item kb floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->
YdG a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yba start ws ->
let R:=fun x=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let C:=fun x=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first in
R a ->Yb7 a ws bs ->C a ->R u /\Yb7 u ws bs /\C u.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T Sponge Before After Work R C Rows Placed Cache.
exact(proj1(Yg3L input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first ws item kb floor kbuf address lo items
D U P Root Fetch Run Low St Fr Gap Ix T Sponge Before After Work Rows Placed Cache)).
Qed.
End Qc7a.

Module QaL4.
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
Import Qkh QcH Qh0 Qf3 QeD Qas QlJ QeJ Qan Qp7 QaK Qcc QaD QbS Qai QJ Qac QgK Qlc QP7 QZ6 Qot Qc7a Qi0 QaH9 QkL Qlr QeX QjA QaG QaR QN QG QcC.
Import QoU.
Import Q2T.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem Yg3S input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YiM head msg owns ->YZ x bs tx msg fence first owns ->
YaK x ev rec tail ->Ym4 bs tx msg fence first x ->Yob head bs msg x ->
Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Yau s ->lower<=clock t ->
eval s Yan=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->
YeG s t bs tx msg fence first ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yfm bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
YcJ t p b len ->YcJ s p b len) ->
Yfm bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\YqD s t.
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets R Links Time Fetch Run Move Nest X Reserved0 Old Back.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hi).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as((_ & Top) & ws & item & _ & Work & _ & _ & Place & Cache & _).
pose proof(Yu5 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first R Links ltac:(lia))as Ix.
assert(Target:Yl5 bs tx msg fence first x ev).
{ destruct(classic(Ysu x ev rec tail))as[Saved|Missing].
- exact(YtE x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YtR head x bs tx msg fence first ev owns Query Rt
(YtT head bs msg x ev rec tail Targets Chain Missing)). }
pose proof(YfS bs tx msg fence first x s ev Eq Target)as T.
assert(Step:forall address lo items,
Ybs s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items ->
Ybs t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items /\
Yb7 t ws bs /\YaA t ws item).
{ intros address lo items Prev.
destruct(Yk5U input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb first(n2w 0)address lo items
D U P Site Fetch Run Time(proj1 X)Fr Gap Ix T Sponge Before After Work Prev Place Cache)as(Post & Pl & Live & _).
exact(conj Post(conj Pl Live)). }
refine(Yfbi s t bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _).
- intros w q Curr _ _.
destruct(live_cache_unique s ws item w q(proj1 Cache)Curr)as(-> & ->).
destruct Old as(_ & _ & _ & address & lo & prior & _ & Hist & Fl & _).
destruct(Y7N s bs pl rows n bo arr tx log buf address msg fence first lo prior Hist Fl)as(items & Prev & _).
destruct(Step address lo items Prev)as(_ & Pl & Live);exact(conj Live Pl).
- intros address lo items Prev;exact(proj1(Step address lo items Prev)).
- intros _ p0 r I b len Part;split;[exact Reserved0|exists p0,r;exact(conj I(Back p0 r I b len Part))].
Qed.
End QaL4.

Module QayE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import Qgj BBCopy Qkh QdA Qgw QeJ QaK QZ Qbj Qap Qf7 Qcc QbQ QbE Qa5 QbS QqM Qsl QJ Qac Qag Qs3 Qmz Qje Qi0 QeX QjA QN QG QnQ.
Import extra.
Import ListNotations.
Import QoU Qax2 Qma QY.
Import Q2T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yhwt(a out:S)ev rec:
YG ev ->Ycp a ev rec ->
(forall x,YdW a ev x ->scratchStart<=w2n x ->memory out x=memory a x) ->
forall b len,YcJ out ev b len ->YcJ a ev b len.
Proof.
intros(Pf & Roof & _)Act K.
change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Act as(tab & keys & nodes & ord & max & size & stride & Name & _ & (O & NN & KK & T & Room) & (v & d & n & m & Slot & _ & Hv & Lv & _) & _).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply Yq;lia).
intros b len[Del|(l & cap & S0 & D & Size & Rest)].
2:{ assert(Keep88:Yj out ev 88=Yj a ev 88).
{ apply K;[left;exists tab;split;[exact Name|now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia]. }
rewrite Keep88,Slot in S0;injection S0 as <-.
assert(KeepV:forall i,List.In i[0;8;16] ->Yj out v i=Yj a v i).
{ intros i I;apply K;[right;exists v;split;[exact Slot|exists i;auto]|].
rewrite Off by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);lia. }
rewrite KeepV in D by(cbn;tauto);rewrite KeepV in Size by(cbn;tauto).
right;exists v,cap;auto. }
left.
refine(YAS a out ev tab b len Name _ _ Del).
- apply K;[left;exists tab;split;[exact Name|right;now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros i I;assert(Sm:i<88)by(cbn in I;intuition lia).
apply K;[left;exists tab;split;[exact Name|right;right;left]|];rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YbQQ(a u:S)root stack ev rec tail l:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
YdV a u ev rec ->
(forall x,YdW a ev x ->scratchStart<=w2n x ->memory u x=memory a x) ->
forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
YcJ u p b len ->YcJ a p b len.
Proof.
intros Nest Xa Obs Keep p r I b len Rs.
destruct(YaJ _ _ _ Nest)as((Fe & Gap & _) & _).
destruct I as[Pair|I].
- injection Pair as <- <-;exact(Yhwt a u ev rec Fe(proj1(proj1(proj2 Xa)))Keep b len Rs).
- pose proof(proj1(proj2 Xa))as Ps.
destruct(Ylf _ _ _ _ _ Nest p r I)as(Above & Fr).
pose proof Ps as(_ & Tl & _).
refine(YZX a u ev p r _ Fr Above(Tl p r I)b len Rs).
intros addr HighAddr;apply Obs;split;[right;exact HighAddr|].
intro Ex;subst addr;rewrite Yq in HighAddr by(pose proof(w2n_lt r);lia);lia.
Qed.

 
Theorem YhaS(start head x y a u:S)lower bs pl rows n bo arr tx log buf msg fence first Live Covered(op:word 8):
YaI3 start head lower bs tx msg fence first Live Covered ->
QbE.driver_prefix head x ->Yal Yap x=true ->lower<=clock x ->Live x ->
Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YeG a u bs tx msg fence first ->
((w2n op=60 \/List.In(w2n op)YmA) ->YdU a) ->Covered(w2n op) ->
YbL start x ->YqW start bs pl rows n bo arr tx log buf msg fence first x ->
(forall root stack ev rec tail l,nested_frames root stack((ev,rec)::tail) ->YaK x ev rec tail ->xinv ev rec tail l a ->
Yab a ev ->Ycn a bs tx msg fence first((ev,rec)::tail) ->
Yfm bs pl rows n bo arr tx log buf msg fence first a((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
YcJ u p b len ->YcJ a p b len) ->
Yfm bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\YqD a u) ->
Yhu bs pl rows n bo arr tx log buf msg fence first y /\YqD x y.
Proof.
intros Step Past On Time Lx Entry End Le Visit Fetch Call Low Move Copy Byte
(ev & rec & tail & root & stack & Exec & Nest & Spill & Launch & _ & Buf & _)
(Full & Old & Owned & Order & Store)Rule.
pose proof(proj1 Exec)as(E & Cur & _).
assert(Cx:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cx)as((l & X) & _).
pose proof(Yhz x a root stack ev rec tail l Nest(f_equal(@Yx _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj1(Yir start x bs tx msg fence first Full Old Owned))as Res.
destruct(Step x Past On Time Lx a u op Entry Visit Fetch Call Low Move Copy root stack ev rec tail l Nest Cx Res Xa Buf Byte)as(Xu & Obs & Keep).
enough(Post:Yfm bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\YqD a u).
{ exact(conj(Ybll start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End Le Nest Spill Launch Xu Obs(proj1 Post))(Ya2I x a u y Entry End(proj2 Post))). }
refine(Rule root stack ev rec tail l Nest Cx Xa _ _ _
(YbQQ a u root stack ev rec tail l Nest Xa Obs Keep)).
- change(Yab(Yl a)ev);now rewrite Entry.
- exact(Yk0 x a bs tx msg fence first _(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)(proj2 Res ev rec tail Cx)).
- exact(YiB bs pl rows n bo arr tx log buf msg fence first x a _ Entry(Store ev rec tail Cx)).
Qed.
End QayE.

Module QcMh.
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
Import QeD QajX QY QQC Qb8 QsG QaK QZ Qap QTN QFC Qaj Qhk QhE QvG QQ QbZ Qbp Qab QFb QXQ Q8P Qai QJ Qag QbY1 Qaa QN QkW QacP QG Qk5 Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Ye55 input ctxt s0 k lower(a u:S)ev rec l bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->
YdG a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
placeP a ev rec l ->placeP u ev rec l.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T Pl.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
refine(YdXr a u ev rec l 71(or_introl eq_refl)Fetch M Fr Gap _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(placeP_data a h ev rec l(f_equal(@Yx _)E)Pl)as I.
destruct(YfS bs tx msg fence first a h ev E T)as(cm & target & Ptr & Name & Key & Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Cap & _ & _ & _ & Fit & Top & _).
change(w2n Yy)with scratchStart in Cap;lia. }
refine(YaD3 Yz a h t ev cm target r
(fun x=>placeP x ev rec l)At Mh Fr Range Ptr Name
(fun x Q=>proj1(proj1(proj1 Q)))
(fun x y Eq=>placeP_data x y ev rec l(f_equal(@Yx _)Eq))_ _ I Body Good).
- intros stmt x y o fuel Check Mx(X & Placement & Log)Step Flow.
exact(conj(YXv stmt x y ev rec fuel o Check Mx Fr(proj1 X)
(proj1(proj2 X)) (proj2(proj2 X))Step Flow)
(YbQI stmt x y ev rec l fuel o Check Mx Fr Gap X Placement Log Step Flow)).
- intros en z v Site(mid & Fee & Eq)Arg Q Get.
pose proof(Yal4 h mid en ev Mh(proj1(proj1(proj1 I)))Fr Fee Eq)as Outer.
pose proof(Yaa1 a h en ev(YQL a h ev(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
destruct(All)as(Dom & B & Keys & Words).
destruct(YEf ev bs pl rows n bo arr tx log builder msg fence first a en
(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as(_ & Live & _ & Reads).
pose proof(proj2(YAN h en ev bs pl rows n bo arr tx log builder msg fence first
(proj1(Yfh a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(YvE bs tx msg fence first en target
(Yk7 bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YFw true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yav7 en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(YeK en ev rec(proj1 Q))as(sp & Sp & Bound & Cap).
pose proof(Ya4 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)
by(intros x X;exact(YHS input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(Ysn en z _(proj1 Men)Get _(or_introl eq_refl)).
+ exact(Ysn en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+ exact(Ysn en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+ exact(Ysn en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+ pose proof(YJO en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YIs en z ev rec Fr Gap Gk High(proj1 Q))as Stack.
split;[exact Stack|].
assert(Same:forall i,i<=232 ->Yj z ev i=Yj en ev i).
{ intros i Small;unfold Yj;apply High.
pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
+ intros base cap B0 C0;rewrite Same in B0,C0 by lia;exact(proj1(proj2 Q)base cap B0 C0).
+ rewrite Same by lia;exact(proj2(proj2 Q)).
Qed.
End QcMh.

Module Qc7b.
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
Import Qkh Qart QbjZ QeD Qgw QeJ QaK Qap QbQ Qaj Qhk QQ QbS Qbp QqM Qab Qai QJ Qcwl QcMh QeX QjA QN Qaq QacP QG.
Import Qae Qan QUk.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.

Theorem Yj1K input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 71)) ->
evaluate(Yz,s)=(None,t) ->lower<=clock t ->xinv ev rec tail l s ->
YG ev ->w2n rec+104<=w2n ev ->YdG s bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first s ev ->
nested_frames root stack((ev,rec)::tail) ->Yab s ev ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->YeG s t bs tx msg fence first ->
w2n YF<=w2n bs ->
xinv ev rec tail l t /\YdV s t ev rec /\
(forall p,YdW s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start U P Site Fetch Run Time X Fr Gap Ix T Nest Buf C Move Sponge.
pose proof X as(St & _ & Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof(proj1 Ix)as(hp & old & fresh & warm & Hp & _ & Lim & _).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Ye55 input ctxt s0 k lower s t ev rec l bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Time St Fr Gap Ix T(conj St Place))as Post.
destruct(YbkK input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Time St Buf Fr Gap Ix T)as((_ & Obs) & _).
assert(Keep:forall p,YdW s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(YDs s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear & Hand & _ & Above & Live).
exact(Yc8I input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Time St Fr Gap Ix T addr Clear Hand Live(or_introl Above)). }
assert(Heap:(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,Yef s p b len ->
forall x,YA b len x ->memory t x=memory s x)).
{ intros p r I b len Item addr Cell.
destruct C as(owns & R & O).
destruct(O p r I b len Item)as(Own & Big).
pose proof R as(hp0 & _ & _ & _ & _ & _ & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit b len Own)as(_ & _ & Top).
assert(LowWord:w2n addr+8<=scratchStart)by(unfold YA in Cell;change(w2n Yy)with scratchStart in Cap;lia).
destruct(YSY s ev rec addr Fr Gap St LowWord)as(Clear & Hand & Live).
refine(Yc8I input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Time St Fr Gap Ix T addr Clear Hand Live(or_intror(or_intror(conj Sponge _)))).
exists owns,b,len;exact(conj R(conj Own(conj Big Cell))). }
pose proof(Yb7e s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New & _).
exact(conj New(conj Obs Keep)).
Qed.
End Qc7b.

Module QbHD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb9 QdI Qbj QbQ Qc6 QaQ QbS QJ QfY Qac Qs3 QayV QjA QaG QN.
Import Qc7b Qlr Qot QkL Qlc QP7 QcC QvG Qaz QeD Qan QaR Qai.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma YcCr(start head:S)lower bs tx msg fence first Live(A B:N->Prop):
YaI3 start head lower bs tx msg fence first Live A ->
YaI3 start head lower bs tx msg fence first Live B ->
YaI3 start head lower bs tx msg fence first Live(fun v=>A v \/B v).
Proof.
intros Left Right x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf[Hit|Hit].
- exact(Left x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Hit).
- exact(Right x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Hit).
Qed.

Lemma Ygy0 input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor owns(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->w2n YF<=w2n bs ->
YiM head msg owns ->
(forall x,Live x ->YZ x bs tx msg fence first owns /\
Yak x bs pl rows n bo arr tx log builder msg fence first /\Yau x) ->
YaI3 start head lower bs tx msg fence first
(fun x=>Live x /\Ym4 bs tx msg fence first x /\Yob head bs msg x) (fun v=>v=71).
Proof.
intros D start U P Bound(_ & _ & _ & Limit & _)Sponge Query Tables x Prefix Enabled TimeX(LiveX & Keys & Targets)a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x LiveX)as(Rt & R & Links).
pose proof(Yu5 x bs pl rows n bo arr tx log builder msg fence first R Links ltac:(lia))as Ix.
assert(Target:Yl5 bs tx msg fence first x ev).
{ destruct(classic(Ysu x ev rec tail))as[Saved|Missing].
- exact(YtE x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YtR head x bs tx msg fence first ev owns Query Rt
(YtT head bs msg x ev rec tail Targets Chain Missing)). }
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
unfold w2w in Fetch;rewrite Byte in Fetch.
refine(Yj1K input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l
D U P Site Fetch Run Time X Fr Gap(Yfh x a _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)
(YfS bs tx msg fence first x a ev Eq Target)Nest _ _ Move Sponge).
- change(Yab(Yl a)ev);rewrite Eq;exact Buf.
- destruct(proj2 Res ev rec tail Chain)as(reservedRows & ResTables & All).
exists reservedRows;split;[exact(Ya1 x a bs tx msg fence first Eq reservedRows ResTables)|].
intros p r I b len Item;apply(All p r I b len).
change(Yef(Yl x)p b len);rewrite <-Eq;exact Item.
Qed.
End QbHD.

Module QbHE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb9 QdI Qbj QbQ Qc6 QaQ QbS QJ QfY Qac Qs3 QayV QjA QaG QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Ygy7 input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YbH bs tx log bo arr floor ->
(forall x,reached driver head Ycc x ->Ybt x log) ->
(forall x,Live x ->Yak x bs pl rows n bo arr tx log builder msg fence first) ->
YaI3 start head lower bs tx msg fence first Live(fun v=>v=93).
Proof.
intros D start(Before & Bo & Arr & Tx & _)Journal Tables x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Journal x(Ycf head x Prefix))as(J & Cap).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Gl:globals a=globals x)by exact(f_equal(@globals 64 _)Eq).
unfold w2w in Fetch;rewrite Byte in Fetch.
refine(Yj1U input ctxt s0 k a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l
D Site Fetch Run X Fr Gap(Ycd x a _ _ _ _ _ _ _ _ _ _ _ _ Eq(Tables x LiveX))
Before ltac:(lia)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Nest _ _ Move).
- change(Yab(Yl a)ev);rewrite Eq;exact Buf.
- destruct(proj2 Res ev rec tail Chain)as(owns & R & All).
exists owns;split;[exact(Ya1 x a bs tx msg fence first Eq owns R)|].
intros p r I b len Item;apply(All p r I b len).
change(Yef(Yl x)p b len);rewrite <-Eq;exact Item.
Qed.
End QbHE.

Module QaBb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QdI Qan Qbj QaQ Qai QJ QaFp QjU Qlc QbnY QaKM QbHD QbHE Qs3 QZ6 Qje Qi0 QaGA QkL Qlr QaG QaR QN QG Qaz QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YabF(v:N):=(v=93 \/v=71) \/(YalU v \/v=84).

Section Steady.
Context {F:Type}(start head:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64)(Live:state 64 F->Prop).
Definition YhaT x:=Live x /\
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x /\
Yhu bs pl rows n bo arr tx log buf msg fence first x.
Definition Ybzz x:=YhaT x /\Ym4 bs tx msg fence first x /\Yob head bs msg x.

 
Lemma Yfaw lower:
YcWy start head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Ybzz.
Proof.
intros x Past On Time((Lx & (_ & _ & _ & J) & Store) & _)a u Eq Visit Fetch Call Low ev rec tail Chain R.
destruct(YiB bs pl rows n bo arr tx log buf msg fence first x a _ Eq(Store ev rec tail Chain))
as(Owner & Loc & High & Write).
destruct(Yd6Z a _ bs pl rows n bo arr tx log buf msg fence first 84 Owner Loc
(fun r w i c p v h b n d=>High r w i c p v h b n(or_introl d))
(fun _=>R) (fun E=>False_rect _ ltac:(discriminate E)))as[(ws & item & W & B & P & _)|(Read & _)].
- exact(YeGi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P(proj1(J Past Lx a Eq))R).
- exact(Read eq_refl).
Qed.
End Steady.

Theorem YdZh input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->w2n YF<=w2n bs ->
YiM head msg owns ->
(forall x,reached driver head Ycc x ->Ybt x log) ->
(forall x,Live x ->YZ x bs tx msg fence first owns /\
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\Yau x) ->
YaI3 start head lower bs tx msg fence first
(Ybzz start head bs pl rows n bo arr tx log buf msg fence first Live)YabF.
Proof.
intros D start U P Bound Geo Front Query Journal Tables.
set(Active:=Ybzz start head bs pl rows n bo arr tx log buf msg fence first Live).
set(builder:=BuilderKeyBuffer buf).
refine(YcCr start head lower bs tx msg fence first Active(fun v=>v=93 \/v=71) (fun v=>YalU v \/v=84)
(YcCr start head lower bs tx msg fence first Active(fun v=>v=93) (fun v=>v=71)
(Ygy7 input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor Active D Geo Journal
(fun x H=>proj1(proj2(Tables x(proj1(proj1 H))))))
(Ygy0 input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor owns
(YhaT start head bs pl rows n bo arr tx log buf msg fence first Live)D U P Bound Geo Front Query
(fun x H=>Tables x(proj1 H))))
(YcCr start head lower bs tx msg fence first Active YalU(fun v=>v=84)
(Ygyw input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first Active D U P _)
(YdKB input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first Active D U P _
(Yfaw start head bs pl rows n bo arr tx log buf msg fence first Live lower)))).
- intros x Past On Time((Lx & (_ & _ & _ & J) & _) & _)a Eq.
destruct(J Past Lx a Eq)as(_ & Base & _ & _ & Act & Core & _).
exact(conj Base(conj Act Core)).
- intros x Past On Time((Lx & (_ & _ & _ & J) & _) & _)a Eq.
destruct(J Past Lx a Eq)as(_ & _ & _ & _ & Act & _);exact Act.
Qed.
End QaBb.

Module QbgR.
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
Import QcH Qf3 QPb QbwC Qas QaD Q2T Qiv Qw4 Qad.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YcYl {F}(s x y:state 64 F)ws item:
YaA x ws item ->YaA y ws item ->YqD s x ->YqD s y.
Proof.
intros X Y Prior hp w old post H A B.
destruct(live_cache_unique y ws item w post Y B)as(-> & ->).
exact(Prior hp _ _ _ H A X).
Qed.

Lemma Ygqh(s x y:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yk5 x y ->
YiP x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
YqD s x ->
YiP y bs pl rows n bo arr tx log buf msg fence first ws kb X /\YqD s y.
Proof.
intros Before After Op Pre Prior.
split;[exact(YCr x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Op Pre)|].
destruct Pre as(_ & item & address & inner & (Place & Prefix) & _).
pose proof Prefix as((hp & H & A & Cap & _) & _).
destruct Op as(G & D & Byte & K).
refine(YcYl s x y ws item(proj1 Prefix)_ Prior).
refine(proj1(proj2(YcKk x y ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp
Place Prefix H _ A(conj(N.le_refl _)Cap)_ D Byte _))).
- unfold Yo;now rewrite G.
- intros;now rewrite G.
- intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
Qed.
End QbgR.

Module QdGP.
Import QcwA QfY.
Import QdM QTD QaA.
Import QuV.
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
Import Qig Q3j QvN QaGY QCE Qas QT Qah QU QaK Qap QaD QaV QaE8 QQ Qbp QaH Qcf QJ Qac Qag Qiv Qni QiU QmP QN QEZ Qay.
Import Q2T QjB QbgR.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


 
Theorem Yi5g(s t:S)ev rec bs pl rows n bo arr tx log buf msg fence first address lo:
let builder:=BuilderKeyBuffer buf in
let I:=fun x:state 64 HostMemory.HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo /\QdM.account_snapshot s x bs tx in
eval s Yan=Some(ValWord(n2w 85)) ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(forall h y r,reached Yz s(Yh guestFn_op_sstore)h ->
Yl h=Yl s ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yaf r ->
(forall ret,r=Some(panSem.Return ret) ->Yl t=Yl y) ->
I y /\Ya0 y ev rec) ->
evaluate(Yz,s)=(None,t) ->I t.
Proof.
intros builder I Fetch M Fe Gap Low Before After Body Call.
set(en_d:=YaY s(n2w 85)).
pose proof(Yis Yz s s t _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t _ k(proj1 M)Fetch Call W)as(z & j & J & Result).
assert(Good:exists r,evaluate(dispatcher,en_d)=(r,z) /\Yaf r).
{ destruct Result as[(rv & Run & _)|(exn & h & Run & _)];[eexists;exact(conj Run Logic.I)|eexists;exact(conj Run eq_refl)]. }
destruct Good as(r & Run & Ok).
assert(Found:exists y,Yl z=Yl y /\I y /\Ya0 y ev rec).
{ assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM Yz s en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exists y;split;[exact Fin|].
refine(Body h y _ Visit Eq Eval Logic.I _).
intros _ _;destruct Result as[(rv & R & -> & _)|(exn & hd & R & _)].
+ exact Fin.
+ fold en_d in R;rewrite Run in R;discriminate R.
- change(tag=strlit "EvmErr")in Ok;subst tag.
destruct(YyL Yz s en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exists y;exact(conj Fin(Body h y _ Visit Eq Eval eq_refl(fun ret E=>ltac:(discriminate E)))). }
destruct Found as(y & SF & ((prior & (rn & inner & Data) & Bound) & Snap) & Stack).
pose proof Data as(_ & _ & _ & _ & RM & _).
pose proof(Ycd y z _ _ _ _ _ _ _ _ _ _ _ _ SF RM)as Rz.
destruct(Yc7r bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Before After(dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first) (YdsA s bs pl rows n bo arr tx log builder msg fence first)s t _ ev rec Fetch M Fe Low Gap
ltac:(intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as <- <-;
split;[exact(YcK y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Before After SF(ex_intro _ prior(conj(ex_intro _ rn Data)Bound)))|];
split;[exact(conj Rz(YdM s y z bs tx SF Snap))|
exact(YhF y z ev rec(f_equal(@Yx _)SF)Stack)])Call)
as((next & (count & RowsNext) & LowNext) & (_ & Finish) & _).
split;[|exact Finish].
exists next;split;[exists count,inner;exact RowsNext|exact LowNext].
Qed.
End QdGP.

Module QbAs.
Import QPb Qbc.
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
Import QayB Qa9B QvN QaJU Qatz QaBX QaFS QaCn QaGd QDP Qas QT Qce Qap QaD QaV QBT QQ Qa6 Qao QJ Qiv Qw4 QN Qa3 Qaz Qby Qae.
Import Q2T QbgR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem Yln6(h t:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r(J:state 64 HostMemory.HostMemory->Prop):
let I:=fun x=>(YiP x bs pl rows n bo arr tx log buf msg fence first ws kb X /\YqD h x) /\J x in
(forall x y,Yk5 x y ->J x ->J y) ->
(forall x y,globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
YdA x y(w2n kb)32 \/YdA x y(w2n(YE bs))52 ->
J x ->J y) ->
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->
lreach opcode h site x ->YJ site f args ->I x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->
I h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->I t.
Proof.
intros I Operand Buffer M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
refine(Yapj h t ev I r lower M Ev Fr _ _ Init Run Good Time).
- intros x y _ Op((Pre & Motion) & Aux);split;[|exact(Operand x y Op Aux)].
exact(Ygqh h x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Op Pre Motion).
- intros site f args x body ls rt v z In At Here Pre En Body End.
cbn[YTW List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|Other].
2:{ exact(Writers site f args x body ls rt v z Other At Here Pre En Body End). }
destruct Pre as((Pre & Motion) & Aux).
destruct Pre as(RT & item & address & inner & (Place & Prefix) & Loc & High & Clear & Rows & Sep).
set(builder:=BuilderKeyBuffer buf).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(hp & old & fresh & warm & Ptr & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof(YkR x ws bs item(proj1 Prefix)Place)as(_ & Bound).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n hp<=scratchStart)in Lim;lia).
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE At))Ev)as Ex.
destruct(YIG h x z ev kb bs site f args body ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex(All site x At))as(G & Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split.
2:{ destruct Eff as[S|W];[|exact(Buffer x z G D B W Aux)].
refine(Operand x z(conj G(conj D(conj B _)))Aux).
intros a EndA;apply S;intro Bad;pose proof(Yuj ev a Fr Bad);change(w2n a+8<=w2n Yy)in EndA;lia. }
destruct Eff as[S|W].
+ refine(Ygqh h x z bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj G(conj D(conj B _))) (conj RT _)Motion).
* intros a EndA;apply S;intro Bad;pose proof(Yuj ev a Fr Bad);change(w2n a+8<=w2n Yy)in EndA;lia.
* exists item,address,inner;exact(conj(conj Place Prefix)(conj Loc(conj High(conj Clear(conj Rows Sep))))).
+ destruct(Ybjk x z bs pl rows n bo arr tx log builder msg fence first ws item kb
K88 KB Order Prefix G D B(or_intror W))as(_ & _ & _ & _ & Post).
split;[|exact(YcYl h x z ws item(proj1 Prefix)(proj1 Post)Motion)].
split.
* refine(YJG x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _ X RT).
intros a _ Away Safe;destruct W as[Early|Block];[exact(Early a Away)|exact(Block a Safe)].
* exists item,address,inner;refine(conj(conj _ Post)(conj Loc(conj High(conj Clear(conj _ Sep))))).
-- apply(YgX x z ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];destruct Order;lia.
-- destruct W as[Early|Block].
++ exact(Yaae x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner kb
K88 ltac:(lia)Before After G D B Early Rows).
++ exact(YDo x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner
(proj1 Order)Gap After G D B Block Rows).
Qed.
End QbAs.

Module QdGQ.
Import QdM QTD QaA.
Import QbAs QuV Qp7.
Import QPb Qbc.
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
Import QayB Qa9B QvN QaJU Qatz QaBX QaFS QaCn QaGd QDP Qas QT Qce Qap QaD QaV QBT QQ Qa6 Qao QJ Qiv Qw4 QN Qa3 Qaz Qby Qae.
Import Q2T QbgR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem Yi5f(h t:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r address lo:
let J:=fun x:state 64 HostMemory.HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo /\QdM.account_snapshot h x bs tx in
let I:=fun x=>(YiP x bs pl rows n bo arr tx log buf msg fence first ws kb X /\YqD h x) /\J x in
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->
lreach opcode h site x ->YJ site f args ->I x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->
I h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->I t.
Proof.
intros J I M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
refine(Yln6 h t ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r J _ _
M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time).
- intros x y Op((reg & (rn & items & Facts) & Bound) & Snap).
split.
2:{ pose proof Facts as(_ & _ & _ & _ & RM & _).
pose proof Op as(_ & D & B & W).
refine(Ycb h x y bs tx Snap
(Y3D x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)RM(fun _ _ R=>R)D B _)).
intros p Min End _ Safe;exact(W p End). }
destruct(Yx7 x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items
Before After Op(ex_intro _ reg(conj(ex_intro _ rn Facts)Bound)))as(next & (count & Result) & Low).
exists next;split;[exists count,items;exact Result|exact Low].
- intros x y G D B W((reg & (rn & items & Facts) & Bound) & Snap).
split.
2:{ pose proof Facts as(_ & _ & _ & _ & RM & _).

refine(Ycb h x y bs tx Snap
(Y3D x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)RM(fun _ _ R=>R)D B _)).
intros p Min End _ Safe;destruct W as[Early|Block].
- apply Early;right;lia.
- apply Block;specialize(Safe(proj1 Order)Gap);lia. }
assert(Post:Ybs y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items).
{ destruct W as[Early|Block].
- exact(Yaae x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items kb
K88 ltac:(lia)Before After G D B Early(ex_intro _ reg(conj(ex_intro _ rn Facts)Bound))).
- exact(YDo x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items
(proj1 Order)Gap After G D B Block(ex_intro _ reg(conj(ex_intro _ rn Facts)Bound))). }
destruct Post as(next & (count & Result) & Low).
exists next;split;[exists count,items;exact Result|exact Low].
Qed.
End QdGQ.

Module Qccs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qb9 Quw QDP Qas QgW Qcj QT Qap QaD QQ Qa6 QcwB Qiv QN Qaz Qby.
Import Q2T QbgR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.

Lemma YloV(c t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev fl a b v ws kb X:
mapped c ->YG ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
YeH c fl ev a b ->Ybf c ev msg ->Yah bs tx ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
YiP c bs pl rows n bo arr tx log buf msg fence first ws kb X ->
YiP t bs pl rows n bo arr tx log buf msg fence first ws kb X /\
(forall origin,YqD origin c ->YqD origin t).
Proof.
intros M Fr Ev Sk Car Links Order K88 Fit Before Gap After Run
(RT & item & address & inner & (Place & Prefix) & Gaps & Loc & High & Rows & Sep).
pose proof(proj1(YkR c ws bs item(proj1 Prefix)Place))as Low.
destruct(YeGp c t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev fl a b v ws item kb first(n2w 0)address(w2n tx)inner
M Fr Ev Sk Car Links Order Prefix Low Place K88 Fit Before Gap After Rows Run)
as(_ & Next & Cache & Placed & _ & Keep & _).
split;[|intro origin;exact(YcYl origin c t ws item(proj1 Prefix)(proj1 Cache))].
split;[exact(Keep X RT)|].
exists item,address,inner;exact(conj(conj Placed Cache)(conj Gaps(conj Loc(conj High(conj Next Sep))))).
Qed.
End Qccs.

Module Qbxy.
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
Import QjB Qas QT QsA Qt5 Qap Qij QaD QdN QQ Qa6 Qab Qao QJ QaKL Qiv Qw4 Qccs QN Qa3 Qaz Qby.
Import Q2T QbgR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem YcCS(h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
X site args body ls rt v:
let builder:=BuilderKeyBuffer buf in
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yah bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
lreach opcode h site x ->YJ site(strlit "warm_storage_key")args ->
YiP x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YiP z bs pl rows n bo arr tx log buf msg fence first ws kb X /\
(forall origin,YqD origin x ->YqD origin z).
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run.
destruct(proj1(YaJN h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name & Prefix & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Lex))as Mx.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv5)as ->.
set(e:=set_locals ls(dec_clock x))in *.
refine(YloV e z bs pl rows n bo arr tx log buf msg fence first ev fl c d v ws kb X
Mx Fr Name(All site x Lex) (Yh5 x e fl ev c d eq_refl Car)L Order
Low Fit Before Gap After Run _).
exact(YCr x e bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
Qed.
End Qbxy.

Module QdGR.
Import QdM QTD QaA.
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
Import QjB QsA Qt5 Qij QdN Qab Qao QJ QaKL Qw4 Qccs Qa3.

Import Qb9 Quw QDP Qas QgW Qcj QT Qap QaD QQ Qa6 QcwB Qiv QN Qaz Qby.
Import Q2T QbgR.
Import QuV Qbxy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem Yi5i(h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
X site args body ls rt v:
let builder:=BuilderKeyBuffer buf in
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yah bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
lreach opcode h site x ->YJ site(strlit "warm_storage_key")args ->
YiP x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall address lo,
YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
YjE z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo /\QdM.account_snapshot x z bs tx.
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run.
destruct(proj1(YaJN h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name & Prefix & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Lex))as Mx.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv5)as ->.
set(e:=set_locals ls(dec_clock x))in *.
intros address lo Live.
destruct(YXC x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)
as(prior & (rn & items & Facts) & Bound).
destruct(YCr x e bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre)
as(_ & item & _ & _ & (Place & Current) & _).
pose proof(proj1(YkR e ws bs item(proj1 Current)Place))as Small.
destruct(YeGp e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws item kb first(n2w 0)address lo items
Mx Fr Name(All site x Lex) (Yh5 x e fl ev c d eq_refl Car)L Order Current Small Place
Low Fit Before Gap After(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound))Run)
as(Snap & (next & (count & Result) & Floor) & _).
split;[|exact(Ycb x e z bs tx
(YdM x x e bs tx eq_refl(Yja x bs tx))Snap)].
exists next;split;[exists count,items;exact Result|exact Floor].
Qed.
End QdGR.

Module QdGS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QjB Qb9 Qatz QaBX QaFS QaCn QCE QT Qce Qap QaD QeP QBT QdN QQ Qa6 Qao QeR Qac QaEK QaBJ Qa1k QN Qa3 Qaz Qby Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem Ylz4 {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache origin:
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yah bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
let I:=fun x=>YBt x bs pl rows n bo arr tx log builder msg fence first kb origin in
I h ->forall x site args ls,lreach opcode h site x ->YJ site(strlit "get_storage_original")args ->
I(set_locals ls(dec_clock x)).
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Before Gap After I Init x site args ls Lex Here.
assert(Move:forall u z,Yl z=Yl u ->I u ->I z).
{ intros u z E((Ix & prior & address & lo & items & OK & Rows) & Q).
split.
- split;[exact(YdD u z bs tx E Ix)|].
exists prior,address,lo,items;split;[exact OK|].
exact(YcK u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E Rows).
- exact(YatI u z bs tx msg fence first origin(Ya1 u z bs tx msg fence first E)Q). }
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Bound:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(Whole:YlA opcode h I Y3Z).
{ intros q u f argv bdy ls0 rt Visit Call Allowed En z v Run Pre.
pose proof(Move(Yl u)u eq_refl Pre)as Ready.
apply(Move z(Yl z)eq_refl).
unfold Y3Z in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE Visit))Ev)as E.
destruct(YIG h u z ev kb bs q f argv bdy ls0 rt v M Kb Bound ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Prefix En Run E(All q u Visit))as(G & Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(YaRH bs pl rows n bo arr tx log builder msg fence first kb origin u z
Low Fit Order Gap After G D B _(proj1 Ready)(proj2 Ready)).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia.
- apply bool_decide_spec in Warm;subst f.
exact(Yg5s h u z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache origin
q argv bdy ls0 rt v M Links Ev Fr Kb Low Fit Order All Cache Gap After Visit Call Ready En Run). }
exact(Move(Yl x) (set_locals ls(dec_clock x))eq_refl
(proj1(Yblf h x I site args(proj1 M)(Move h(Yl h)eq_refl Init)Whole Lex Here))).
Qed.
End QdGS.

Module QbDU.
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
Import QjB Qh0 Qan5 Q84 Qatz QaBW QahW Quw Qiw QY QT QU QaK Qap QaD QdN QQ Qa6 Qai Qao QJ Qcn Qac QaMo QgK QaY5 Qa1i Qao3 QdGS QaY4 QaEK QaBJ Qaa QN Qa3 QG Qaz Qby.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem Yckq input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args body ls rt(Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys opcode h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,sys))) ->
Yba start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YsB bs tx msg cache ->
mapped h ->YfO h tx ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yah bs tx ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Yb7 h ws bs ->w2n kb+128<=w2n ws ->
w2n(YE bs)+64<=w2n log ->
Y4q h bs pl rows n bo arr tx log builder msg fence first kb cache Gd ->
YBt h bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd) ->
lreach opcode h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
body=Yfg /\
Ya(set_locals ls(dec_clock x))(strlit "addr")target /\
YfO(set_locals ls(dec_clock x))tx /\
Ygi(set_locals ls(dec_clock x))bs target.
Proof.
intros D start Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Gap Sep Init Lex Call En.
pose proof(Ye3F h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache Gd
M Links Ev Fr Kb K88 KB Order All Cache B Gap L Sep)as Clear.
destruct(Yemd input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args body ls rt Gd D Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW
ltac:(intros u p ol ort v z Visit Enter Read;exact(Clear u Yof read_args ol Visit ltac:(split;reflexivity)))Lex Call En)
as(-> & Addr & Post & _).
split;[reflexivity|split;[exact Addr|split;[exact Post|]]].
destruct(YLI h x site args Lex Call)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
destruct(Yblz h u bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target Yof read_args op ol ort
M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Visit Called Enter)as(-> & Pc & C & K & Arg).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Hit.
assert(E:Yl(set_locals ls(dec_clock x))=Yl z)by(rewrite Resume;reflexivity).
apply(Yhx z _ bs target E).
apply(YdWL z bs pl rows n bo arr tx log builder msg fence first kb h target Gd).
exact(Yg5i input ctxt s0 k lower sys(set_locals ol(dec_clock u))z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)target ws cache value
D Sys(Qaa.Yn _ _ _ _ _ _ At Hit)U P Work WS B L C Pc Loc Order K Arg
(Ylz4 h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache(h,target,Gd)
M Links Ev Fr Kb K88 KB Order All Cache B Gap L Init u Yof read_args ol Visit Called)
(Clear u Yof read_args ol Visit Called)Read Cut).
Qed.
End QbDU.

Module Qc7c.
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
Import QaA Qbnm Qbcj QbKi Qa9F QbaY QaOG QU QJB QLb Qp7 QaD QaWM QQ QbW QaG QaR QN Qaq Qar QCw Qad.
Import Qae QaIl QmP Qcd.
Import ListNotations.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

 
Theorem Yg3o {F}(s t:state 64 F)tx floor log kb address lo items hp outer registry count target ret:
mapped s ->YEU s tx floor log kb address lo items hp outer registry count ->
88<=w2n log ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YCp=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YyN s hp outer target) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
exists stop,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n log ->YA b len x ->
memory t x=memory s x.
Proof.
intros M(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice)
Low Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & Floor & Each & _) & _).
pose proof(YOw s hp outer(Yv outer)88(proj1 Ro) (or_introl(conj eq_refl eq_refl)))as Top.
set(owns:=fun(d:word 64)n=>(d=log /\n=YH) \/ (88<=w2n d /\24<=n /\w2n d+n<=w2n log)).
assert(JSize:24<=YH)by(vm_compute;discriminate).
assert(Bounds:forall d n,owns d n ->88<=w2n d /\24<=n /\w2n d+n<=w2n hp).
{ intros d n[[-> ->]|(Min & Sz & End)];lia. }
assert(Log:owns log YH)by(left;auto).
assert(Group:forall r,YaM s hp r ->w2n log+YH<=w2n(Yv r) ->
YcS s hp owns[r]).
{ intros r Tr Bound;split;[|intros q u[<-|[]][<-|[]];congruence].
intros q[<-|[]];split;[exact(proj1 Tr)|].
intros d n c k[[-> ->]|(Min & Sz & End)]Seg.
- exact(YafM s hp r log YH Tr Bound _ _ c k(conj eq_refl eq_refl)Seg).
- exact(YafM s hp r d n Tr ltac:(lia)_ _ c k(conj eq_refl eq_refl)Seg). }
destruct Choice as[Miss|(r & I & W & Pair)].
- assert(Q:YyN s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YahZ s tx hp log kb outer registry target Live Early)|exact Q]. }
destruct(YcsM s t hp log outer target kb ret owns[]
M H Base Al Fit J Cap Ro Q Table Addr(Group outer Ro Floor)ltac:(intros q[])Bounds Log K Miss Run)
as(stop & row & src & Pt & Aligned & Grow & Eq & _ & New & _ & _ & Gt & Unique & Keep & _).
exists stop;split;[exact Pt|split;[exact Aligned|split;[lia|]]];intros b len x Min Size End Cell.
exact(Keep b len x(or_intror(conj Min(conj Size End))) (or_introl End)Cell).
- destruct(Each r I)as(Tr & Earlier & Above & _).
pose proof(YaqY s hp kb r Al Tr Earlier)as Q.
destruct(YaOA s t hp log r kb ret owns[]M H Fit J Cap Tr Q Pair K
(Group r Tr Above)ltac:(intros q[])Bounds Log Run)
as(stop & row & Pt & Aligned & Grow & Eq & _ & _ & Gt & Keep & _).
exists stop;split;[exact Pt|split;[exact Aligned|split;[lia|]]];intros b len x Min Size End Cell.
exact(Keep b len x(or_intror(conj Min(conj Size End))) (or_introl End)Cell).
Qed.
End Qc7c.

Module QdGT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import QaA Qbnm Qbcj QbKi Qa9F QbaY QaOG QY QU QJB QLb Qp7 QZ QaD QaWM QQ QbW QaqX Qc7c QdM QakC QaG QaR QN Qaq Qar QCw Qad.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Theorem Yk5a {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:
YZ s bs tx msg fence first X ->(forall q,List.In q items ->Yat X q) ->
mapped s ->Ybs s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
YEU s tx floor log kb address lo items hp outer registry count ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YCp=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YyN s hp outer target) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
88<=w2n bs ->w2n bs+80<=w2n log ->
QdM.account_snapshot s t bs tx.
Proof.
intros RX Away M Rows State Addr K Table Query Run Min Before.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _).
pose proof State as(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice).
pose proof Lay as(_ & _ & _ & BT & _ & _ & _ & _ & _ & _ & Bl & _ & _ & Group0 & ND & _).
destruct(Yg3o s t tx floor log kb address lo items hp outer registry count target ret
M State ltac:(lia)Addr K Table Query Run)as(endhp & _ & _ & _ & Slab).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(Ydaa s t bs tx top old Dom Byte Bl _ _).
- intros i J;unfold Yj;apply(Slab bs 80);try lia.
unfold YA;rewrite Yq by(pose proof(w2n_lt log);lia);lia.
- intros peer InOld.
assert(InA:List.In peer((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;now left).
split;[exact(proj1(proj1 Group0 peer InA))|].
intros b0 size a Seg Cell.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold Yo in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(_ & Ne).
destruct(Yb81 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr & Bounds).
set(owns:=fun b len=>YR bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log YH)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r & I & W & Pair)].
+ destruct(Yaa0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Q:YyN s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YahZ s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=YQX outer active).
assert(Group:YcS s hp owns(outer::(items++rest))).
{ apply(Ywe s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(Yrl _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yv outer<>Yv q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(Yrl _ _ _)I0)))]. }
destruct(YcsM s t hp log outer target kb ret owns(items++rest)
M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & _ & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & Peers).
refine(Peers peer b0 size a _ Seg Cell).
apply List.in_or_app;right;apply Yrl;split;[exact InA|].
destruct(Yhk1 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)
as(txRow & InTx & CellTx & _).
rewrite(proj2 Slot)in CellTx;injection CellTx as Eq.
rewrite Eq;unfold active in ND;rewrite <-List.app_assoc in ND.
exact(YaGM old(fresh++warm)peer txRow ND InOld(List.in_or_app _ _ _(or_introl InTx))).
+ destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover(Yv r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya6 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YQX r items).
assert(Group:YcS s hp owns(r::(rest++active))).
{ apply(Ywe s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(Yrl _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yv r<>Yv q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(Yrl _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YaqY s hp kb r Al Tr Earlier)as Q.
destruct(YaOA s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop & row & Pt & _ & Grow & Id & _ & _ & Gt & Keep & Peers).
exact(Peers peer b0 size a(List.in_or_app _ _ _(or_intror InA))Seg Cell).
Qed.
End QdGT.

Module QdGU.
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
Import QaA Qbnm Qbcj QbKi Qa9F QbaY QaOG QU QJB QLb Qp7 QaD QaWM QQ QbW QaG QaR QN Qaq Qar QCw Qad.
Import panProps.
Import Qig QcH Qh0 Qos QDP Qah QY Qb4i Qc7c Qae.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Theorem Yk5w {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X ws item:
YZ s bs tx msg fence first X ->(forall q,List.In q items ->Yat X q) ->
mapped s ->Ybs s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
YEU s tx floor log kb address lo items hp outer registry count ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YCp=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YyN s hp outer target) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
88<=w2n log ->w2n bs<=w2n log ->
YaA s ws item ->Yb7 s ws bs ->
(forall b len,YV item b len ->YS log YH b len) ->
(forall b len,YV item b len ->w2n log<w2n b+len ->X b len) ->
YaA t ws item /\Yb7 t ws bs.
Proof.
intros RX Away M Rows State Addr K Table Query Run Low Before Live Place Gap High.
destruct(Yg3o s t tx floor log kb address lo items hp outer registry count target ret
M State Low Addr K Table Query Run)as(stop & Pt & Al & Grow & Earlier).
pose proof(YcAQ s t bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X
RX Away M Rows State Addr K Table Query Run)as Keep.
destruct(YkR s ws bs item Live Place)as(Min & End).
destruct Live as(h & H & _ & _ & Base & R).
pose proof State as(_ & _ & _ & (_ & _ & _ & _ & Hp & _) & _).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- exists stop;refine(conj Pt(conj Al(conj(proj2 Grow)(conj Base _)))).
refine(Yh4 s t hp stop ws item R(proj1 Grow)_ Dom Byte _).
+ exact(Yao _ _(proj1 ws_pointer_after_init) (Yqn,s) (proj1 M)eq_refl _ _ Run).
+ intros b len x Part Cell.
destruct(Ykw s hp ws item Base R b len Part)as(Lb & Size & _).
destruct(N.lt_ge_cases(w2n log)(w2n b+len))as[Large|Small].
* destruct Part as[(-> & ->)|Seg];[lia|].
refine(Keep b len x(High b len Seg Large)_ Cell).
destruct(Gap b len Seg);[right|left];assumption.
* exact(Earlier b len x Lb Size Small Cell).
- destruct Place as(l & u & Lo & P).
pose proof R as(_ & (_ & Slot) & _ & Room & _).
pose proof P as(tab & b & i & v & c & S & Bound & _).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Lo|].
apply(Yrp s t ws bs l u tab P S);[now rewrite E|].
intros x Lx Ux.
apply(Earlier ws(w2n bs-w2n ws)x Min ltac:(lia)ltac:(lia));unfold YA;lia.
Qed.
End QdGU.

Module QdGV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaG Qc0Z Qbcj Qc00 Qc01 QaOG QU Qp7 Qr3 QaD QQ QaR Qar QCw.
Open Scope N_scope.


Theorem Yky9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret hp outer registry count X:
YZ s bs tx msg fence first X ->(forall q,List.In q items ->Yat X q) ->
mapped s ->YEU s tx prior log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YH<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YCp=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YyN s hp outer target) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
YZ t bs tx msg fence first X /\exists next,Ybs t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next /\
(forall q,List.In q next ->Yat X q).
Proof.
intros RX Sep M State Before L After Older Buf Hp Addr K Table Query Run RM Rows.
destruct(YgpS s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X RX Sep RM
M Rows State Before L After Older Addr K Table Query Run)as(next & (Ext & RT & Saved) & Old & New).
pose proof(YeJ0 s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(YeJ1 s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M
RX State L After Older Buf Hp Addr K Table Query Run)as(last & sources & C & Cap & Dir & Targets & Low & Change).
split;[exact RT|exists next;split;[|exact Saved];exists sources;split;[exists last|exact Low]].
refine(conj C(conj Cap(conj Dir(conj Targets(conj RM(conj Owners(conj Ext _))))))).
destruct State as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Cover & _).
assert(Kept:forall p,YfM registry p ->exists q,List.In q next /\Yv q=p).
{ intros p R;destruct(Cover p R)as(r & I & <-);exact(Old r I). }
destruct Change as[(_ & ->)|(Two & fresh & A & _ & ->)];[exact Kept|].
intros p(src & [<-|I] & Id & Width).
- rewrite <-Id,A;exact(New last C Two).
- exact(Kept p(ex_intro _ src(conj I(conj Id Width)))).
Qed.
End QdGV.

Module Qcct.
Import QDP QdGT QdM.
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
Import QcH QhC QbzE Qh0 Qbcj QvN Qb9 QaBG QCE QY QU Qp7 QaD QQ Qag QbW QdGU QdGV QbTS QaG QaR Qaq Qar QaDn QCw QaO Qad Qbm QaT Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

 
Theorem YkyE {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address items target ret X ws item(lo:N):
(forall h,Yo s h ->lo<=w2n h) ->mapped s ->Ybs s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(Yb4 s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(Yawd,s)=(Some(panSem.Return ret),t) ->
YZ s bs tx msg fence first X ->
(forall q,List.In q items ->Yat X q) ->
w2n tx+72<=w2n address ->w2n kb+128<=w2n log ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
YaA s ws item ->Yb7 s ws bs ->
(forall b len,YV item b len ->YS log YH b len) ->
(forall b len,YV item b len ->w2n log<w2n b+len ->X b len) ->
QdM.account_snapshot s t bs tx /\YaA t ws item /\Yb7 t ws bs /\
YZ t bs tx msg fence first X /\
exists next,Ybs t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next /\
(forall q,List.In q next ->Yat X q).
Proof.
intros Lower M R0 B A Addr Key Table Pos Run RX Away Ord Buf RM Live0 Place Gap High.
pose proof(YCn s bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)R0)as R.
destruct(Ybjr s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
M R B A Addr Key Table Run)as(en & fin & hp & outer & registry & count & _ & Entry & Me & Re & Ad & K & T & Selected & Update & Exit).
pose proof(Ya1 s en bs tx msg fence first Entry X RX)as RE.
assert(RF:Yak fin bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ya1 t fin bs tx msg fence first(eq_sym Exit)_ RM). }
assert(HighLog:lo<=w2n hp).
{ pose proof Selected as(_ & _ & _ & (_ & _ & _ & _ & H & _) & _).
apply Lower;unfold Yo;rewrite <-(f_equal(@globals 64 _)Entry:globals en=globals s);exact H. }
assert(Query:eval en YCp=Some(ValWord(n2w 1)) ->
w2n target<=w2n log \/YyN en hp outer target).
{ intro Miss.
destruct Selected as(_ & _ & _ & Live & _).
pose proof Live as(_ & Slot & _ & _ & H & _ & _ & _ & (Ro & _) & _).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(YbpU en bs tx msg fence first hp outer target
(Yb2 s en bs tx msg fence first target
(Ya1 s en bs tx msg fence first Entry)Created) (proj2 Slot)H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(Ya1 s en bs tx msg fence first Entry X RX)
as(top & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & G & _).
set(active:=(old++fresh)++warm)in *.
assert(Width:Yas outer=20).
{ destruct(Ybg _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yv outer=Yv q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj en tx 32=Word(Yv q))in Sq;congruence).
rewrite(Ya6 en hp top outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
now rewrite Width.
}
split.
{ destruct(YkR s ws bs item Live0 Place)as(Low & Fit).
refine(YdM s fin t bs tx Exit _).
refine(Ycb s en fin bs tx
(YdM s s en bs tx Entry(Yja s bs tx))_).
exact(Yk5a en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X
RE Away Me Re Selected Ad K T Query Update ltac:(lia)B). }
destruct(Yk5w en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X ws item
RE Away Me Re Selected Ad K T Query Update ltac:(lia)ltac:(lia)
(Yqb s en ws item Live0(f_equal(@Yx _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))
(YnS s en ws bs Entry Place)Gap High)as(Curr & Placed).
split;[exact(Yqb fin t ws item Curr(f_equal(@Yx _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit))|].
split;[exact(YnS fin t ws bs Exit Placed)|].
destruct(Yky9 en fin bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret hp outer registry count X
RE Away Me Selected B ltac:(lia)A Ord Buf HighLog Ad K T Query Update RF Re)as(Own & next & Rows & Sep).
split;[exact(Ya1 fin t _ _ _ _ _ Exit X Own)|].
exists next;split;[|exact Sep].
refine(YcK fin t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next B A Exit _).
apply(YCn fin bs pl rows n bo arr tx prior log kb(n2w 0)address builder msg fence first lo next);[|exact Rows].
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
End Qcct.

Module QcMi.
Import Qatf QdM.
Import Qcm Qad.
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
Import QcH QhC Qh0 Qba7 Qbdq QvN QK8 Q4W Qb9 Qao2 QCE QaC7 Qas QT QU FirstDirectRows Qan Qp7 QoU QaK Qaj QaD QQ QbZ Qsk Qn5 Q0P Qab Qai QJ Qcn QeR Qag QSZ Qcct Qi0 QeX Qnu Qaa QaG QaR QN Qaq Qar QG QaO QcC Qae.
Import QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem Yg46 input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys ws item(lo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys body s ->Yba start ws ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall h,Yo s h ->lo<=w2n h) ->
Ybs s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items ->
YZ s bs tx msg fence first X ->(forall q,List.In q items ->Yat X q) ->
(forall p,Yj s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
((Yb4 s bs tx msg fence first target /\YbS s bs tx) \/
(account_key_phase true s tx target /\YeJ s bs target /\
(w2n target<=w2n log \/ (w2n Yy<=w2n target /\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
Yn8 s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
(forall b len,YV item b len ->YS log YH b len) ->
(forall b len,YV item b len ->w2n log<w2n b+len ->X b len) ->
QdM.account_snapshot s t bs tx /\YaA t ws item /\Yb7 t ws bs /\
YZ t bs tx msg fence first X /\
exists next,Ybs t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next /\
(forall q,List.In q next ->Yat X q).
Proof.
intros D start Sys FromSys Work U P Lower Rows RT Away Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint Track.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys FromSys)as Visit.
pose proof Rows as(pr & (rn & Count & Cap & Dir & Hist & Tables & _) & _).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply Links;rewrite <-Id;exact Slot. }
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(Y9k s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(Yhy s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Read)as Cut.
set(R:=fun x:state 64 HostMemory=>Ybs x bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items).
pose proof(YcK s account bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items B L Entry Rows)as Rc.
destruct(YrP s account ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as(Place & Prefix).
assert(Mode:account_key_phase true account tx target /\YeJ account bs target \/
YeR account tx 8 20 target /\YeR account bs 72 20 target).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- right;exact(YkJ account bs tx msg fence first target
(Yb2 s account bs tx msg fence first target
(Ya1 s account bs tx msg fence first Entry)Created)
(YdD s account bs tx Entry Ix)).
- left;exact(conj(account_key_phase_frame true s account tx target Entry Phase)
(YhW s account bs target Entry Block)). }
destruct(Yclp input ctxt s0 k sys account after v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys(Qaa.Yn _ _ _ _ _ _ FromSys At)U P Read ltac:(lia)Work Sponge target Mode Arg Prefix Place)as(Placed & New).
pose proof(proj2(YdPo input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge Ta target Mode Arg))as Sacc.
assert(Both:R after /\Ykz account after bs tx msg fence first(fun _ _=>True) /\
(Yb4 en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n Yy<=w2n target /\w2n target+20<=dimword 64))).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- pose proof(Yb2 s account bs tx msg fence first target
(Ya1 s account bs tx msg fence first Entry)Created)as Ca.
destruct(YkJ account bs tx msg fence first target Ca
(YdD s account bs tx Entry Ix))as(Kp & Kb).
pose proof(Yb87(fun _ _=>True)input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Kp Kb Arg Ta)as Pass.
split.
{ exact(Yax1 input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target Kp Kb Arg Rc). }
split;[exact Pass|left].
apply(Yb2 after en bs tx msg fence first target
(Ya1 after en bs tx msg fence first Frame)).
exact(Yb2 account after bs tx msg fence first target(fun Y R=>proj1(Pass Y R))Ca).
- split.
{ exact(YaIP input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target
(account_key_phase_frame true s account tx target Entry Phase)
(YhW s account bs target Entry Block)Arg Rc). }
split;[|right;exact Pos].
exact(YeMO(fun _ _=>True)input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target
(account_key_phase_frame true s account tx target Entry Phase)
(YhW s account bs target Entry Block)Arg Ta). }
destruct Both as(Ra & Pass & Pos).
destruct(Pass X(Ya1 s account _ _ _ _ _ Entry X RT))as(RaX & Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg & (rn2 & _ & _ & (hp & outer & members & _ & _ & Id & (Ts2 & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts2 Slot). }
pose proof(YcK after en bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items B L Frame Ra)as Re.
assert(EnFloor:forall h,Yo en h ->lo<=w2n h).
{ intros h Ptr.
destruct Ta as(hp & _ & _ & _ & H & _ & Lim & _).
assert(Bound:lo<=w2n hp).
{ apply Lower;unfold Yo;rewrite <-(f_equal(@globals 64 _)Entry:globals account=globals s);exact H. }
destruct(Yhk(Yh guestFn_get_account_optional)account after lo v(proj1(path_mapped _ _ _ _ M At))
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
(ex_intro _ hp(conj H(conj Bound Lim)))Read)as(top & Pt & Enough & _).
unfold Yo in Ptr;rewrite(f_equal(@globals 64 _)Frame:globals en=globals after)in Ptr.
rewrite Ptr in Pt;now injection Pt as <-. }
destruct(YkyE en fin bs pl rows n bo arr tx log builder msg fence first prior kb address items target ret X ws item
lo EnFloor Me Re B L Ad K Ox Pos Tail(Ya1 after en _ _ _ _ _ Frame X RaX)
Away Ord Buf(Ya1 t fin _ _ _ _ _(eq_sym Exit)_ RM)
(Yqb after en ws item(proj1 New) (f_equal(@Yx _)Frame)(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))
(YnS after en ws bs Frame Placed)Disjoint Track)as(Slookup & Live & Pl & Own & next & Result & Gap).
split.
{ refine(YdM s fin t bs tx Exit _).
refine(Ycb s account fin bs tx
(YdM s s account bs tx Entry(Yja s bs tx))_).
exact(Ycb account en fin bs tx(YdM account after en bs tx Frame Sacc)Slookup). }
split;[exact(Yqb fin t ws item Live(f_equal(@Yx _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit))|].
split;[exact(YnS fin t ws bs Exit Pl)|].
split;[exact(Ya1 fin t _ _ _ _ _ Exit X Own)|].
exists next;split;[|exact Gap].
exact(YcK fin t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next B L Exit Result).
Qed.

Theorem Yk8L input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys body s ->Yba start ws ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ybs s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items ->
YZ s bs tx msg fence first X ->(forall q,List.In q items ->Yat X q) ->
(forall p,Yj s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
((Yb4 s bs tx msg fence first target /\YbS s bs tx) \/
(account_key_phase true s tx target /\YeJ s bs target /\
(w2n target<=w2n log \/ (w2n Yy<=w2n target /\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
Yn8 s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
(forall b len,YV item b len ->YS log YH b len) ->
(forall b len,YV item b len ->w2n log<w2n b+len ->X b len) ->
YaA t ws item /\Yb7 t ws bs /\
YZ t bs tx msg fence first X /\
exists next,Ybs t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)next /\
(forall q,List.In q next ->Yat X q).
Proof.
intros D start Sys FromSys Work U P Rows RT.
intros Sep Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint Track.
refine(proj2(Yg46 input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys ws item
(w2n tx)D Sys FromSys Work U P _ Rows RT Sep Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint Track)).
intros h H.
destruct RT as(top & _ & _ & _ & Pt & _ & _ & BT & TF & FM & MF & FH & _).
unfold Yo in H,Pt;rewrite Pt in H;injection H as <-;lia.
Qed.
End QcMi.

Module QIf.
Import QdM QTD QaA.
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
Import QlV QcH QhC Qb9 QfR Qas QT QU Qan QaK QaD Qsk Qn5 Qai QJ Qcn QeR QcMi Qiv QaG QaR QG QcC Qae.
Import QY QaBJ.
Import Q2T QbgR.
Import QN QbXP QbGt QuV Qp7 Qr3 Qar QbW QzN.
Open Scope N_scope.
Local Opaque Yi evaluate.


Import Qad.
Local Opaque guestAst.

 
Lemma Ydzj {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first(w2n tx)L ->
YjE s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
exists keep,Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo keep /\
forall q,List.In q keep ->List.In q L.
Proof.
intros(prior & (rn & A) & _) (other & Live & Floor).
destruct(YdBt s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior other
(ex_intro _ rn(ex_intro _ L A))Live)as(small & Meet & Spec).
destruct Meet as(m & all & Key & Cap & Dir & Hist & RM & OH & _).
destruct A as(_ & _ & _ & _ & _ & _ & Ext & Cv).
destruct(YdQ7 small L)as(keep & I).
exists keep;split.
- exists small;split;[exists m|intros p Reg;exact(Floor p(proj2(proj1(Spec p)Reg)))].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
+ intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each & Pair) & Ne).
assert(Sub:forall q,List.In q(keep++(old++fresh)++warm) ->List.In q(L++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
* intros q Hit;exact(Each q(Sub q Hit)).
* intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
* intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
+ intros p Reg;destruct(Cv _(proj1(proj1(Spec p)Reg)))as(q & Hit & Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
- intros q Hit;exact(proj1(proj1(I q)Hit)).
Qed.

Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem Yi6r input ctxt s0 k lower s t bs pl rows n bo arr tx log buf msg fence first X target kb ret sys ws address(lo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys body s ->Yba start ws ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall p,Yj s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
((Yb4 s bs tx msg fence first target /\YbS s bs tx) \/
(account_key_phase true s tx target /\YeJ s bs target /\
(w2n target<=w2n log \/ (w2n Yy<=w2n target /\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yak t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall h,Yo s h ->lo<=w2n h) ->
YiP s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
YjE s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->
YjE t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo /\QdM.account_snapshot s t bs tx.
Proof.
intros D start Sys FromSys Work U P Links Buf Sponge B L Addr Key Route Run Time RM Lower
(RT & item & addr & inner & Cache & Gaps & Disjoint & High & Rows & Away)Prior.
assert(addr=address).
{ pose proof Rows as(_ & (_ & _ & _ & (hp & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & _) & _).
pose proof Prior as(_ & (_ & _ & _ & _ & (_ & row & _ & _ & _ & Eq & (_ & (_ & Cell) & _) & _) & _) & _).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
set(builder:=BuilderKeyBuffer buf).
pose proof(proj2 Cache)as Prefix.
set(Full:=fun b len=>X b len \/YnD ws item b len).
assert(RX:YZ s bs tx msg fence first Full).
{ refine(Yd8 s bs tx msg fence first Full _(YhY s bs tx msg fence first _ _ RT
(YDR s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix))_).
intros b len[Pkt|Part];[now left|right;now right]. }

destruct(Ydzj s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Rows Prior)
as(keep & Start & Sub).
destruct(Yg46 input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first first address keep target kb ret Full sys ws item lo
D Sys FromSys Work U P Lower Start RX(fun q Hit=>Away q(Sub q Hit))Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint
(fun b len Seg _=>or_intror(or_intror Seg)))as(Snap & _ & _ & _ & next & (reg & (count & Result) & Floor) & _).
split;[|exact Snap];exists reg;split;[exists count,next;exact Result|exact Floor].
Qed.
End QIf.

Module QbuM.
Import QdM QTD QaA.
Import QIf QuV.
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
Import Q4W Q84 Qb9 QahW Quw QDP Qas QT QU Qp7 QaK QaD Qa6 Qai QJ Qcn Q2T QgK QbAr Qo7 QclS Qiv Qw4 QN Qaq Qar QG Qaz Qby Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YfbD body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys body c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yah bs tx ->Ygi c bs addr ->Ya c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
(body=Yh guestFn_get_storage_original \/
(body=Yfg /\w2n(YE bs)+64<=w2n log /\YfO c tx /\
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)))) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->
YiP c bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall address lo,
YjE c bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->
YjE t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo /\QdM.account_snapshot c t bs tx) /\
YiP t bs pl rows n bo arr tx log buf msg fence first ws kb X /\YqD c t.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
set(builder:=BuilderKeyBuffer buf).
enough(Read: (forall lo item address inner,
Yn8 c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YsB bs tx msg item ->
Ybs c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
(forall c k,YV item c k ->YS log YH c k) ->
(forall r,List.In r inner ->Yat(YV item)r) ->
QdM.account_snapshot c t bs tx /\Yb1 c t bs tx msg fence first /\
Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner /\
exists post,Yn8 t ws post kb bs pl rows n bo arr tx log builder msg fence first /\
YsB bs tx msg post /\forall hp,Yo c hp ->Yo6 hp item post)).
{ split.
{ intros address lo Prior.
destruct Init as(_ & item & active & inner & Cache & Gaps & Loc & High & Rows & Sep).
assert(active=address).
{ pose proof Rows as(_ & (_ & _ & _ & (hp & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & _) & _).
pose proof Prior as(_ & (_ & _ & _ & _ & (_ & row & _ & _ & _ & Eq & (_ & (_ & Cell) & _) & _) & _) & _).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst active.
destruct(Ydzj c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Rows Prior)
as(keep & Start & Sub).
assert(Clear:forall r,List.In r keep ->Yat(YV item)r).
{ intros q I b len u size Seg;exact(Sep q(Sub q I)b len u size(or_intror(or_intror Seg))). }
destruct(Read lo item address keep Cache Gaps Start Loc Clear)as(Snap & _ & (reg & (count & Result) & Floor) & _).
split;[|exact Snap];exists reg;split;[exists count,keep;exact Result|exact Floor]. }
pose proof(fun i a l p g r j o=>proj2(Read(w2n tx)i a l p g r j o))as Only;clear Read;rename Only into Read.
split.
- exact(Yln7 c t bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia)L Init Read).
- destruct Init as(_ & item & address & inner & Cache & Gaps & Loc & High & Rows & Sep).
assert(Clear:forall r,List.In r inner ->Yat(YV item)r).
{ intros q I b len u size Seg;exact(Sep q I b len u size(or_intror(or_intror Seg))). }
destruct(Read item address inner Cache Gaps Rows Loc Clear)as(_ & _ & it & Pc & _ & Grow).
exact(Ychj c t ws item it(proj1(proj2 Cache))(proj1(proj2 Pc))Grow). }
- intros lo item address inner(Place & Prefix)Loc Rows Log Sep.
pose proof(YkR c ws bs item(proj1 Prefix)Place)as(_ & Bound).
destruct Choice as[->|(-> & Gap & Links & Sk)].
+ exact(Yhct(Yh guestFn_get_storage_original)input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v first(n2w 0)address lo inner
D(or_introl eq_refl)Sys At U P Work ltac:(lia)B L Prefix Place Loc Order Key Addr K88 ltac:(lia)Rows Log Sep Run Cut).
+ exact(YdZA input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v first(n2w 0)address lo inner
D Sys At U P Work ltac:(lia)B L Prefix Place Loc Order Key Addr K88 KB Gap Links Sk Rows Log Sep Run Cut).
Qed.

Theorem Yhdz body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys body c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yah bs tx ->Ygi c bs addr ->Ya c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
(body=Yh guestFn_get_storage_original \/
(body=Yfg /\w2n(YE bs)+64<=w2n log /\YfO c tx /\
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)))) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->
YiP c bs pl rows n bo arr tx log buf msg fence first ws kb X ->
YiP t bs pl rows n bo arr tx log buf msg fence first ws kb X /\YqD c t.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
exact(proj2(YfbD body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X
D Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init)).
Qed.
End QbuM.

Module QbDV.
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
Import Qig Q3j QvN QaGY QCE Qas QT Qah QU QaK Qap QaD QaV QaE8 QQ Qbp QaH Qcf QJ Qac Qag Qiv Qni QiU QmP QN QEZ Qay.
Import Q2T QjB QbgR.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yln8(s t:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
let I:=fun x=>YiP x bs pl rows n bo arr tx log buf msg fence first ws kb X /\YqD s x in
eval s Yan=Some(ValWord(n2w 85)) ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
(forall h y r,reached Yz s(Yh guestFn_op_sstore)h ->
Yl h=Yl s ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yaf r ->
(forall ret,r=Some(panSem.Return ret) ->Yl t=Yl y) ->
I y /\Ya0 y ev rec) ->
evaluate(Yz,s)=(None,t) ->I t.
Proof.
intros builder I Fetch M Fe Gap Low Before After Ws Body Call.
set(en_d:=YaY s(n2w 85)).
pose proof(Yis Yz s s t _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t _ k(proj1 M)Fetch Call W)as(z & j & J & Result).
assert(Good:exists r,evaluate(dispatcher,en_d)=(r,z) /\Yaf r).
{ destruct Result as[(rv & Run & _)|(exn & h & Run & _)];[eexists;exact(conj Run Logic.I)|eexists;exact(conj Run eq_refl)]. }
destruct Good as(r & Run & Ok).
assert(Found:exists y,Yl z=Yl y /\I y /\Ya0 y ev rec).
{ assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM Yz s en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exists y;split;[exact Fin|].
refine(Body h y _ Visit Eq Eval Logic.I _).
intros _ _;destruct Result as[(rv & R & -> & _)|(exn & hd & R & _)].
+ exact Fin.
+ fold en_d in R;rewrite Run in R;discriminate R.
- change(tag=strlit "EvmErr")in Ok;subst tag.
destruct(YyL Yz s en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exists y;exact(conj Fin(Body h y _ Visit Eq Eval eq_refl(fun ret E=>ltac:(discriminate E)))). }
destruct Found as(y & SF & ((RT & item & address & inner & (Place & Prefix) & Loc & High & Clear & Rows & Sep) & Motion) & Stack).
set(Q:=fun x:S=>memaddrs x=memaddrs y /\be x=be y /\
(forall name,List.In name Yie ->FLOOKUP(globals x)name=FLOOKUP(globals y)name) /\
(forall a,w2n a+8<=scratchStart ->memory x a=memory y a)).
assert(Keep:forall u v,YRQ u v ->(forall a,w2n a+8<=scratchStart ->memory v a=memory u a) ->Q u ->Q v).
{ intros u v Frame Write(Dom & Byte & Keys & Words).
assert(Data:memaddrs v=memaddrs u /\be v=be u /\
(forall name,List.In name Yie ->FLOOKUP(globals v)name=FLOOKUP(globals u)name)).
{ destruct Frame as[E|(_ & D & B & K & _)];[|exact(conj D(conj B K))].
split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]].
intros;now rewrite(f_equal(@globals 64 _)E:globals v=globals u). }
destruct Data as(D & B & K).
split;[now rewrite D|split;[now rewrite B|split]].
- intros name A;now rewrite K,Keys by exact A.
- intros a H;now rewrite Write,Words by exact H. }
destruct(Yc7r bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner Before After Q Keep s t _ ev rec Fetch M Fe Low Gap
ltac:(intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as <- <-;
split;[exact(YcK y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner Before After SF Rows)|];
split;[refine(Keep y z(or_introl SF)_ _);[intros;now rewrite(f_equal(@memory 64 _)SF:memory z=memory y)|unfold Q;repeat split;intros;reflexivity]|
exact(YhF y z ev rec(f_equal(@Yx _)SF)Stack)])Call)
as(Next & (Dm & Byte & Keys & Words) & _).
assert(PC:YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yxj ws item kb bs pl rows n bo arr tx log builder msg fence first y t _ _ Dm Byte Words Prefix).
+ intros name A;apply Keys;apply in_or_app;now left.
+ rewrite(Yao _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 M)eq_refl _ _ Call).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)).
}
split;[|exact(YcYl s y t ws item(proj1 Prefix)(proj1 PC)Motion)].
split;[exact(Yiz y t bs tx msg fence first X RT Dm Byte Keys Words)|].
exists item,address,inner;refine(conj(conj _ PC)(conj Loc(conj High(conj Clear(conj Next Sep))))).
- apply(YgX y t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
pose proof Prefix as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max;intros;apply Words;lia.
Qed.
End QbDV.

Module QdGW.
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
Import QT Qax QaM QjK Qao Qi8 Qa3 Qcaf.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Definition no_setter:=excludes_site(fun _=>false)(fun f=>negb(bool_decide(f=strlit "set_storage"))).
Lemma Yg5h {F} p(s:state 64 F)q u args:
lreach p s q u ->YJ q(strlit "set_storage")args ->no_setter p=true ->False.
Proof.
intros Lex Here Absent.
assert(B:no_setter q=true).
{ clear Here;induction Lex as[|a b c d L IH Step];[exact Absent|].
destruct Step;unfold no_setter in *;cbn[excludes_site]in IH;
try apply andb_true_iff in IH as[_ IH];try apply andb_true_iff in IH as[U V];
try exact IH;try assumption;destruct(negb _);assumption. }
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];
unfold no_setter in B;cbn[excludes_site]in B;repeat match type of B with context[match ?o with _=>_ end]=>destruct o end;discriminate B.
Qed.

Fixpoint setter_tail(p:prog 64):option(prog 64):=
if Yda1 p then Some p else match p with
|Dec _ _ _ b=>setter_tail b
|DecCall _ _ f _ b=>if bool_decide(f=strlit "set_storage")then None else setter_tail b
|Seq a b=>if no_setter a then setter_tail b else None
|_=>None end.

Lemma Yk9o {F} p:forall(s x:state 64 F)q args,setter_tail p=Some YbzE ->
lreach p s q x ->YJ q(strlit "set_storage")args ->
caller_path Yda1 YbzE x p s /\
q=panLang.Call(Some(None,None))(strlit "set_storage")YcbO.
Proof.
assert(Base:forall a(s x:state 64 F)q args,a=YbzE ->
lreach a s q x ->YJ q(strlit "set_storage")args ->
caller_path Yda1 YbzE x a s /\
q=panLang.Call(Some(None,None))(strlit "set_storage")YcbO).
{ intros a s x q args -> Lex Here.
destruct(Yew _ _ _ _ _ Lex)as[[-> _]|[L|(u & _ & L)]];[contradiction| |].
- destruct(Ybg4 _ _ _ _ _ _ L)as[[-> ->]|(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & Bad & _)];[split;[constructor|];reflexivity|discriminate Bad].
- exfalso;exact(Yg5h _ _ _ _ _ L Here eq_refl). }
induction p;intros st sx prog0 actual Check Lex Here;cbn[setter_tail]in Check;
try discriminate Check.
all: try(destruct(Yda1 _)eqn:Mark in Check;
[apply(f_equal(fun o=>match o with Some v=>v|None=>YbzE end))in Check;cbn in Check;rename Check into E;exact(Base _ _ _ _ _ E Lex Here)|]).
all: try discriminate Check.
- destruct(Yl1 _ _ _ _ _ _ _ Lex)as[[-> _]|(v & E & Sh & L)];[contradiction|].
destruct(IHp _ _ _ _ Check L Here)as(Path & Eq).
split;[eapply after_dec;eassumption || reflexivity|exact Eq].
- destruct(no_setter p1)eqn:No in Check;[|discriminate Check].
destruct(Yew _ _ _ _ _ Lex)as[[-> _]|[L|(u & A & L)]];[contradiction|exfalso;exact(Yg5h _ _ _ _ _ L Here No)|].
destruct(IHp2 _ _ _ _ Check L Here)as(Path & Eq).
split;[eapply after_seq;eassumption|exact Eq].
- destruct(bool_decide _)eqn:No in Check;[discriminate Check|].
destruct(Yhi _ _ _ _ _ _ _ _ Lex)as[[-> _]|(b & ls & rt & v & u & E & Run & Sh & Rt & L)].
+ destruct Here as[Eq _];rewrite Eq in No;discriminate No.
+ destruct(IHp _ _ _ _ Check L Here)as(Path & Eq).
split;[eapply after_bind;eassumption || reflexivity|exact Eq].
Qed.

Lemma Ylh9:setter_tail(Yh guestFn_op_sstore)=Some YbzE.
Proof. vm_compute;reflexivity. Qed.
End QdGW.

Module QdGX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau.
Import Qp5 QnZ Qaob QdT QgG QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import QaO1 Qayi Qav Qak QY.
Import Qx8 Qbs Qa0.
Import QQf QT9 QaMM Qbe Qag QbN Qgh.
Import QBj Qip Qcp QaW Qaa Qn4.
Import QfE Qao Qcu QcA Qdw Qcm QfN QfW QaVW.
Import SourceSemantics.
Import Qcs.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qah.entry_ok k Yq1)(functions guestAst)&&keeps_key k Yq1 after_block_read)Yv2=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaj.
Local Opaque guestAst Yi.
Import QGG Qx2 Qu7 Qim Qcd QaG.
End QdGX.

Module QdGY.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QFQ.
Import QR6.
Import Q6C QoM.
Import QU Qaf QacC Qb9l Qbs Qaa Qac.
Import QY Qcaf QaI Qat.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
End QdGY.

Module Qbcv.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QFQ.
Import QR6.
Import Q6C QoM.
Import QU Qaf QacC Qb9l Qbs Qaa Qac.
Import QY Qcaf QaI Qat.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Import QdGY QaX QjN Qgh QwK.
Local Opaque guestAst.




Definition Ydal:=Seq(discard "pc_add"[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))):prog 64.
End Qbcv.

Module QdGZ.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import Qu7 Ql2 QeH Qah.
Import QGG QC5 Qx8 Qav.
Import QaLe QdGX QBj Qip Qcp Qgh QsQ Qht Qba QaW Qn4 QdV Qbs QCG Qjx QaVW Qcs.
Import SourceSemantics.
Import Qrw QbR Qai Qan Qaj Qa0 QcS.
Local Opaque guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QaR Qau.
Import Qbcv Qak QaF QaJ Qfb QwK.
Lemma YlhR {F}(s t:state 64 F)frame ret:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord frame) ->
evaluate(Ydal,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,a<>frame ->memory t a=memory s a.
Proof.
intros C Ev Run;destruct(Ya5V _ _ _ _ _ _ s t ret C(proj2 Yb11)Run)as(rv & u & Pc & Finish).
pose proof(Yjk _ _ _ _ Finish)as Frame.
lazymatch type of Pc with evaluate(_,?x)=_=>set(en:=x)in * end.
change(FLOOKUP(globals en)(strlit "ev")=Some(ValWord frame))in Ev.
unfold Yh in Pc;cbn[guestFn_pc_add body]in Pc.
destruct(YcM _ _ _ _ _ _ Pc)as(v & Write & Return).
destruct(Yuk _ _ _ _ Write)as(value & V);destruct(YDM _ _ _ _ V)as(x & y & _ & _ & ->).
destruct(YbE _ _ _ _ _ _(Ydy en _ frame 0 Ev)V Write)as(_ & _ & Keep).
destruct(Ybi _ _ _ _ Write)as(_ & G).
pose proof(Yjk _ _ _ _ Return)as Exit.
assert(E:Yl t=Yl v)by exact(eq_trans Frame Exit).
split;[change(globals(Yl t)=globals en);rewrite E;exact G|].
intros a Ne;change(memory(Yl t)a=memory en a);rewrite E;apply Keep;rewrite(proj1 WORD_ADD_0);congruence.
Qed.
End QdGZ.

Module QbDW.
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
Import QjN QT QaJ Qak QaE QaV QwK QeV Qaf Qao QJ QfY Qac QdGW Qgh Qbf QaG QN Qa3 QdGZ Qcaf Qbcv Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Lemma Yc9d {F}(h x z y:state 64 F)site args body ls rt v r:
code h=Yi ->evaluate(opcode,h)=(r,y) ->Yaf r ->
lreach opcode h site x ->YJ site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
exists ret u fin,r=Some(panSem.Return ret) /\Yl u=Yl z /\
code u=Yi /\evaluate(Ydal,u)=(Some(panSem.Return ret),fin) /\
Yl y=Yl fin.
Proof.
intros C Run Good Lex Here En Writer.
destruct(Yk9o _ _ _ _ _ Ylh9 Lex Here)as(Path & Eq).
subst site;destruct Here as(_ & <-).
pose proof(YN _ _ C _ _(Yac _ _ _ _ Lex))as Cx.
destruct(evaluate(YbzE,x))as[out fin]eqn:Tail.
destruct(Yjy _ _ _ _ _ Path _ _ Tail)as(last & Eval & Exit).
rewrite Run in Eval;injection Eval as <- <-.
unfold YbzE in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
rewrite fix_clock_evaluate in Tail.
destruct En as(vs & Args & Look & Tick).
match type of Tail with context[evaluate(?call,x)]=>rewrite(evaluate_eqn call)in Tail end.
cbn[evaluate_body]in Tail;rewrite Args,Look in Tail.
destruct(clock x=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Writer in Tail.
destruct(negb _)in Tail;[injection Tail as Bad _;subst r;contradiction|].
set(u:=set_locals(locals x)z).
change(evaluate(Ydal,u)=(r,fin))in Tail.
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Writer)Cx)).
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- exists ret,u,fin;exact(conj eq_refl(conj eq_refl(conj Cu(conj Tail Exit)))).
- change(tag=strlit "EvmErr")in Good;subst tag.
exfalso;exact(Yjh(Ydal,u)Cu ltac:(vm_compute;reflexivity)_ _ Tail exn eq_refl).
Qed.

Lemma Yc9j {F}(z u fin t:state 64 F)ret ev bs pl rows n bo arr tx log builder msg fence first:
Yl u=Yl z ->code u=Yi ->
evaluate(Ydal,u)=(Some(panSem.Return ret),fin) ->Yl t=Yl fin ->
YD fin ev ->scratchStart<=w2n ev ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
Yak z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros U C Run T Act Low Tables.
assert(G:globals fin=globals u).
{ destruct(Ya5V _ _ _ _ _ _ u fin ret C(proj2 Yb11)Run)as(rv & endpc & Pc & Finish).
unfold Yh in Pc;cbn[guestFn_pc_add body]in Pc.
destruct(YcM _ _ _ _ _ _ Pc)as(v & Write & Return).
pose proof(eq_trans(Yjk _ _ _ _ Finish)(Yjk _ _ _ _ Return))as Eq.
change(globals(Yl fin)=globals u);rewrite Eq;exact(proj2(Ybi _ _ _ _ Write)). }
unfold YD in Act;rewrite G in Act.
destruct(YlhR u fin ev ret C Act Run)as(_ & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(Ycd u z bs pl rows n bo arr tx log builder msg fence first(eq_sym U)_).
pose proof(Ycd t fin bs pl rows n bo arr tx log builder msg fence first(eq_sym T)Tables)as Post.
pose proof Post as(hp & old & fresh & warm & Ptr & A & Bound & _).
refine(YTM fin u bs pl rows n bo arr tx log builder msg fence first hp hp
Post Ptr _ A(conj(N.le_refl _)Bound)_ _(eq_sym D)(eq_sym B)_).
- unfold Yo;rewrite <-G;exact Ptr.
- now rewrite G.
- now rewrite G.
- intros a H;symmetry;apply Words;change(w2n hp<=scratchStart)in Bound;intro E;subst a;lia.
Qed.
End QbDW.

Module Qccu.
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
Import QlV QcH QhC Qb9 QfR Qas QT QU Qan QaK QaD Qsk Qn5 Qai QJ Qcn QeR QcMi Qiv QaG QaR QN QG QcC Qae.
Import QY QaBJ.
Import Q2T QbgR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem Yk8C input ctxt s0 k lower s t bs pl rows n bo arr tx log buf msg fence first X target kb ret sys ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys body s ->Yba start ws ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall p,Yj s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
((Yb4 s bs tx msg fence first target /\YbS s bs tx) \/
(account_key_phase true s tx target /\YeJ s bs target /\
(w2n target<=w2n log \/ (w2n Yy<=w2n target /\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yak t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
YiP s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
YiP t bs pl rows n bo arr tx log buf msg fence first ws kb X /\
(forall origin,YqD origin s ->YqD origin t).
Proof.
intros D start Sys FromSys Work U P Links Buf Sponge B L Addr Key Route Run Time RM
(RT & item & address & inner & Cache & Gaps & Disjoint & High & Rows & Away).
set(builder:=BuilderKeyBuffer buf).
pose proof(proj2 Cache)as Prefix.
set(Full:=fun b len=>X b len \/YnD ws item b len).
assert(RX:YZ s bs tx msg fence first Full).
{ refine(Yd8 s bs tx msg fence first Full _(YhY s bs tx msg fence first _ _ RT
(YDR s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix))_).
intros b len[Pkt|Part];[now left|right;now right]. }
destruct(Yk8L input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first first address inner target kb ret Full sys ws item
D Sys FromSys Work U P Rows RX Away Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint
(fun b len Seg _=>or_intror(or_intror Seg)))as(Live & Placed & Own & next & Result & Gap).
split;[|intro origin;exact(YcYl origin s t ws item(proj1 Prefix)Live)].
split;[exact(Yd8 t bs tx msg fence first X Full Own(fun b len Pkt=>or_introl Pkt))|].
exists item,address,next;refine(conj(conj Placed _)(conj Gaps(conj Disjoint(conj High(conj Result Gap))))).
destruct Prefix as(_ & Sep & KeyGap & _).
refine(YNO t ws item kb bs pl rows n bo arr tx log builder msg fence first Live Sep KeyGap _).
refine(Yd8 t bs tx msg fence first _ _(YhY t bs tx msg fence first _ Full RM Own)_).
intros b len[Part|Part];[now left|right;now right].
Qed.

Lemma YewX {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb:
Ydx0 s bs pl rows n bo arr tx log builder msg fence first kb(fun addr _=>w2n tx+72<=w2n addr) ->
forall p,Yj s tx 32=Word p ->w2n tx+72<=w2n p.
Proof.
intros(_ & prior & addr & lo & inner & Floor & reg & (rn & _ & _ & Dir & _) & _)p At.
destruct Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
rewrite At in Slot;injection Slot as Eq;now rewrite Eq,Id.
Qed.
End Qccu.

Module Qbxz.
Import QdM QTD QaA.
Import QIf Qad QuV.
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
Import Qi7 Qavl QhC Qan5 Qb9 QaGe Qiw Qas QY QT Qan QaK Qap Qnl QaD Qhk QQ Qsk Qn5 Qai Qao QJ Qcn QeR QaEK QaBJ Qiv Qw4 Qccu Qaa QaG QN Qa3 QG Qae.
Import Q2T QbgR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YhdI input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached QG.entry_call start Yz sys ->
reached Yz sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n kb+128<=w2n log ->
mapped h ->YG ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args p ls rt ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YBt x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
Yak z bs pl rows n bo arr tx log builder msg fence first ->
YiP x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall address lo,(forall hp,Yo x hp ->lo<=w2n hp) ->
YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
YjE z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo /\QdM.account_snapshot x z bs tx) /\
YiP z bs pl rows n bo arr tx log buf msg fence first ws kb X /\
(forall origin,YqD origin x ->YqD origin z).
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L(Input & Mode0)Run Time RM Bundle.
destruct(YTt h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(Body & Addr & Key);subst p.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
pose proof(YCr x s bs pl rows n bo arr tx log buf msg fence first ws kb X B L
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Bundle)as Init.
pose proof Init as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & (_ & _ & _ & _ & _ & Tables & _) & _) & _).
pose proof(YdD x s bs tx eq_refl(proj1 Input))as Ix.
pose proof(proj2(YatI x s bs tx msg fence first(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard))
(Ya1 x s bs tx msg fence first eq_refl)Mode0))as Query.
change(YcL bs target \/Yb4 s bs tx msg fence first target)in Query.
assert(ModeKey:(Yb4 s bs tx msg fence first target /\YbS s bs tx) \/
(account_key_phase true s tx target /\YeJ s bs target /\
(w2n target<=w2n log \/ (w2n Yy<=w2n target /\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:Qhk.YdQ s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(YfL s bs tx target Ix Mode)as(T & Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
split.
{ intros address lo Lower Live.
destruct(Yi6r input ctxt s0 k lower s z bs pl rows n bo arr tx log buf msg fence first X target kb v sys ws address lo
D Sys(Yn _ _ _ _ _ _ Path Visit)Work U Pair
(YewX x bs pl rows n bo arr tx log builder msg fence first kb Input)
Room Low B L Addr Key ModeKey Run Time RM Lower Init
(YXC x s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live))as(Next & Snap).
exact(conj Next(Ycb x s z bs tx
(YdM x x s bs tx eq_refl(Yja x bs tx))Snap)). }
exact(Yk8C input ctxt s0 k lower s z bs pl rows n bo arr tx log buf msg fence first X target kb v sys ws
D Sys(Yn _ _ _ _ _ _ Path Visit)Work U Pair
(YewX x bs pl rows n bo arr tx log builder msg fence first kb Input)
Room Low B L Addr Key ModeKey Run Time RM Init).
Qed.

Theorem YdbB input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached QG.entry_call start Yz sys ->
reached Yz sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n kb+128<=w2n log ->
mapped h ->YG ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args p ls rt ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YBt x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
Yak z bs pl rows n bo arr tx log builder msg fence first ->
YiP x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
YiP z bs pl rows n bo arr tx log buf msg fence first ws kb X /\
(forall origin,YqD origin x ->YqD origin z).
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Input Run Time RM Bundle.
exact(proj2(YhdI input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v
D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Input Run Time RM Bundle)).
Qed.
End Qbxz.

Module QbDX.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import HostMemory.
Import QcH Qlb QT Qax Qcu QbO Qct QfC Qf1 Qao QJ Q2T QaS QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Definition Yhdy(p:prog 64):bool:=
match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "get_storage" \/ f=strlit "get_storage_original")
|_=>false end.

Local Example store_floor_checks:
forallb(YaE Yhdy writer_family)(functions guestAst)=true /\
YjK[]opcode=true /\YhO opcode=true /\
excludes_site YlV Yl9 opcode=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YloJ {F}(s x:state 64 F)low site f args:
code s=Yi ->YaG low(globals s) ->reached opcode s site x ->
YJ site f args ->(f=strlit "get_storage" \/ f=strlit "get_storage_original") ->
YaG low(globals x).
Proof.
intros Code Init At Here Name.
destruct store_floor_checks as(Table & Marks & Pure & NoInit).
assert(NoReset:forall p z a,reached opcode s p z ->YJ p(strlit "mem_init")a ->False).
{ intros p z a Visit Hit;destruct permanent_sponge_checks as(Closed & _).
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct p;cbn[YJ]in Hit;try contradiction;destruct Hit as[-> _];discriminate Off. }
refine(Ym0 opcode s low Code NoReset Yhdy Table Marks Pure Init site x At _).
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];destruct Name as[->| ->];reflexivity.
Qed.

Lemma YloK {F}(s x y:state 64 F)site f args ws mid:
code s=Yi ->reached opcode s site x ->YJ site f args ->
(f=strlit "get_storage" \/ f=strlit "get_storage_original") ->
FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
YaA x ws mid ->YqD s x ->YqD x y ->YqD s y.
Proof.
intros Code At Call Name Same Mid First Second hp w item next H A B.
pose proof Mid as(h & Ptr & Rest).
pose proof A as(h0 & P & Al & Cap & Data).
unfold Yo in H,P;rewrite H in P;injection P as <-.
destruct(YloJ s x(w2n hp)site f args Code
(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))At Call Name)as(h1 & PH & Low & _).
unfold Yo in Ptr;rewrite Ptr in PH;injection PH as <-.
assert(Eq:w=ws).
{ destruct Data as(_ & K & _).
destruct Rest as(_ & _ & _ & Kx & _).
rewrite Same,K in Kx;now injection Kx. }
subst w.
intros b len Min Size Bound Clear.
exact(Second h ws mid next Ptr Mid B b len Min Size(N.le_trans _ _ _ Bound Low)
(First hp ws item mid H A Mid b len Min Size Bound Clear)).
Qed.
End QbDX.

Module Qa3l.
Import QdM QTD QaA.
Import Qcf QaV.
Import QdGP QdGQ QdGR QuV Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaA QiD Qkh QJf QGw Qf3 QvN Q84 QeD Qb9 QfR QaBG QCE QahW Quw Qiw Qas QY QT QlJ QRi Qfq QeJ Qan QoU QaK Qap QaE QbQ Qaj QuH QGB QaD QhE Qsb QdN QQ QbZ Qab QlB Qai Qao QJ QeR Qac Qag QaMo QgK QbDU QP7 Qao3 QaEK QaBJ Qi0 QB7 Qiv QbAs Qw4 QbuM QbDV QbDW QbKS Qbxy Qbxz Qapf QeX Qaa QaG QaR QN Qa3 QG Qaz Qby Qsq QaO QcC.
Import Q2T QbDX.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem Yhdc input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak addr0 low:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 85)) ->
evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->
YG ev ->w2n rec+104<=w2n ev ->YcZ s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yau s ->Ycx bs tx msg fence first s ev ->
lower<=clock t ->Ywo lower s ev rec ->Yab s ev ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yfm bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,YZ s bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,YcJ s p b len ->owns b len /\w2n msg+176<=w2n b) ->
Ycn s bs tx msg fence first frames ->
w2n YF<=w2n bs ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
(forall h site x args,reached Yz s opcode h ->lreach opcode h site x ->
YJ site(strlit "set_storage")args ->forall hp,Yo x hp ->low<=w2n hp) ->
YjE s bs pl rows n bo arr tx first log(n2w 0)addr0 builder msg fence first low ->
(YjE t bs pl rows n bo arr tx first log(n2w 0)addr0 builder msg fence first low /\QdM.account_snapshot s t bs tx) /\
((forall p r,List.In(p,r)frames ->forall b len,YcJ t p b len ->YcJ s p b len) ->
Yfm bs pl rows n bo arr tx log buf msg fence first t frames /\YqD s t).
Proof.
intros D start builder frames Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Res Sponge RuntimeEnd LowAt LiveS.
set(P0:=fun x:state 64 HostMemory.HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)addr0 builder msg fence first low).
pose proof X as(St & (Act & _) & Place).
pose proof(Yat1 input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(Yfb input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left & Right).
change(w2n hp<=scratchStart)in Lim.

destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)
as(Order & ws & item & WS & Work & PW & Loc & Placed & Cache & _).
pose proof(YKY s bs pl rows n bo arr tx log buf msg fence first frames ws item kb Storage Owner Res ltac:(lia)Cache)as Init.
pose proof(proj1 Cache)as(_ & _ & _ & _ & _ & Name & _).
enough(Branch:forall h z r,reached Yz s opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,z) ->Yaf r ->
(forall ret,r=Some(panSem.Return ret) ->Yl t=Yl z) ->
((YiP z bs pl rows n bo arr tx log buf msg fence first ws kb(YnT s frames) /\YqD s z) /\P0 z /\QdM.account_snapshot h z bs tx) /\
Ya0 z ev rec).
{ split.
- refine(Yi5g s t ev rec bs pl rows n bo arr tx log buf msg fence first addr0 low
Fetch Ms Fr Gap(Ycz s ev rec St)Before After _ Run).
intros h z r At E Body Flow Returned.
destruct(Branch h z r At E Body Flow Returned)as((_ & Post & Snap) & Stack).
exact(conj(conj Post(Ycb s h z bs tx
(YdM s s h bs tx E(Yja s bs tx))Snap))Stack).
- intro Back.
destruct(Yln8 s t ev rec bs pl rows n bo arr tx log buf msg fence first ws kb(YnT s frames)
Fetch Ms Fr Gap(Ycz s ev rec St)Before After Name
(fun h z r At E Body Flow Returned=>let Q:=Branch h z r At E Body Flow Returned in conj(proj1(proj1 Q))(proj2 Q))Run)as(Post & Motion).
split;[|exact Motion].
refine(Ydbs t bs pl rows n bo arr tx log buf msg fence first frames ws kb(YnT s frames)Post _).
intros p r In b len Alloc;exists p,r;exact(conj In(Back p r In b len Alloc)). }
intros h z r At E Body Flow Returned.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yh guestFn_op_sstore)h p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u Here;pose proof(Yn _ _ _ _ _ _ At Here)as Path.
destruct(Ylm input ctxt s0 k s p u D Site Path)as(b & Hb & Sk).
rewrite(YDW s u _(proj1 Ms)Path),Bs in Hb;injection Hb as <-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).

assert(Start:store_scratch s ev rec l z).
{ refine(YbQ6 s h z ev rec kb bs lower r l Mh Fr Gap K ltac:(lia)ltac:(lia)All(Frames h At E)_ Body Flow ltac:(lia)).
split;[exact(YgC s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
split;[exact(placeP_data s h ev rec l(f_equal(@Yx _)E)(conj St Place))|].
intros p _ _ _ Cell;exact(cellP_data s h ev rec p _(f_equal(@Yx _)E)Cell). }

assert(Writers:forall site args x body ls rt v y,
lreach opcode h site x ->YJ site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
Yak y bs pl rows n bo arr tx log builder msg fence first).
{ intros site args x body ls rt v y Lex Here En Writer.
destruct(Yc9d h x y z site args body ls rt v r(proj1 Mh)Body Flow Lex Here En Writer)
as(ret & u & fin & Result & U0 & Cu & Ep & Z).
refine(Yc9j y u fin t ret ev bs pl rows n bo arr tx log builder msg fence first U0 Cu Ep
(eq_trans(Returned ret Result)Z)_ _ RuntimeEnd).
- unfold YD;rewrite <-(f_equal(@globals 64 _)Z:globals z=globals fin).
exact(proj1(proj1(proj1(proj1(proj1 Start))))).
- pose proof(Ycz s ev rec St);lia. }
split;[|exact(proj1(proj1(proj1(proj1 Start))))].
enough(Post:(YiP z bs pl rows n bo arr tx log buf msg fence first ws kb(YnT s frames) /\YqD h z) /\P0 z /\QdM.account_snapshot h z bs tx).
{ destruct Post as((Out & Motion) & LiveZ);exact(conj(conj Out(Ya2I s h z z E eq_refl Motion))LiveZ). }
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact(proj1(proj1 St)). }
change sourceBase with 2701131776 in Lo.
refine(Yi5f h z ev bs pl rows n bo arr tx log buf msg fence first kb ws(YnT s frames)lower r addr0 low
Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Before Buffer After
(fun site x Lex=>All site x(Yac _ _ _ _ Lex))
_ _ Body Flow ltac:(lia)).
{ intros site f args x body ls rt v y Choice Lex Here((Pre & Prior) & LiveX & SnapX)En RunY EndY.
set(BundleY:=YiP y bs pl rows n bo arr tx log buf msg fence first ws kb(YnT s frames)).
assert(Still:BundleY /\ (forall origin,YqD origin x ->YqD origin y) ->BundleY /\YqD h y).
{ intros(R & T);exact(conj R(T h Prior)). }
assert(ReadStep:(f=strlit "get_storage" \/ f=strlit "get_storage_original") ->
((forall ad lo,YjE(set_locals ls(dec_clock x))bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo ->
YjE y bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo /\QdM.account_snapshot(set_locals ls(dec_clock x))y bs tx) /\
BundleY /\YqD x y) ->(BundleY /\YqD h y) /\P0 y /\QdM.account_snapshot h y bs tx).
{ intros NameF(Next & R & Transfer).
split.
2:{ destruct(Next addr0 low(YXC x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl LiveX))as(Ry & Sy).
exact(conj Ry(Ycb h(set_locals ls(dec_clock x))y bs tx
(YdM h x(set_locals ls(dec_clock x))bs tx eq_refl SnapX)Sy)). }
destruct Pre as(_ & nowitem & _ & _ & (_ & Prefix) & _).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Wsx & _).
assert(Wsh:FLOOKUP(globals h)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Name. }
exact(conj R(YloK h x y site f args ws nowitem(proj1 Mh)
(Yac _ _ _ _ Lex)Here NameF(eq_trans Wsx(eq_sym Wsh)) (proj1 Prefix)Prior Transfer)). }
pose proof(Yoe s h bs pl rows n bo arr tx log builder msg fence first ev aa ak
(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Lh.
pose proof(YcD s h ws item kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
destruct Choice as[->|[->|Other]].
- split;[apply Still|].
+ refine(YcCS h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
(YnT s frames)site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order
(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY).
+ destruct(Yi5i h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
(YnT s frames)site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order
(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY addr0 low LiveX)as(Ry & Sy).
exact(conj Ry(Ycb h x y bs tx SnapX Sy)).
- pose proof(Yu5 s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)
as(cm & addr & Ptr & Cell & Safe & Read).
assert(Gas:forall p i,Yj h p i=Yj s p i)
by(intros p i;change(Yj(Yl h)p i=Yj s p i);now rewrite E).
destruct(Yblz h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt
Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yac _ _ _ _ Reach))
Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(Yhx s h bs addr E Read)Ch(YnS s h ws bs E Placed)PW Lex Here En)
as(-> & _ & _ & Ready & Arg).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Visit.
apply(ReadStep(or_intror eq_refl));refine(YfbD(Yh guestFn_get_storage_original)input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v(YnT s frames)
D Site(Yn _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space
(or_introl eq_refl)RunY _ _).
+ rewrite Run;exact Time.
+ exact(YCr x c bs pl rows n bo arr tx log buf msg fence first ws kb(YnT s frames)
Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
- pose proof(Yu5 s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)
as(cm & addr & Ptr & Cell & Safe & Read).
assert(Gas:forall p i,Yj h p i=Yj s p i)
by(intros p i;change(Yj(Yl h)p i=Yj s p i);now rewrite E).
set(Gd:=(fun a _=>w2n tx+72<=w2n a):row_guard).
assert(Source:YaLi s bs pl rows n bo arr tx log builder msg fence first Gd /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)).
{ destruct Init as(_ & it & address & inner & (_ & C0) & _ & Log & _ & Rows & Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_ & ->).
pose proof Rows as(pr & (rn & _ & _ & Dir & _) & _).
destruct Dir as(hp0 & outer & members & _ & _ & Id & (_ & (_ & Slot) & _ & _ & _ & _ & J & _) & _).
split;[|exact J].
split;[exact(proj1 Storage)|exists ws,item,(n2w 0);split;[exact(proj1 C0)|]].
split;[exact Log|exists first,address,(w2n tx),inner;split].
- apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite <-Id;exact Slot].
- split;[exact Rows|intros q I p len c sz Part;exact(Sep q I p len c sz(or_intror(or_intror Part)))]. }
assert(L0:YfO h tx).
{ apply(proj2(Ygl s h tx msg E)).
destruct(Links bs tx Bs Ts)as(_ & Marks & _).
split;apply Marks;cbn;tauto. }
assert(Initial:Y4q h bs pl rows n bo arr tx log builder msg fence first kb item Gd).
{ destruct Init as(_ & it & address & inner & (_ & C0) & _ & Log & _ & Rows & Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_ & ->).
split;[exact Log|exists first,address,(w2n tx),inner;split].
- pose proof Rows as(pr & (rn & _ & _ & Dir & _) & _).
destruct Dir as(hp0 & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite <-Id;exact Slot].
- split.
+ exact(YcK s h bs pl rows n bo arr tx first log kb address builder msg fence first(w2n tx)inner Before After E
(YCn s bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first(w2n tx)inner ltac:(lia)Rows)).
+ intros q I p len c sz Part;exact(Sep q I p len c sz(or_intror(or_intror Part))). }
assert(Tracked:YBt h bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{ split.
- split;[exact(YdD s h bs tx E(proj2(proj2 Ix)))|].
destruct Initial as(_ & prior & a & lo & inner & OK & Rows & _).
exists prior,a,lo,inner;exact(conj OK Rows).
- split;[exact(Ya1 h h bs tx msg fence first eq_refl)|].
destruct(YfS bs tx msg fence first s h ev E Target)
as(p & value & Pm & Cm & KeyAt & _).
rewrite Gas,Ptr in Pm;injection Pm as <-.
rewrite Gas,Cell in Cm;injection Cm as <-;exact KeyAt. }
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
destruct Other as[->| ->].
2:{ assert(Warm:YlD bs pl rows n bo arr tx log builder msg fence first s).
{ exists ev,rec,aa,ak;exact(conj Fr(conj(Ycz s ev rec St)(conj Gap(conj(proj1 St)L)))). }
assert(Core:Yqc s)by(exists bs,tx;exact(conj Bs(conj Ts(proj2 Ix)))).
pose proof(YaLh input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd
D Site(proj1(proj1 St))Warm Core Links Target U Pair Cut Ms(proj2 Source) (proj1 Source)h At E kb cm addr K
(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell))as Calls.
assert(Join:((forall ad lo,(forall hp,Yo x hp ->lo<=w2n hp) ->
YjE x bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo ->
YjE y bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo /\QdM.account_snapshot x y bs tx) /\
BundleY /\ (forall origin,YqD origin x ->YqD origin y)) ->(BundleY /\YqD h y) /\P0 y /\QdM.account_snapshot h y bs tx).
{ intros(Next & Old);destruct(Next addr0 low(LowAt h site x args At Lex Here)LiveX)as(Ry & Sy).
exact(conj(Still Old)(conj Ry(Ycb h x y bs tx SnapX Sy))). }
apply Join;refine(YhdI input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first(YnT s frames)addr kb ws ev cm site args body ls rt v
D Site At U Pair Work ltac:(lia)Mh Fr Ev K ltac:(lia)Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
Lex Here En Sponge Before After _ RunY EndY(Writers site args x body ls rt v y Lex Here En RunY)Pre).
refine(YbPP h z ev bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)lower r site x args
Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Buffer After(fun q u Reach=>All q u(Yac _ _ _ _ Reach))
_ Tracked Body ltac:(lia)Lex Here).
intros site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 Tx En0 Run0 Low0.
exact(proj1(Calls site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 En0 Run0 Low0)Tx). }
destruct(Yckq input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Gd
D Site At U Pair Cut Work WS Before After Loc Mh L0 Lh Ev Fr K ltac:(lia)Space Order
(fun q u Reach=>All q u(Yac _ _ _ _ Reach))
Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(Yhx s h bs addr E Read)Ch(YnS s h ws bs E Placed)PW Buffer Initial Tracked Lex Here En)
as(-> & Arg & Rem & Ready).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Visit.
apply(ReadStep(or_introl eq_refl));refine(YfbD Yfg input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v(YnT s frames)
D Site(Yn _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space
(or_intror(conj eq_refl(conj Buffer(conj Rem(All site x(Yac _ _ _ _ Lex))))))RunY Cut _).
exact(YCr x c bs pl rows n bo arr tx log buf msg fence first ws kb(YnT s frames)
Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
}
split;[|split;[|exact(Yja h bs tx)];exact(YXC s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E LiveS)].
split.
2:{ intros hp0 ww prev0 post0 H0 AA0 BB0.
destruct(live_cache_unique h ww prev0 ww post0 AA0 BB0)as(_ & ->).
intros b0 len0 Min0 Size0 Bound0 Clear0;exact Clear0. }
refine(YCr s h bs pl rows n bo arr tx log buf msg fence first ws kb(YnT s frames)Before After _ Init).
split;[exact(f_equal(@globals 64 _)E)|split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]]].
intros;now rewrite(f_equal(@memory 64 _)E:memory h=memory s).
Qed.

Theorem Yloj input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 85)) ->
evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->
YG ev ->w2n rec+104<=w2n ev ->YcZ s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yau s ->Ycx bs tx msg fence first s ev ->
lower<=clock t ->Ywo lower s ev rec ->Yab s ev ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yfm bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,YZ s bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,YcJ s p b len ->owns b len /\w2n msg+176<=w2n b) ->
Ycn s bs tx msg fence first frames ->
(forall p r,List.In(p,r)frames ->forall b len,YcJ t p b len ->YcJ s p b len) ->
w2n YF<=w2n bs ->
YeG s t bs tx msg fence first ->
Yfm bs pl rows n bo arr tx log buf msg fence first t frames /\YqD s t.
Proof.
intros D start builder frames Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Res Back Sponge Regions.
pose proof Storage as(_ & _ & _ & addr0 & low & prior & _ & R & _).
destruct(Regions(YR bs pl rows n bo arr tx log builder fence first)(proj1 L))as(more & Rt & Sub).
refine(proj2(Yhdc input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak addr0 0
D Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Res Sponge
(Yd8 t bs tx msg fence first _ more Rt Sub)_(ex_intro _ prior(conj R _)))Back).
- intros;apply N.le_0_l.
- intros q H;apply N.le_0_l.
Qed.
End Qa3l.

Module QaJn.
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
Import QiD Qkh QeD Qb9 Qas QeJ Qan QoU QaK Qcc QaE QbQ Qaj QaD QQ QbS Qai QJ Qac Qlc Qmz Qot QGU Qi0 Qa3l QkL Qlr QA1 QeX QaR QN QG Qsq QcC.
Import Q2T.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem Yd0i input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YiM head msg owns ->YZ x bs tx msg fence first owns ->
YaK x ev rec tail ->Ym4 bs tx msg fence first x ->Yob head bs msg x ->
YlD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
Yab s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
YrE x msg ->Yrv x bs tx msg fence first ->Yau s ->lower<=clock t ->Ywo lower s ev rec ->
eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
YeG s t bs tx msg fence first ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yfm bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
YcJ t p b len ->YcJ s p b len) ->
Yfm bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\YqD s t.
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets(e & rr & aa & ak & _ & _ & _ & L)Buf Journal Stack(regions & Owned & All)Links Time Memory Fetch Run Move Nest X Reserved0 Old Back.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof L as((E & _) & Runtime & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YD in E,A;rewrite A in E;injection E as <-.
pose proof Runtime as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(Yzs input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:Yl5 bs tx msg fence first x ev).
{ destruct(classic(Ysu x ev rec tail))as[Saved|Missing].
- exact(YtE x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YtR head x bs tx msg fence first ev owns Query Rt
(YtT head bs msg x ev rec tail Targets Chain Missing)). }
pose proof(YfS bs tx msg fence first x s ev Eq Target)as T.
refine(Yloj input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
D Site Fetch Run X Fr Gap(proj2 L)U P Links T Time Memory Buf Before GapKey After Old _ Reserved0 Back Sponge Move).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Eq regions Owned)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Eq in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
Qed.
End QaJn.

Module QaJo.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QiD Qkh QeD QCE Qas Qgw QeJ Qan QaK Qcc QaE QbQ Qaj QaD QQ QbS QqM Qab QlB Qai QJ Qac Qv0 Qlc Qao3 Qarv Qmz QaLs QZ6 Qot QGU Qi0 QaGA Qatd QkL Qlr QA1 Qapf QaBp Qh5 QeX QaR QN QG Qsq QcC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YdbA input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YiM head msg owns ->YZ x bs tx msg fence first owns ->
YaK x ev rec tail ->Ym4 bs tx msg fence first x ->Yob head bs msg x ->
Yqc s ->YlD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
Yab s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
YrE x msg ->Yrv x bs tx msg fence first ->Yau s ->lower<=clock t ->Ywo lower s ev rec ->
eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
YeG s t bs tx msg fence first ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yfm bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
xinv ev rec tail l t /\YdV s t ev rec /\
(forall p,YdW s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets IxLive ActWarm Buf Journal Stack Owner Links Time Memory Fetch Run Move Nest X Reserved0 Old.
pose proof ActWarm as(e & rr & aa & ak & _ & _ & _ & L).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof L as((E & _) & Runtime & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YD in E,A;rewrite A in E;injection E as <-.
pose proof Runtime as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(Yzs input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:Yl5 bs tx msg fence first x ev).
{ destruct(classic(Ysu x ev rec tail))as[Saved|Missing].
- exact(YtE x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YtR head x bs tx msg fence first ev owns Query Rt
(YtT head bs msg x ev rec tail Targets Chain Missing)). }
set(builder:=BuilderKeyBuffer buf)in *.
assert(Clear:YcoT s msg((ev,rec)::tail)).
{ intros ws it Live p r I base len Rel;exact(proj1(proj2(proj2 Old))Reserved0 ws it Live p r I base len(or_introl Rel)). }
assert(Source:YaLi s bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))).
{ destruct Old as(Cache & Loc & High & Write).
assert(Access:Qv0.YdfZ bs pl rows n bo arr tx log builder msg fence first s((ev,rec)::tail)85).
{ refine(Yd6Z s _ bs pl rows n bo arr tx log buf msg fence first 85 Cache Loc(fun _=>Clear) (fun _=>Reserved0)_).
intros _;destruct Write as(address & lo & prior & BelowPrior & State & Floor & Gap0).
exists address,lo,prior;refine(conj(N.le_trans(w2n log) (w2n tx)lo ltac:(lia)BelowPrior)(conj State(conj Floor _))).
intros hp0 q Hp Ready Reg b0 len c sz Watch Seg;apply(Gap0 hp0 q Hp Ready Reg b0 len c sz);[|exact Seg].
destruct Watch as[(Rsv & p & r & I & Rel)|Cache0];[left|now right].
split;[exact Rsv|exists p,r;split;[exact I|left;exact Rel]]. }
destruct Access as[(ws & it & W & Low & Place & Case)|(_ & Case)];[|exact(proj1(Case eq_refl))].
destruct(Case eq_refl)as(floor & kb & address & lo & inner & Guard & Rows).
exact(Yhdi s bs pl rows n bo arr tx log builder msg fence first ws it floor kb address lo inner _
W Low Place ltac:(lia)Rows Guard). }
pose proof(proj1 X)as Entry.
pose proof(YdsB input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))
D Site(proj1(proj1 Entry))ActWarm IxLive
(YfS bs tx msg fence first x s ev Eq Target)U P(path_mapped _ _ _ _ M Site)
Sponge Before After
(YdZ5 input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))
D Site(proj1(proj1 Entry))ActWarm IxLive Links
(YfS bs tx msg fence first x s ev Eq Target)U P(path_mapped _ _ _ _ M Site)
Journal ltac:(rewrite Run;exact Time)Source))as Duties.

refine(Ygy3 input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak
D Site Fetch Run X Fr Gap(proj2 L)U P Time Memory Nest Buf Reserved0 Move
(Ydyk input ctxt s0 k lower s ev rec msg D Site U P ltac:(rewrite Run;exact Time)
(path_mapped _ _ _ _ M Site) (YdJl start lower s ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))Duties))
_).
intros p r I base len Rel watch Cell.
refine(YhdC s lower ev rec msg watch
(Ygyz input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first((ev,rec)::tail)
D Site ActWarm(proj1 Source)Reserved0 Clear p r I base len Rel watch Cell)
_ _).
2:{ intros h AtH EqH site args x' body ls rt v z Lex Call Q En Run' Time'.
apply(proj2(proj2(Duties h AtH EqH)site args x' body ls rt v z Lex Call Q En Run' Time')watch).
intros kb Kb Pass prior address lo items Guard Rows.
pose proof(Guard Reserved0 p r I base len Rel)as Away.
destruct Reserved0 as(owns0 & RT & Above).
destruct(Above p r I base len Rel)as(Own0 & High).
exists(Y6Z base len),base,len,prior,address,lo,items.
split.
- apply Pass;refine(Yd4 s bs tx msg fence first owns0 _ _ RT).
intros b0 n0(-> & ->);exact Own0.
- refine(conj(conj eq_refl eq_refl)(conj High(conj Cell(conj Away _)))).
exact(YcK x' (set_locals ls(dec_clock x'))bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
Before After eq_refl Rows). }
intros h AtH EqH site args x' body ls rt v z Lex Call En Run' Time'.
pose proof(YfS bs tx msg fence first x s ev Eq Target)as Ta.
destruct(YbFR input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first
D Site AtH EqH(proj1(proj1 Entry))ActWarm IxLive Ta(proj1 Source))
as(_ & kb & cm & target & _ & _ & Kb & _ & _ & PtrH & CellH & _).
exact(proj2(YaLh input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))
D Site(proj1(proj1 Entry))ActWarm IxLive Links Ta U P ltac:(rewrite Run;exact Time)
(path_mapped _ _ _ _ M Site)Journal Source
h AtH EqH kb cm target Kb PtrH CellH site(strlit "get_storage")args x' body ls rt v z
(or_intror(or_intror eq_refl))Lex Call En Run' Time')eq_refl watch).
Qed.
End QaJo.
