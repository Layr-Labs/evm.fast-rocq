From Candidate Require Import ProofBatch0006 ProofBatch0001 ProofBatch0000 ProofBatch0003 ProofBatch0005 ProofBatch0007 ProofBatch0002 ProofBatch0010 ProofBatch0009 ProofBatch0011 ProofBatch0004 ProofBatch0038 ProofBatch0037 ProofBatch0081 ProofBatch0012 ProofBatch0040 ProofBatch0025 ProofBatch0073 ProofBatch0039 ProofBatch0046 ProofBatch0032 ProofBatch0024 ProofBatch0066 ProofBatch0023 ProofBatch0022 ProofBatch0067 ProofBatch0036 ProofBatch0057 ProofBatch0063 ProofBatch0021 ProofBatch0047 ProofBatch0054 ProofBatch0029 ProofBatch0018 ProofBatch0014 ProofBatch0055 ProofBatch0013 ProofBatch0056 ProofBatch0035 ProofBatch0008 ProofBatch0058 ProofBatch0082 ProofBatch0074 ProofBatch0079 ProofBatch0044 ProofBatch0051 ProofBatch0083 ProofBatch0062 ProofBatch0077 ProofBatch0076 ProofBatch0059 ProofBatch0064 ProofBatch0045 ProofBatch0075 ProofBatch0078 ProofBatch0019 ProofBatch0065 ProofBatch0043 ProofBatch0053 ProofBatch0049 ProofBatch0026 ProofBatch0080 ProofBatch0071 ProofBatch0041 ProofBatch0034 ProofBatch0060 ProofBatch0020 ProofBatch0061 ProofBatch0072 ProofBatch0052 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0033 ProofBatch0030 ProofBatch0031 ProofBatch0070.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
Module QbE4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab Qax QdH QZ.
Import asm.
Import QmZ QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qae Qad Qbe QU QaA Qap QZ Qa7 QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q4b QaS Qac QP5.
Import SourceAllocation.
Import QE1 QfB Qs7 Qbu Qa2.
Import QT QN QU Qcf Qa4 QaQ Qap QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ QbK Qaq Qac Qbo QEx Qa2 Qvj QwK QMy QtD Qdu Qnh Qfa Qar Qaj QfB Qs7 Qbu QaS Qae Qad Qa4 QaG Qgp QBh Qkh.
Open Scope N_scope.
Import QfB QaR.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.
Import QV0 QMy Qkh QBh QdM QbK Qs7 QAB.
Local Opaque Yi guestAst evaluate.
Import QbDr ProtectedGlobal QbDs QAB.
Import Qg2 QdU Qar QbD QdM QBh Qs7 QfB QbE3 QbDu.
Local Opaque Yi guestAst evaluate.
  Definition YfQE {F}(en:state 64 F)hp0 bs tx msg owns ev rec tail l(x:state 64 F):=xinv ev rec tail l x/\Yad x ev/\YZ x/\YfPL en x hp0 bs tx msg owns((ev,rec)::tail) /\ FLOOKUP(globals x)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\FLOOKUP(globals x)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\ memaddrs x=memaddrs en/\be x=be en/\exists h,Yn x h/\aligned 3 h/\w2n hp0<=w2n h<=w2n Yy.
Lemma YfQF {F}(en x y:state 64 F)root stack hp0 bs tx msg owns ev rec tail l:nested_frames root stack((ev,rec)::tail) ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->YfQE en hp0 bs tx msg owns ev rec tail l x ->YfQE en hp0 bs tx msg owns ev rec tail l y.
Proof.
intros N Eq D B(Lx&Bf&Ba&Fz&Kb&Kt&Dx&Bx&h&Hh&Ah&Sh).
pose proof(f_equal fst Eq:memory y=memory x)as Mem;pose proof(f_equal snd Eq:globals y=globals x)as G.
split;[exact(YfR x y root stack ev rec tail l N Eq D Lx)|].
split;[exact(Yem x y ev Eq Bf)|].
split;[unfold YZ,YaH in*;rewrite G;exact Ba|].
split;[exact(YfPN en x y hp0 bs tx msg owns _ Mem Fz)|].
rewrite G,D,B;unfold Yn;rewrite G;exact(conj Kb(conj Kt(conj Dx(conj Bx(ex_intro _ h(conj Hh(conj Ah Sh))))))).
Qed.
  Lemma YfQG {F}(en x y:state 64 F)root stack hp0 bs tx msg fence first owns ev rec tail l:nested_frames root stack((ev,rec)::tail) ->Y7 en bs tx msg fence first owns ->Yn en hp0 ->YvQ en ev rec tail ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->(forall a,w2n a+8<=w2n hp0 \/scratchStart<=w2n a ->memory y a=memory x a) ->YfQE en hp0 bs tx msg owns ev rec tail l x ->YfQE en hp0 bs tx msg owns ev rec tail l y.
Proof.
intros N Ren H0 Pen G D B Keep(Lx&Bf&Ba&Fz&Kb&Kt&Dx&Bx&h&Hh&Ah&Sh).
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
assert(Fr:forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\YcG en p r).
{ pose proof Pen as(ActE&TlE&_).
intros p r[E|I];[injection E as<- <-;exact(conj Fe ActE)|split;[exact(proj2(Ymh _ _ _ _ _ N p r I))|exact(TlE p r I)]]. }
split;[exact(YfPP en x y root stack ev rec tail l hp0 N H0 Pen(proj2 Fz)G D Keep Lx)|].
split;[|split;[|split;[exact(frozen_frame en x y hp0 bs tx msg fence first owns _ Ren H0 Fr Keep Fz)|]]].
- exact(proj1(YfPQ x y ev Fe G(fun a A=>Keep a(or_intror A))Bf Ba)).
- exact(proj2(YfPQ x y ev Fe G(fun a A=>Keep a(or_intror A))Bf Ba)).
- rewrite G,D,B;unfold Yn;rewrite G;exact(conj Kb(conj Kt(conj Dx(conj Bx(ex_intro _ h(conj Hh(conj Ah Sh))))))).
Qed.
Import Qa4 Qcf QMy QCw QrV Qad Qbt Qax Qmv Qe0 QbK QQ.
Import SourceSemantics.
Local Opaque Yi guestAst evaluate.
Definition YfQH:=map strlit["heap_ptr";"bs";"ts"].
Lemma YfQI {F}(x t:state 64 F)f args p ls rt r: (forall key,List.In key YfQH ->preserves_key key 8 f=true) ->panSem.code x=Yi ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->forall key,List.In key YfQH ->FLOOKUP(globals t)key=FLOOKUP(globals x)key.
Proof.
intros K C(vs&_&L&_)E key In;rewrite C in L.
exact(YbM key 8 f(K key In)vs p ls rt L(set_locals ls(dec_clock x))t r C E).
Qed.
  Lemma YfQJ {F} root(start en:state 64 F)rootf stack ev rec tail l hp0 bs tx msg owns:mapped start ->nested_frames rootf stack((ev,rec)::tail) ->forall site args,YJ site(strlit "alloc")args ->YcR root start(YfQE en hp0 bs tx msg owns ev rec tail l)site(strlit "alloc")args.
Proof.
intros M N site args Here x p ls rt r t At(Lx&Bf&Ba&Fz&Kb&Kt&Dx&Bx&h&Hh&Ah&Sh)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YfPJ root start ev M site args Here x p ls rt r t At(conj Bf Ba)Enter Body Fl)as(Bft&Bat).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(YfOy _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
destruct(Yed _ _ _ _ _ _ _ _ Yey Look)as(bytes& -> &Arg& ->).
destruct(Yd8(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h1&Orig&Room&Limit&_&Mem&G).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord h1))in Orig.
unfold Yn in Hh;rewrite Hh in Orig;injection Orig as<-.
assert(Gk:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction Nk;exact(eq_sym E)|reflexivity]. }
assert(Gq:FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(Yac h bytes))).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
pose proof(Room(proj2 Sh))as Up.
assert(Grow:forall low,YaJ low(globals x) ->YaJ low(globals t)).
{ intros low(h2&H2&L2&U2);rewrite Hh in H2;injection H2 as<-;exists(Yac h bytes);split;[exact Gq|lia]. }
split;[exact(YfPF x t rootf stack ev rec tail l N Mem Dom Gk Grow Lx)|].
split;[exact Bft|split;[exact Bat|split;[exact(YfPN en x t hp0 bs tx msg owns _ Mem Fz)|]]].
rewrite !Gk by(intro E;discriminate E).
split;[exact Kb|split;[exact Kt|split;[change(memaddrs t=memaddrs en);rewrite Dom;exact Dx|split;[change(be t=be en);rewrite Be;exact Bx|]]]].
exists(Yac h bytes);split;[exact Gq|split;[exact(YmB h bytes)|lia]].
Qed.
  Lemma log_calls {F}(start en:state 64 F)rootf stack ev rec tail l hp0 bs tx msg fence first owns:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_log)en ->mapped en ->nested_frames rootf stack((ev,rec)::tail) ->Y7 en bs tx msg fence first owns ->Yn en hp0 ->forall site f args,YfPh f=true ->YJ site f args ->YcR(Yh guestFn_op_log)en(YfQE en hp0 bs tx msg owns ev rec tail l)site f args.
Proof.
intros Cs Root M N Ren H0 site f args B Here.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
apply Ync in B;cbn in B.
assert(Stack:(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->YcR(Yh guestFn_op_log)en(YfQE en hp0 bs tx msg owns ev rec tail l)site f args).
{ intros Name x p ls rt r t At(Lx&Bf&Ba&Fz&Kb&Kt&Dx&Bx&h&Hh&Ah&Sh)Enter Body Fl.
assert(Se:YcN f=true)by(destruct Name as[->|[->| ->]];reflexivity).
destruct(YfPM _ en en rootf stack ev rec tail l hp0 bs tx msg fence first owns M N Ren H0 site f args Se Here x p ls rt r t At(conj Lx Fz)Enter Body Fl)as(Lt&Fzt).
destruct(YwD _ en ev rec M Fe site f args Name Here x p ls rt r t At(conj(proj1 Lx)(conj Bf Ba))Enter Body Fl)as(_&Bft&Bat).
destruct(YDF _ en x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1(proj1 Lx))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl)as(_&Keys&_).
assert(Kin:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YTQ)by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];cbv[YTQ Yd96 Yjt Ynv];cbn;auto 12).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
split;[exact Lt|split;[exact Bft|split;[exact Bat|split;[exact Fzt|]]]].
rewrite(Keys _(Kin _(or_intror(or_introl eq_refl)))),(Keys _(Kin _(or_intror(or_intror(or_introl eq_refl))))).
split;[exact Kb|split;[exact Kt|split;[change(memaddrs t=memaddrs en);rewrite Dom;exact Dx|split;[change(be t=be en);rewrite Be;exact Bx|]]]].
exists h;split;[unfold Yn in*;rewrite(Keys _(Kin _(or_introl eq_refl)));exact Hh|exact(conj Ah Sh)]. }
assert(Same:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->YfQE en hp0 bs tx msg owns ev rec tail l x ->YfQE en hp0 bs tx msg owns ev rec tail l y)by(intros x y E D Be;exact(YfQF en x y rootf stack hp0 bs tx msg owns ev rec tail l N E D Be)).
destruct B as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst f.
- exact(Stack(or_introl eq_refl)).
- exact(reader_invocation _ en _ _ YfPG Same M site args Here).
- exact(Stack(or_intror(or_introl eq_refl))).
- exact(YfQJ _ en en rootf stack ev rec tail l hp0 bs tx msg owns M N site args Here).
- intros x p ls rt r t At(Lx&Bf&Ba&Fz&Kb&Kt&Dx&Bx&h&Hh&Ah&Sh)Enter Body Fl.
destruct(YfPO start en en _ rootf stack ev rec tail l hp0 bs tx msg fence first owns Cs Root M N Ren H0 site args Here x p ls rt r t At(conj(conj Lx Fz)(conj Bf Ba))Enter Body Fl)as((Lt&Fzt) &Bft&Bat).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(KK:forall key,List.In key YfQH ->preserves_key key 8(strlit "extend_memory")=true)by(intros key I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity).
pose proof(YfQI x t _ args p ls rt r KK(proj1 Mx)Enter Body)as Keys.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
split;[exact Lt|split;[exact Bft|split;[exact Bat|split;[exact Fzt|]]]].
rewrite(Keys _(or_intror(or_introl eq_refl))),(Keys _(or_intror(or_intror(or_introl eq_refl)))).
split;[exact Kb|split;[exact Kt|split;[change(memaddrs t=memaddrs en);rewrite Dom;exact Dx|split;[change(be t=be en);rewrite Be;exact Bx|]]]].
exists h;split;[unfold Yn in*;rewrite(Keys _(or_introl eq_refl));exact Hh|exact(conj Ah Sh)].
- exact(reader_invocation _ en _ _ YfPH Same M site args Here).
- exact(Stack(or_intror(or_intror eq_refl))).
Qed.
Import QbE2 QbBC QaA Qjy Qr8 SiteTracker Qbo Qaj.
Local Opaque Yi guestAst evaluate.
Lemma YfQK target args:YfPg(panLang.Call target(strlit "log_append")args)=true ->args=[Var Global(strlit "ev");Var Local(strlit "log")].
Proof.
destruct target as[[dest hand]|];try discriminate;destruct dest;try discriminate;destruct hand;try discriminate.
intro Hit;unfold YfPg in Hit;cbn[YfAc]in Hit;rewrite Bool.orb_false_l in Hit.
repeat match type of Hit with context[match ?v with _=>_ end]=>destruct v;try discriminate Hit end;repeat rewrite andb_true_iff in Hit;repeat rewrite bool_decide_spec in Hit;intuition congruence.
Qed.
  Theorem YfQL {F}(en:state 64 F)nt floor ev gas height(P:state 64 F->Prop):mapped en ->Ya en(strlit "ntopics")nt ->w2n nt<=4 ->YaJ floor(globals en) ->YH ev ->YF en ev ->Yl en ev 16=Word height ->Yl en ev 64=Word gas ->w2n gas<=200000000 -> (forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall x y,globals y=globals x ->memaddrs y=memaddrs x ->be y=be x -> (forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y) -> (forall site f args,YfPh f=true ->YJ site f args ->YcR(Yh guestFn_op_log)en P site f args) -> (forall x r y,lreach(Yh guestFn_op_log)en(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")])x ->P x ->evaluate(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")],x)=(r,y) ->YaX r ->P y) ->Yez(Yh guestFn_op_log)en P(Yh guestFn_op_log).
Proof.
intros M Nt Bound Alloc Fr Ev H G Gas Same Frame Calls Append.
refine(YfPi en nt floor P M Nt Alloc Same Frame Calls _).
intros target f args x r y Mark At Px Run Flow;destruct(YfQD _ _ _ Mark)as(-> &Names).
destruct Names as[<-|[<-|[<-|[]]]].
- destruct(YfQB en x y args ev gas height floor r M Fr Ev H G Gas Alloc At Run Flow)as(Keys&Words).
exact(Frame x y Keys(proj1(evaluate_invariants _ _ _ _ Run)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Words Px).
- destruct(YfQC en x y args nt floor r(proj1 M)Nt Bound Alloc At Run Flow)as(Keys&Words).
exact(Frame x y Keys(proj1(evaluate_invariants _ _ _ _ Run)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Words Px).
- pose proof(YfQK _ _ Mark)as ->.
exact(Append x r y At Px Run Flow).
Qed.
Lemma YfQM:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
  Lemma YfQN {F}(en x y:state 64 F)root stack ev rec tail l hp0 bs tx msg fence first owns r:mapped en ->nested_frames root stack((ev,rec)::tail) ->Y7 en bs tx msg fence first owns ->Yn en hp0 ->YvQ en ev rec tail ->lreach(Yh guestFn_op_log)en(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")])x ->YfQE en hp0 bs tx msg owns ev rec tail l x ->YfPV en x ev hp0 bs tx msg owns tail ->evaluate(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")],x)=(r,y) ->YaX r ->YfQE en hp0 bs tx msg owns ev rec tail l y.
Proof.
intros M N Ren H0 Pen R Lx Ap E Fl.
pose proof Lx as(Xx&Bf&Ba&Fz&Kb&Kt&Dx&Bx&h&Hh&Ah&Sh).
assert(Cx:panSem.code x=Yi)by exact(Ydb _ _ _ _(proj1 M)R).
assert(Mx:mapped x)by(split;[exact Cx|rewrite Dx;exact(proj2 M)]).
destruct r as[rr|].
- exfalso.
assert(Normal:normal_or_return(Some rr)).
{ destruct rr as[| | | |rv|tag ex|evt];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 6)(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")])ltac:(vm_compute;reflexivity)x y _ Cx E). }
destruct(YbP _ _ _ _ _ E Normal)as(_&_&_&_&_&_&_&_&_&Er&_);discriminate Er.
- destruct(call_none _ _ x y E)as(b&ls&rt&v&z&Enter&Body& ->).
destruct(YdG x(strlit "log_append")_ b ls rt _ _ _ 0%nat(strlit "e")(Var Global(strlit "ev"))Cx Enter YfQM eq_refl eq_refl)as(w& -> &Ew&He).
destruct(YdG x(strlit "log_append")_ _ ls rt _ _ _ 1%nat(strlit "log")(Var Local(strlit "log"))Cx Enter YfQM eq_refl eq_refl)as(lg&_&_&Hl).
pose proof Xx as(((Ev&_) &_) &_).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Ew;unfold YF in Ev;rewrite Ev in Ew;injection Ew as<-.
destruct(YfPZ en(set_locals ls(dec_clock x))z root stack ev rec tail l hp0 bs tx msg fence first owns lg h v N Ren H0 Pen Mx He Hl Hh(proj1 Sh)(proj2 Sh)Ah Xx Bf Ba Fz Ap Body)as(_&Xz&Bfz&Baz&Fzz&Kz&Dz&Bez&stop&Hst&Ast&Sst).
assert(Lz:YfQE en hp0 bs tx msg owns ev rec tail l z).
{ split;[exact Xz|split;[exact Bfz|split;[exact Baz|split;[exact Fzz|]]]].
rewrite(Kz(strlit "bs")ltac:(cbn;tauto)),(Kz(strlit "ts")ltac:(cbn;tauto)).
split;[exact Kb|split;[exact Kt|split;[change(memaddrs z=memaddrs en);rewrite Dz;exact Dx|split;[change(be z=be en);rewrite Bez;exact Bx|]]]].
exists stop;split;[exact Hst|split;[exact Ast|lia]]. }
exact(YfQF en z _ root stack hp0 bs tx msg owns ev rec tail l N eq_refl eq_refl eq_refl Lz).
Qed.
  Lemma YfQO {F}(en:state 64 F)hp0 bs tx msg fence first owns ev rec tail l:xinv ev rec tail l en ->Yad en ev ->YZ en ->Y7 en bs tx msg fence first owns ->Yn en hp0 ->YfQE en hp0 bs tx msg owns ev rec tail l en.
Proof.
intros Lx Bf Ba Ren H0.
pose proof Ren as(h&_&_&_&H&Ah&Hi&_).
unfold Yn in H0,H;rewrite H0 in H;injection H as<-.
split;[exact Lx|split;[exact Bf|split;[exact Ba|split;[split;[intros;reflexivity|intros p r I tab T;split;[reflexivity|intros;reflexivity]]|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exists hp0;split;[exact H0|split;[exact Ah|lia]]]]]].
Qed.
  End QbE4.
Module QbE5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qab Qax QdH.
Import asm.
Import QmZ QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qad Qbe Qap Qa7 Qaa QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QaZ.
Import QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QE1 Qbu Qa2 Qb1.
Import QT QN Qcf QaQ Qap Qaa QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal QY.
Import Qak QbK Qaq Qac QEx Qa2 Qvj QwK Qar Qaa Qaj Qbu Qad Qb1 Qgp QBh Qkh.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.
Import QV0 Qkh QBh QbK QAB.
Local Opaque Yi guestAst evaluate.
Import ProtectedGlobal QbDs QAB.
Import Qg2 QdU Qar QBh.
Import QbDu Qcf QCw QrV Qad Qbt Qax Qmv Qe0 QbK QQ Qjy SiteTracker Qaj QO8 Qgp Qvj QeY QAb Qhq Qqb.
Import Qi9 Qaa QbD Qac QY Ql5 QwK Qb1.
Import SourceSemantics.
Local Opaque Yi guestAst evaluate.
    Lemma YfQP {F}(start en:state 64 F)rootf stack ev rec tail:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_log)en ->mapped en ->nested_frames rootf stack((ev,rec)::tail) ->forall site f args,YfPh f=true ->YJ site f args ->YcR(Yh guestFn_op_log)en(fun x=>YaE x ev rec/\Yad x ev/\YZ x/\Yeu en x ev rec)site f args.
Proof.
intros Cs Root M N site f args B Here x p ls rt r t At(Sx&Bf&Ba&Ox)Enter Body Fl.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply Ync in B;cbn in B.
assert(ByMem:memory t=memory x ->globals t=globals x ->YaE t ev rec/\Yad t ev/\YZ t/\Yeu en t ev rec).
{ intros Mt Gt;assert(D:Yx t=Yx x)by(unfold Yx;rewrite Mt,Gt;reflexivity).
split;[exact(YeG x t ev rec D Sx)|split;[exact(Yem x t ev D Bf)|split;[unfold YZ,YaH in*;rewrite Gt;exact Ba|]]].
intros a A;rewrite Mt;exact(Ox a A). }
destruct B as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst f.
- destruct(YwD _ en ev rec M Fe site _ args(or_introl eq_refl)Here x p ls rt r t At(conj Sx(conj Bf Ba))Enter Body Fl)as(St&Bft&Bat).
destruct(Yli _ en en ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r t At(conj Sx Ox)Enter Body Fl)as(_&Ot).
exact(conj St(conj Bft(conj Bat Ot))).
- destruct(YAW x t _ args p ls rt r YfPG(proj1 Mx)Enter Body)as(Mt&Gt);exact(ByMem Mt Gt).
- destruct(YwD _ en ev rec M Fe site _ args(or_intror(or_introl eq_refl))Here x p ls rt r t At(conj Sx(conj Bf Ba))Enter Body Fl)as(St&Bft&Bat).
destruct(Yli _ en en ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r t At(conj Sx Ox)Enter Body Fl)as(_&Ot).
exact(conj St(conj Bft(conj Bat Ot))).
- destruct(YfPJ _ en ev M site args Here x p ls rt r t At(conj Bf Ba)Enter Body Fl)as(Bft&Bat).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(YfOy _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
destruct(Yed _ _ _ _ _ _ _ _ Yey Look)as(bytes& -> &Arg& ->).
destruct(Yd8(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h1&_&_&_&_&Mem&G).
assert(Gk:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[contradiction Nk;exact(eq_sym Eq)|reflexivity]. }
split;[|split;[exact Bft|split;[exact Bat|intros a A;rewrite Mem;exact(Ox a A)]]].
apply(YfPR x t ev rec Fe Gap);[intros k I;apply Gk;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];intro Eq;discriminate Eq|intros i _;rewrite Mem;reflexivity|intros off _;rewrite Mem;reflexivity|exact Sx].
- set(u:=set_locals ls(dec_clock x))in*.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&_).
split;[exact Sz|split;[exact Bz|split;[exact Az|]]].
intros a A;rewrite(Hz a);[exact(Ox a A)|..].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf;lia);lia|pose proof(YcS x ev rec Sx);lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YAW x t _ args p ls rt r YfPH(proj1 Mx)Enter Body)as(Mt&Gt);exact(ByMem Mt Gt).
- destruct(YwD _ en ev rec M Fe site _ args(or_intror(or_intror eq_refl))Here x p ls rt r t At(conj Sx(conj Bf Ba))Enter Body Fl)as(St&Bft&Bat).
destruct(Yli _ en en ev rec site(strlit "pc_add")args M Fe Gap eq_refl Here x p ls rt r t At(conj Sx Ox)Enter Body Fl)as(_&Ot).
exact(conj St(conj Bft(conj Bat Ot))).
Qed.
  End QbE5.
Module QbE6.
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
Import QT QN QkO QbX Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YfQQ:prog 64:=Seq(Call(Some(None,None)) (strlit "op_log") [Op Sub[Var Local(strlit "op");Const(n2w 160)]]) (panLang.Return(Const(n2w 0))).
Lemma YfQR(op:N) :160<=op<=164 ->exists n,Ygr(n2w op)dispatcher=Some(n,Some YfQQ).
Proof.
intros Range;assert(op=160 \/op=161 \/op=162 \/op=163 \/op=164)by lia.
destruct H as[->|[->|[->|[->| ->]]]];eexists;vm_compute;reflexivity.
Qed.
End QbE6.
Module QbE7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QaV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbE6 QDZ QJ.
Local Abbreviation log_body:=(Yh guestFn_op_log).
Theorem YfQS {F}(s t:state 64 F) (op:N)r(P:state 64 F->Prop): (forall x y,Yj y=Yj x ->P x ->P y) ->160<=op<=164 ->Ya s(strlit "op")(n2w op) ->mapped s -> (forall en z out,reached dispatcher s log_body en ->Yj en=Yj s ->Ya en(strlit "ntopics")(n2w(op-160)) ->evaluate(log_body,en)=(out,z) ->Yah out ->P z) ->evaluate(dispatcher,s)=(r,t) ->Yah r ->P t.
Proof.
intros Frame Range Op M Body Run Flow;destruct(YfQR op Range)as(cost&Route).
pose proof(YH3 _ _ _ _ _ _ _ Route Op(reached_root dispatcher s))as Leaf.
destruct(Yl2 _ _ _ Route s Op)as(_&Eq&_);rewrite Eq in Run.
set(args:=([panLang.Op asm.Sub[Var Local(strlit "op");panLang.Const(n2w 160)]]:list(exp 64))).
set(topics:=(n2w op-n2w 160:word 64)%w).
assert(Tval:w2n topics=op-160).
{ unfold topics;rewrite word_sub_w2n;[rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);reflexivity|].
apply WORD_LS;change(160<=w2n(n2w op:word 64));rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A:extra.OPT_MMAP(eval s)args=Some[ValWord topics])by(unfold args;cbn[eval extra.OPT_MMAP];rewrite Op;reflexivity).
set(ls:=(FEMPTY|+ (strlit "ntopics",ValWord topics)) :fmap mlstring(panSem.v 64)).
assert(Look:lookup_code Yi(strlit "op_log")[ValWord topics]=Some(log_body,(ls,One))).
{ assert(Fn:FLOOKUP Yi(strlit "op_log")=Some([(strlit "ntopics",One)],(log_body,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;assert(B:bool_decide(list.LIST_REL(fun vs:mlstring*shape=>eq(snd vs) ∘ shape_of) [(strlit "ntopics",One)] [ValWord topics])=true)by(apply bool_decide_spec;constructor;[reflexivity|constructor]);rewrite B;reflexivity. }
change(evaluate(Seq(panLang.Call(Some(None,None))(strlit "op_log")args)(panLang.Return(panLang.Const(n2w 0))),s)=(r,t))in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
rewrite A,(proj1 M),Look in Run;destruct(clock s=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals ls(dec_clock s))in*.
assert(Inside:reached dispatcher s log_body en).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|eapply called_run;exists[ValWord topics];split;[exact A|split;[rewrite(proj1 M);exact Look|exact Tick]]]. }
assert(Nt:Ya en(strlit "ntopics")(n2w(op-160)))by(rewrite<-Tval,n2w_w2n;reflexivity).
destruct(evaluate(log_body,en))as[[o|]u]eqn:Inner.
2:{ injection Run as<- <-;contradiction. }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction].
eapply(Frame u);[reflexivity|exact(Body en u _ Inside eq_refl Nt Inner Logic.I)].
- injection Run as<- <-;eapply(Frame u);[reflexivity|exact(Body en u _ Inside eq_refl Nt Inner Flow)].
Qed.
End QbE7.
Module QbE8.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ.
Open Scope N_scope.
Import QJ.
Open Scope N_scope.
Import Qs9.
Open Scope N_scope.
  Import Qf2.
  Fixpoint evm_caught(allow:funname->bool)(p:prog 64):bool:=match p with|Raise e _=>negb(bool_decide(e=evm_tag)) |Dec _ _ _ b|While _ b=>evm_caught allow b|DecCall _ _ f _ b=>allow f&&evm_caught allow b|Seq a b|If _ a b=>evm_caught allow a&&evm_caught allow b|Call c f _=>match c with Some(_,Some(label,(_,b)))=>(allow f||bool_decide(label=evm_tag)) &&evm_caught allow b|_=>allow f end|_=>true end.
End QbE8.
Module Q81.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QSu Q2V QRp QN QT QJ ProtectedGlobal QcK Qas Qab Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QaM QbE8 Qf2 Qeh Qca QcK Q2V QJ.
  Lemma reached_first_step {F} root(start:state 64 F)q u:reached root start q u -> (q=root/\u=start) \/exists p1 s1,child_run root start p1 s1/\reached p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1&s1&S1&R1)];right.
- exists q,u;split;[exact Step|apply reached_root].
- exists p1,s1;split;[exact S1|exact(reached_child _ _ _ _ _ _ R1 Step)].
Qed.
Fixpoint exc_target(mark:prog 64->bool)(p:prog 64):option(prog 64):=if mark p then Some p else match p with|Dec _ _ _ b=>exc_target mark b|Seq a b=>if evm_caught YeU a then exc_target mark b else None|_=>None end.
Definition YfQT(p:prog 64):bool:=match p with Seq(Assign Global k _)_=>bool_decide(k=strlit "ev")|_=>false end.
Definition YfQU:=match exc_target YfQT(Yh guestFn_finish_child)with Some(Seq _(Seq _ t))=>t|_=>panLang.Skip end.
Definition parent_load:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "rec");Const(n2w 8)]).
Definition YfQV:=Seq(Assign Global(strlit "ev")(Var Local(strlit "parent")))(Seq(Assign Global(strlit "cur_cont")parent_load)YfQU).
Definition tail_names:=Eval vm_compute in call_closure 5000[] (Qca.callees YfQU).
Definition tail_allow f:=existsb(fun g=>bool_decide(g=f))tail_names.
Local Opaque evaluate Yi guestAst.
End Q81.
Module Q6q.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QdH.
Open Scope N_scope.
Import QaN.
  Definition dst_ok key(d:option(varkind*varname)):bool:=match d with Some(Local,name)=>negb(bool_decide(key=name))|_=>true end.
Fixpoint framed_h key(p:prog 64):bool:=match p with|Assign Local name _=>negb(bool_decide(key=name)) |Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>framed_h key b|Seq a b|If _ a b=>framed_h key a&&framed_h key b|Call(Some(d,None))_ _=>dst_ok key d|Call(Some(d,Some(_,(var,h))))_ _=>dst_ok key d&&negb(bool_decide(key=var)) &&framed_h key h|panLang.Return _|Raise _ _|panLang.Skip|Store _ _|Assign Global _ _=>true|_=>false end.
Lemma YfQW {F} key d(s t:state 64 F)rv:dst_ok key d=true ->FLOOKUP(locals(match d with Some(rk,rt)=>set_kvar rk rt rv(set_locals(locals s)t)|None=>set_locals(locals s)t end))key=FLOOKUP(locals s)key.
Proof.
intros D;destruct d as[[[]name]|];cbn[dst_ok]in D;cbn[set_kvar set_var set_locals set_global locals];try reflexivity.
rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in D;discriminate D|reflexivity].
Qed.
Lemma YfQX {F} key:forall p,framed_h key p=true ->@Ya7Q F key p.
Proof.
fix IH 1;intros p C.
destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];cbn[framed_h]in C;try discriminate C;try solve[apply Ya7R;exact(IH p C)].
all:intros st t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;reflexivity.
- destruct(eval st e)as[val|];[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as<- <-.
eapply(Ya7S key x st u);[exact(IH p C _ _ _ B ok)|].
intros D;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(eval st e);[|injection E as<- <-;contradiction];destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction].
injection E as<- <-;destruct vk;[|reflexivity];cbn[set_kvar set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|];[rewrite(proj2(bool_decide_spec _)eq_refl)in C;discriminate C|reflexivity].
- destruct(eval st ea)as[[[w]|xs|nm xs]|],(eval st eb);try solve[injection E as<- <-;contradiction].
destruct(mem_stores _ _ _ _);injection E as<- <-;reflexivity.
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+injection E as<- <-;exact(IH p1 A _ _ _ U ok).
+rewrite(IH p2 B _ _ _ E ok);exact(IH p1 A _ _ _ U Logic.I).
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[exact(IH p1 A _ _ _ E ok)|exact(IH p2 B _ _ _ E ok)].
- destruct o as[[d h]|];[|discriminate C].
destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as<- <-;contradiction].
destruct(clock st=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
assert(Dk:dst_ok key d=true)by(destruct h as[[eid'[evar hp]]|];[apply Bool.andb_true_iff in C as[C _];apply Bool.andb_true_iff in C as[C _];exact C|exact C]).
destruct(evaluate(b,_))as[[res|]u];[destruct res|];try solve[injection E as<- <-;contradiction].
+destruct(negb _);[injection E as<- <-;contradiction|].
destruct d as[[rk rt]|].
*destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction];injection E as<- <-.
exact(YfQW key(Some(rk,rt))st u v Dk).
*injection E as<- <-;exact(YfQW key None st u v Dk).
+destruct h as[[eid'[evar hp]]|];[|injection E as<- <-;contradiction].
apply Bool.andb_true_iff in C as[C Ch];apply Bool.andb_true_iff in C as[_ Cv].
destruct(bool_decide(m=eid'));[|injection E as<- <-;contradiction].
destruct(FLOOKUP(eshapes st)m);[|injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction].
rewrite(IH hp Ch _ _ _ E ok);cbn[set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in Cv;discriminate Cv|reflexivity].
- destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh0]]|];[|injection E as<- <-;contradiction].
destruct(clock st=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o u]eqn:U;injection E as<- <-.
eapply(Ya7S key x st u);[exact(IH p C _ _ _ U ok)|].
intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as<- <-;contradiction];destruct(_&&_)%bool;injection E as<- <-;contradiction.
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;contradiction.
Qed.
End Q6q.
Module Q6Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QSu Q2V QRp QyS QU QN QT QJ ProtectedGlobal QcK Qas Qab Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QaM QcK Q2V QJ.
  Import Q81 QtL QjO Q6q QDq.
Import lemmas.
  Fixpoint decl_names(n:nat)(p:prog 64):list mlstring:=match n,p with S n',Dec k _ _ b=>k::decl_names n' b|_,_=>[]end.
Fixpoint unmarked_decls(mark:prog 64->bool)(n:nat)(p:prog 64):bool:=match n,p with|O,_=>true|S n',Dec _ _ _ b=>negb(mark p) &&unmarked_decls mark n' b|S _,_=>false end.
Lemma YYu {F} mark target(w s:state 64 F)k sh e b:caller_path mark target w(Dec k sh e b)s ->mark(Dec k sh e b)=false ->exists v,eval s e=Some v/\caller_path mark target w b(set_var k v s).
Proof. intros P Mk;inversion P as[Mt|k' sh' e' b' s' v Mf Ev Sh P'| |];subst;[congruence|eauto]. Qed.
Lemma hw_same {F}(s:state 64 F)k r:Ya(set_var k(ValWord r)s)k r.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction]. Qed.
Lemma YfQY {F}(s:state 64 F)k k2 v:bool_decide(k2=k)=false ->FLOOKUP(locals(set_var k2 v s))k=FLOOKUP(locals s)k.
Proof.
intros N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[|reflexivity].
subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate N.
Qed.
Definition YfQZ:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "rec");Const(n2w 0)]).
Definition YfQa:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "rec");Const(n2w 16)]).
Example body_head:Yh guestFn_finish_child=Dec(strlit "rec")One(Var Global(strlit "cur_cont"))(Dec(strlit "child")One(Var Global(strlit "ev")) (Dec(strlit "parent")One YfQZ(Dec(strlit "kind")One YfQa(QtL.drop_declarations 4(Yh guestFn_finish_child))))).
Proof. vm_compute;reflexivity. Qed.
Example body_rest:QtL.drop_declarations 7(QtL.drop_declarations 4(Yh guestFn_finish_child))=Seq YcH YfQV/\ unmarked_decls YfQT 7(QtL.drop_declarations 4(Yh guestFn_finish_child))=true/\ existsb(fun x=>bool_decide(x=strlit "parent"))(decl_names 7(QtL.drop_declarations 4(Yh guestFn_finish_child)))=false/\ existsb(fun x=>bool_decide(x=strlit "rec"))(decl_names 7(QtL.drop_declarations 4(Yh guestFn_finish_child)))=false/\ YfQT(Seq YcH YfQV)=false/\YfQT YfQV=true/\ framed_h(strlit "parent")YcH=true/\framed_h(strlit "rec")YcH=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
  Lemma YfQb {F} mark target(w s:state 64 F)k sh e b:caller_path mark target w(Dec k sh e b)s ->mark(Dec k sh e b)=false ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target w b(set_var k v s).
Proof. intros P Mk;inversion P as[Mt|k' sh' e' b' s' v Mf Ev Sh P'| |];subst;[congruence|eauto]. Qed.
Lemma YfQc {F}(s:state 64 F)k v:FLOOKUP(locals(set_var k v s))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction]. Qed.
Definition create_branch:=match YcH with If _ a _=>a|q=>q end.
Example creation_shape:YcH=If(Cmp asm.Equal(Var Local(strlit "kind"))(Const(n2w 2)))create_branch panLang.Skip/\ existsb(fun x=>bool_decide(x=strlit "kind"))(decl_names 7(QtL.drop_declarations 4(Yh guestFn_finish_child)))=false/\ existsb(fun x=>bool_decide(x=strlit "child"))(decl_names 7(QtL.drop_declarations 4(Yh guestFn_finish_child)))=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfQd {F}(s mid:state 64 F)v:FLOOKUP(locals s)(strlit "kind")=Some v ->v<>ValWord(n2w 2) ->evaluate(YcH,s)=(None,mid) ->mid=s.
Proof.
intros Lk Ne E;destruct creation_shape as(Sh&_&_);rewrite Sh in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Lk in E.
destruct v as[[w]|xs|nm xs];cbn in E;try discriminate E.
destruct(bool_decide(w=n2w 2))eqn:Cw.
- exfalso;apply Ne;apply bool_decide_spec in Cw;now subst.
- assert(Z:bool_decide((n2w 0:word 64)=n2w 0)=true)by(apply bool_decide_spec;reflexivity).
rewrite Z in E;cbn[negb]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;now injection E as<-.
Qed.
End Q6Z.
Module Qzp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QSu Q2V QRp QaG QU QN QT QJ Qag ProtectedGlobal QcK Qas Qab Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QaM Qag Qeh Qca QcK Q2V QJ.
  Import SiteTracker Q6Z Q81 QtL QjO Q6q QDq.
Import lemmas.
    Lemma YfQe {F} root(start:state 64 F)q u:lreach root start q u -> (q=root/\u=start) \/exists p1 s1,lchild root start p1 s1/\lreach p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1&s1&S1&R1)];right.
- exists q,u;split;[exact Step|apply lr0].
- exists p1,s1;split;[exact S1|exact(lrs _ _ _ _ _ _ R1 Step)].
Qed.
Lemma YfQf {F} k sh e b(s u:state 64 F)q:lreach(Dec k sh e b)s q u ->u=s \/exists v,eval s e=Some v/\lreach b(set_var k v s)q u.
Proof.
intros R;destruct(YfQe _ _ _ _ R)as[[_ ->]|(p1&s1&S1&R1)];[now left|right].
inversion S1;subst;eauto.
Qed.
Lemma YfQg {F} a b(s u:state 64 F)q:lreach(Seq a b)s q u ->u=s \/lreach a s q u \/exists m,evaluate(a,s)=(None,m) /\lreach b m q u.
Proof.
intros R;destruct(YfQe _ _ _ _ R)as[[_ ->]|(p1&s1&S1&R1)];[now left|right].
inversion S1;subst;[left;exact R1|right;eauto].
Qed.
Lemma YfQh {F} vk k e(s u:state 64 F)q:lreach(Assign vk k e)s q u ->u=s.
Proof. intros R;destruct(YfQe _ _ _ _ R)as[[_ ->]|(p1&s1&S1&R1)];[reflexivity|inversion S1]. Qed.
Section KeepsLexical.
Variable key:mlstring.
Variable allow:funname->bool.
Hypothesis closed:forallb(entry_ok key allow)(functions guestAst)=true.
Lemma Yo2 {F} p(s u:state 64 F)q:code s=Yi ->keeps_key key allow p=true ->lreach p s q u ->keeps_key key allow q=true/\FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intros C K R;induction R as[|p' s' q u R IH L];[split;[exact K|reflexivity]|].
destruct IH as(Kp&Gs).
assert(Cs:code s'=Yi)by exact(Ydb _ _ _ _ C R).
destruct L;cbn[keeps_key]in Kp.
- split;[exact Kp|exact Gs].
- apply Bool.andb_true_iff in Kp as[Ka _];split;[exact Ka|exact Gs].
- apply Bool.andb_true_iff in Kp as[Ka Kb];split;[exact Kb|].
match goal with E:evaluate(?a,?st)=(None,_) |- _=>rewrite(Yao key allow closed(a,st)Cs Ka _ _ E)end;exact Gs.
- apply Bool.andb_true_iff in Kp as[Ka Kb];split;[destruct(negb _);assumption|exact Gs].
- split;[exact Kp|exact Gs].
- split;[exact Kp|].
match goal with E:evaluate(?a,dec_clock ?st)=_|- _=>rewrite(Yao key allow closed(a,dec_clock st)Cs Kp _ _ E)end;exact Gs.
- apply Bool.andb_true_iff in Kp as[Kf Kd];apply Bool.andb_true_iff in Kd as[_ Kh].
split;[exact Kh|].
match goal with En:QJ.entry_call ?st _ _ ?bd ?l ?r,E:evaluate(?bd,_)=_|- _=>pose proof(YCw key allow closed st _ _ bd l r Cs En Kf)as Kb;rewrite<-Gs;exact(Yao key allow closed(bd,set_locals l(dec_clock st))Cs Kb _ _ E)end.
- apply Bool.andb_true_iff in Kp as[Kf Kq];split;[exact Kq|].
match goal with En:QJ.entry_call ?st _ _ ?bd ?l ?r,E:evaluate(?bd,_)=_|- _=>pose proof(YCw key allow closed st _ _ bd l r Cs En Kf)as Kb;rewrite<-Gs;exact(Yao key allow closed(bd,set_locals l(dec_clock st))Cs Kb _ _ E)end.
Qed.
End KeepsLexical.
Lemma YfQi {F} n:forall p(s u:state 64 F)q,unmarked_decls(fun _=>false)n p=true ->lreach p s q u ->globals u=globals s \/exists sn,lreach(QtL.drop_declarations n p)sn q u/\Yj sn=Yj s/\ forall k,existsb(fun x=>bool_decide(x=k))(decl_names n p)=false ->FLOOKUP(locals sn)k=FLOOKUP(locals s)k.
Proof.
induction n as[|n IH];intros p s u q U R.
- right;exists s;split;[exact R|split;[reflexivity|reflexivity]].
- destruct p;cbn in U;try discriminate U.
destruct(YfQf _ _ _ _ _ _ _ R)as[->|(v&Ev&R1)];[now left|].
destruct(IH p(set_var m v s)u q U R1)as[G|(sn&Rn&Fn&Ln)];[now left|right].
exists sn;split;[exact Rn|split;[exact Fn|]].
intros k N;cbn[decl_names existsb]in N;apply Bool.orb_false_iff in N as[N1 N2].
rewrite(Ln k N2);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[|reflexivity].
subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N1;discriminate N1.
Qed.
Definition YfQj:=Eval vm_compute in call_closure 5000[] (Qca.callees(Yh guestFn_finish_child)).
Definition YfQk f:=existsb(fun g=>bool_decide(g=f))YfQj.
Example finish_ev_checks:keeps_key(strlit "ev")YfQk YcH=true/\keeps_key(strlit "ev")YfQk YfQU=true/\ forallb(entry_ok(strlit "ev")YfQk)(functions guestAst)=true/\ unmarked_decls(fun _=>false)7(QtL.drop_declarations 4(Yh guestFn_finish_child))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfQl {F}(s:state 64 F)k k2 v:bool_decide(k2=k)=false ->FLOOKUP(globals(set_global k2 v s))k=FLOOKUP(globals s)k.
Proof.
intros N;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[|reflexivity].
subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate N.
Qed.
Lemma YfQm {F}(s:state 64 F)k v:FLOOKUP(globals(set_global k v s))k=Some v.
Proof. cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction]. Qed.
Local Opaque evaluate Yi guestAst.
Theorem YfQn {F}(fin u:state 64 F)q child old parent:code fin=Yi ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord old) ->memory fin old=Word parent ->lreach(Yh guestFn_finish_child)fin q u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) \/FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent).
Proof.
intros Cf Ev Cur Par R.
destruct finish_ev_checks as(K1&KT&Cl&Un).
destruct body_rest as(Rest&_&Np&_&_&_&Fpar&_).
rewrite body_head in R.
destruct(YfQf _ _ _ _ _ _ _ R)as[->|(v1&E1&R1)];[now left|].
assert(V1:v1=ValWord old).
{ cbn[eval]in E1;change(FLOOKUP(globals fin)(strlit "cur_cont")=Some v1)in E1;rewrite Cur in E1;now injection E1. }
subst v1.
destruct(YfQf _ _ _ _ _ _ _ R1)as[->|(v2&E2&R2)];[now left|].
destruct(YfQf _ _ _ _ _ _ _ R2)as[->|(v3&E3&R3)];[now left|].
set(s1:=set_var(strlit "rec")(ValWord old)fin)in*.
set(s2:=set_var(strlit "child")v2 s1)in*.
assert(H2:Ya s2(strlit "rec")old).
{ unfold Ya,s2;rewrite YfQY by(vm_compute;reflexivity);exact(hw_same fin _ old). }
pose proof(YeTf s2 _ _ _ _ H2 E3)as V3.
rewrite(proj1 WORD_ADD_0(n2w 0)),(proj1 WORD_ADD_0 old)in V3.
change(v3=Val(memory fin old))in V3;rewrite Par in V3;subst v3.
destruct(YfQf _ _ _ _ _ _ _ R3)as[->|(v4&E4&R4)];[now left|].
set(s3:=set_var(strlit "parent")(ValWord parent)s2)in*.
set(s4:=set_var(strlit "kind")v4 s3)in*.
destruct(YfQi 7 _ s4 u q Un R4)as[G|(s11&R11&SF&L11)];[left;rewrite G;exact Ev|].
rewrite Rest in R11.
assert(Ev11:FLOOKUP(globals s11)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yj s11))(strlit "ev")=Some(ValWord child));rewrite SF;exact Ev).
assert(C11:code s11=Yi)by(change(code(Yj s11)=Yi);rewrite SF;exact Cf).
assert(Lp11:FLOOKUP(locals s11)(strlit "parent")=Some(ValWord parent)).
{ rewrite(L11 _ Np);unfold s4;rewrite YfQY by(vm_compute;reflexivity);exact(hw_same s2 _ parent). }
destruct(YfQg _ _ _ _ _ R11)as[->|[Ri|(mid&Emid&Rm)]];[now left| |].
{ left;rewrite(proj2(Yo2 _ _ Cl _ _ _ _ C11 K1 Ri));exact Ev11. }
assert(EvM:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(rewrite(Yao _ _ Cl(YcH,s11)C11 K1 _ _ Emid);exact Ev11).
assert(CM:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Emid)C11).
assert(LpM:FLOOKUP(locals mid)(strlit "parent")=Some(ValWord parent))by(rewrite(YfQX _ _ Fpar s11 mid None Emid Logic.I);exact Lp11).
unfold YfQV in Rm.
destruct(YfQg _ _ _ _ _ Rm)as[->|[Ra|(w1&A1&Rw)]];[now left|left;rewrite(YfQh _ _ _ _ _ _ Ra);exact EvM|].
rewrite evaluate_eqn in A1;cbn[evaluate_body eval]in A1;rewrite LpM in A1.
destruct(is_valid_value _ _ _ _)in A1;[injection A1 as<-|discriminate A1].
set(w:=set_global(strlit "ev")(ValWord parent)mid)in*.
assert(EvW:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by exact(YfQm mid _ _).
destruct(YfQg _ _ _ _ _ Rw)as[->|[Rc|(w2&A2&Rt)]];[now right|right;rewrite(YfQh _ _ _ _ _ _ Rc);exact EvW|].
rewrite evaluate_eqn in A2;cbn[evaluate_body]in A2.
destruct(eval w parent_load)as[val|];[|discriminate A2].
destruct(is_valid_value _ _ _ _)in A2;[injection A2 as<-|discriminate A2].
assert(Ew2:FLOOKUP(globals(set_global(strlit "cur_cont")val w))(strlit "ev")=Some(ValWord parent))by(rewrite YfQl by(vm_compute;reflexivity);exact EvW).
right;rewrite(proj2(Yo2 _ _ Cl _(set_global(strlit "cur_cont")val w)_ _ CM KT Rt));exact Ew2.
Qed.
Corollary YfQo {F}(fin u:state 64 F)q child old parent:code fin=Yi ->YF fin child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord old) ->memory fin old=Word parent ->YH child ->YH parent ->lreach(Yh guestFn_finish_child)fin q u ->exists ev,YF u ev/\YH ev.
Proof.
intros Cf Ev Cur Par Fc Fp R.
destruct(YfQn fin u q child old parent Cf Ev Cur Par R)as[E|E];[exists child|exists parent];split;assumption.
Qed.
End Qzp.
Module Q3y.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ SiteTracker.
Import QcT Qav Qca Qny Qmt Ql1 QbAp QPS QZ QaK Qam QaA Qr8 Qzp QaQ QN QU Qaf QaG Qap Qaa QQ.
Import Parameters.
Open Scope N_scope.
  Local Abbreviation root:=Ydt.
Definition YfQp(q:prog 64):bool:=match q with Seq(While _(Seq(Call _ f _)_))_=>bool_decide(f=strlit "log_append")|_=>false end.
Definition YfQq(q:prog 64):bool:=List.existsb YfQp(subs q).
Definition YfQr(f:funname):bool:=bool_decide(f=strlit "incorporate_child_on_success").
Definition YfQs:=Eval vm_compute in grow_preparation 20(source_callees root).
Definition YfQt(c:word 64):bool:=bool_decide(c=n2w 64) ||bool_decide(c=n2w 72) ||bool_decide(c=n2w 184) ||bool_decide(c=n2w 192).
Definition YfQu(a:prog 64):bool:=match a with|Store(Op asm.Add[Var Global k;Const c])(Op _ _)=>bool_decide(k=strlit "ev") &&YfQt c|Call(Some(None,None))f[Var Local x]=>bool_decide(f=strlit "incorporate_child_on_error") &&bool_decide(x=strlit "child") |If _(Assign Local k _)Skip=>negb(bool_decide(k=strlit "child")) |_=>false end.
Definition YfQv(p:prog 64):bool:=match p with|Seq a b=>if YfQq b then YfQu a else true|Dec k _ _ _=>negb(bool_decide(k=strlit "child")) |_=>false end.
Definition YfQw(q:prog 64):bool:=match q with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "incorporate_child_on_success")|_=>false end.
Example prefix_checks:forallb(Yrq YfQq YfQr)(functions guestAst)=true/\ forallb(YaD(Yiw YfQq YfQq)(fun _=>true))(functions guestAst)=true/\ excludes_site(Yiw YfQq YfQq)(fun _=>true)root=true/\YfQq root=false/\ forallb(fun q=>if YfQq q then YfQv q else true)(subs(Yh guestFn_incorporate_child_on_success))=true/\ forallb(fun g=>forallb(fun q=>negb(YfQw q))(subs(bodyof g)))YfQs=true/\ forallb(fun g=>bool_decide(g=strlit "incorporate_child_on_success") ||forallb(fun q=>negb(YfQq q))(subs(bodyof g)))YfQs=true/\ forallb(fun f=>existsb(fun g=>bool_decide(g=f))YfQs)(callees root)=true/\ forallb(fun g=>forallb(fun f=>existsb(fun h=>bool_decide(h=f))YfQs)(callees(bodyof g)))YfQs=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi.
Definition YfQx {F}(s0 x:state 64 F)parent child:= (forall a,YC9 parent a ->memory x a=memory s0 a) /\globals x=globals s0/\ FLOOKUP(locals x)(strlit "child")=Some(ValWord child) /\code x=Yi.
Lemma op_word {F}(s:state 64 F)op es v:eval s(Op op es)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros E;try discriminate E;match type of E with option_map _ ?o=Some _=>destruct o;cbn in E;[injection E as<-;eexists;reflexivity|discriminate E]end.
Qed.
Lemma store_keeps {F}(u x:state 64 F)e v:evaluate(Store e v,u)=(None,x) ->globals x=globals u/\locals x=locals u/\code x=code u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros E;try discriminate E;injection E as<-;cbn;auto.
Qed.
Lemma YfQy parent a c:YfQt c=true ->YC9 parent a ->a<>(parent+c)%w.
Proof.
intros Ok Out;unfold YfQt in Ok.
repeat rewrite orb_true_iff in Ok;repeat rewrite bool_decide_spec in Ok.
destruct Ok as[[[->| ->]| ->]| ->];apply Out;cbn;tauto.
Qed.
Example on_error_decl:FLOOKUP Yi(strlit "incorporate_child_on_error")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_error,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YfQz {F}(s0 u x:state 64 F)parent child a:YfQu a=true ->YfQx s0 u parent child ->YaLB parent child ->FLOOKUP(globals s0)(strlit "ev")=Some(ValWord parent) ->evaluate(a,u)=(None,x) ->YfQx s0 x parent child.
Proof.
intros S(Mu&Gu&Cu&Ku)Sep Ev E.
assert(Evu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent))by(rewrite Gu;exact Ev).
destruct a;cbn[YfQu]in S;try discriminate S;repeat match type of S with context[match ?c with _=>_ end]=>destruct c;try discriminate S end.
-   apply andb_true_iff in S as(Ek&Ok);apply bool_decide_spec in Ek;subst.
assert(A:eval u(Op asm.Add[Var Global(strlit "ev");Const w])=Some(ValWord(parent+w)%w)).
{ cbn[eval extra.OPT_MMAP lookup_kvar];rewrite Evu;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Yvb _ _ _ _ E)as(v&V);destruct(op_word _ _ _ _ V)as(wv& ->).
destruct(YbT _ _ _ _ _ _ A V E)as(_&_&Fr).
destruct(store_keeps _ _ _ _ E)as(Gx&Lx&Cx).
split;[intros a Out;rewrite(Fr a(YfQy parent a w Ok Out));exact(Mu a Out)|].
split;[rewrite Gx;exact Gu|split;[rewrite Lx;exact Cu|rewrite Cx;exact Ku]].
-   revert E;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval u _)as[[[w]|vs|nm fs]|];try(intros E;discriminate E).
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end.
+rewrite evaluate_eqn;cbn[evaluate_body].
match goal with|-context[match eval u ?ex with _=>_ end]=>destruct(eval u ex)as[val|]end;[|intros E;discriminate E].
destruct(is_valid_value _ _ _ _);intros E;[injection E as<-|discriminate E].
split;[exact Mu|split;[exact Gu|split;[|exact Ku]]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
apply negb_true_iff in S;destruct(decide _)as[Eq|_];[subst;assert(T:bool_decide(strlit "child"=strlit "child")=true)by(apply bool_decide_spec;reflexivity);rewrite T in S;discriminate S|exact Cu].
+rewrite evaluate_eqn;cbn[evaluate_body];intros E;inversion E;subst;exact(conj Mu(conj Gu(conj Cu Ku))).
-   apply andb_true_iff in S as(Ef&Ex);apply bool_decide_spec in Ef,Ex;subst.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&p&ls&rt&v&z&Args&Look&Run&_& ->).
assert(Tick:clock u<>0).
{ intro Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Z in E;discriminate. }
assert(Enter:QJ.entry_call u(strlit "incorporate_child_on_error")[Var Local(strlit "child")]p ls rt)by(exists vs;auto).
destruct(YdG u _ _ p ls rt _ _ _ 0%nat(strlit "child")(Var Local(strlit "child"))Ku Enter on_error_decl eq_refl eq_refl)as(wc& -> &Ec&Hc).
cbn[eval lookup_kvar]in Ec;rewrite Cu in Ec;injection Ec as<-.
destruct(YaLC(set_locals ls(dec_clock u))z parent child v Evu Hc Sep Run)as(Gz&_&Fz).
split;[|split;[exact(eq_trans Gz Gu)|split;[exact Cu|]]].
+intros a Out;change(memory z a=memory s0 a);rewrite Fz;[exact(Mu a Out)|].
intros i Ii;apply Out;cbn in Ii|-*;tauto.
+change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run);exact Ku.
Qed.
Lemma YfR0(l:list funname)f:existsb(fun g=>bool_decide(g=f))l=true ->In f l.
Proof. intros E;apply existsb_exists in E as(g&I&B);apply bool_decide_spec in B;subst;exact I. Qed.
Example success_decl:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)).
Proof. vm_compute;reflexivity. Qed.
Example success_bodyof:bodyof(strlit "incorporate_child_on_success")=Yh guestFn_incorporate_child_on_success.
Proof. vm_compute;reflexivity. Qed.
Theorem YfR1 {F}(s0 x:state 64 F)parent child q:code s0=Yi ->FLOOKUP(globals s0)(strlit "ev")=Some(ValWord parent) ->Ya s0(strlit "child")child ->YaLB parent child ->reached root s0 q x ->YfQq q=true ->YfQx s0 x parent child.
Proof.
intros C Ev Ch Sep R.
destruct prefix_checks as(Decl&Parents&RootSafe&RootOff&Shapes&NoCall&OnlySucc&Croot&Cclosed).
assert(CrootP:forall f,In f(callees root) ->In f YfQs)by(intros f I;exact(YfR0 _ _((proj1(forallb_forall _ _)Croot)f I))).
assert(CclosedP:forall g f,In g YfQs ->In f(callees(bodyof g)) ->In f YfQs)by(intros g f Ig If;exact(YfR0 _ _((proj1(forallb_forall _ _)((proj1(forallb_forall _ _)Cclosed)g Ig))f If))).
assert(Where:forall p u,reached root s0 p u ->(p=root/\u=s0) \/exists g,In g YfQs/\In p(subs(bodyof g))).
{ intros p u At;destruct(YdiV root s0 YfQs C CrootP CclosedP p u At)as[L|G];[left|right;exact G].
destruct(YfQe _ _ _ _ L)as[(-> & ->)|(p1&u1&S1&_)];[split;reflexivity|inversion S1]. }
assert(Loc:forall p u,reached root s0 p u ->YfQq p=true ->YfQv p=true).
{ intros p u At Mp;destruct(Where p u At)as[(-> &_)|(g&Ig&Ip)];[rewrite RootOff in Mp;discriminate Mp|].
pose proof((proj1(forallb_forall _ _)OnlySucc)g Ig)as Og;apply orb_true_iff in Og as[Eg|Ng].
- apply bool_decide_spec in Eg;subst g;rewrite success_bodyof in Ip.
pose proof((proj1(forallb_forall _ _)Shapes)p Ip)as Sh;cbv beta in Sh;rewrite Mp in Sh;exact Sh.
- pose proof((proj1(forallb_forall _ _)Ng)p Ip)as Np;cbv beta in Np;rewrite Mp in Np;discriminate Np. }
induction R as[|p u q x At IH Edge].
- intro M;rewrite RootOff in M;discriminate M.
- intro Mq.
pose proof(YaR _ _ Parents root s0 p u C RootSafe At)as Safe.
assert(Parent:YjT YfQq p=true ->YfQq p=true).
{ intro K;unfold Yiw in Safe;rewrite K in Safe;destruct(YfQq p);[reflexivity|discriminate Safe]. }
pose proof(YN _ _ C _ _ At)as Cu.
destruct Edge.
+match type of At with reached _ _ ?P _=>assert(Mp:YfQq P=true)by(apply Parent;cbn[YjT];exact Mq)end.
pose proof(Loc _ _ At Mp)as Sh;cbn[YfQv]in Sh;apply negb_true_iff in Sh.
destruct(IH Mp)as(Mu&Gu&Cu' &Ku);split;[exact Mu|split;[exact Gu|split;[|exact Ku]]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|_];[subst;assert(T:bool_decide(strlit "child"=strlit "child")=true)by(apply bool_decide_spec;reflexivity);rewrite T in Sh;discriminate Sh|exact Cu'].
+apply IH;apply Parent;cbn[YjT];rewrite Mq;reflexivity.
+match type of At with reached _ _ ?P _=>assert(Mp:YfQq P=true)by(apply Parent;cbn[YjT];rewrite Mq;apply orb_true_r)end.
pose proof(Loc _ _ At Mp)as Sh;cbn[YfQv]in Sh;rewrite Mq in Sh.
match goal with E:evaluate(?a,_)=(None,_)|-_=>exact(YfQz s0 _ _ parent child a Sh(IH Mp)Sep Ev E)end.
+exfalso;match type of At with reached _ _ ?P _=>assert(Mp:YfQq P=true)end.
{ apply Parent;cbn[YjT];destruct(negb _)in Mq;rewrite Mq;[reflexivity|apply orb_true_r]. }
pose proof(Loc _ _ At Mp)as Sh;discriminate Sh.
+match goal with E:QJ.entry_call _ ?f _ _ _ _|-_=>assert(Af:YfQr f=true)by(eapply(Yb33 YfQq);[exact Decl|exact Cu|exact E|exact Mq]);rename E into H end.
apply bool_decide_spec in Af;subst.
destruct(Where _ _ At)as[(Er& ->)|(g&Ig&Ip)].
*injection Er;intros;subst.
destruct(YdG s0 _ _ body ls rt _ _ _ 0%nat(strlit "child")(Var Local(strlit "child"))C H success_decl eq_refl eq_refl)as(wc& -> &Ec&Hc).
cbn[eval lookup_kvar]in Ec;rewrite Ch in Ec;injection Ec as<-.
split;[intros a _;reflexivity|split;[reflexivity|split;[exact Hc|exact C]]].
*exfalso;pose proof((proj1(forallb_forall _ _)((proj1(forallb_forall _ _)NoCall)g Ig))_ Ip)as Nc.
cbn[YfQw]in Nc;rewrite(proj2(bool_decide_spec _))in Nc by reflexivity;discriminate Nc.
+match goal with E:QJ.entry_call _ ?f _ _ _ _|-_=>assert(Af:YfQr f=true)by(eapply(Yb33 YfQq);[exact Decl|exact Cu|exact E|exact Mq])end.
apply bool_decide_spec in Af;subst.
exfalso;destruct(Where _ _ At)as[(Er&_)|(g&Ig&Ip)];[discriminate Er|].
pose proof((proj1(forallb_forall _ _)((proj1(forallb_forall _ _)NoCall)g Ig))_ Ip)as Nc.
cbn[YfQw]in Nc;rewrite(proj2(bool_decide_spec _))in Nc by reflexivity;discriminate Nc.
+exfalso;match type of At with reached _ _ ?P _=>assert(Mp:YfQq P=true)by(apply Parent;cbn[YjT];rewrite Mq;reflexivity)end.
pose proof(Loc _ _ At Mp)as Sh;discriminate Sh.
+exfalso;pose proof(Loc _ _ At Mq)as Sh;discriminate Sh.
+exfalso;match type of At with reached _ _ ?P _=>assert(Mp:YfQq P=true)by(apply Parent;cbn[YjT];exact Mq)end.
pose proof(Loc _ _ At Mp)as Sh;discriminate Sh.
+exfalso;match type of At with reached _ _ ?P _=>assert(Mp:YfQq P=true)by(apply Parent;cbn[YjT];exact Mq)end.
pose proof(Loc _ _ At Mp)as Sh;discriminate Sh.
Qed.
  Theorem YfR2 {F}(s0 entry:state 64 F)parent child:code s0=Yi ->FLOOKUP(globals s0)(strlit "ev")=Some(ValWord parent) ->Ya s0(strlit "child")child ->YaLB parent child ->reached Ydt s0(Seq YoK Yu2)entry ->forall a,YC9 parent a ->memory entry a=memory s0 a.
Proof.
intros C Ev Ch Sep R.
assert(M:YfQq(Seq YoK Yu2)=true)by(vm_compute;reflexivity).
exact(proj1(YfR1 s0 entry parent child _ C Ev Ch Sep R M)).
Qed.
  Lemma YfR3 parent child:w2n child+280<=w2n parent ->YH parent ->YaLB parent child.
Proof.
intros Le(_&Hi&_)i j Ii Ij E;apply(f_equal w2n)in E.
assert(D:dimword 64=18446744073709551616)by reflexivity.
assert(Bi:i<=184)by(cbn in Ii;intuition subst;lia).
assert(Bj:j<=184)by(cbn in Ij;intuition subst;lia).
unfold scratchEnd in Hi;rewrite !Yq in E by lia;lia.
Qed.
Theorem YfR4 {F}(u:state 64 F)parent child:mapped u ->YF u parent ->Ya u(strlit "child")child ->w2n child+280<=w2n parent ->YH parent ->forall entry,reached Ydt u(Seq YoK Yu2)entry ->forall a,YC9 parent a ->memory entry a=memory u a.
Proof.
intros M Ev Ch Le Fr entry R.
exact(YfR2 u entry parent child(proj1 M)Ev Ch(YfR3 parent child Le Fr)R).
Qed.
End Q3y.
Module QbE9.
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
Import QT QN.
Open Scope N_scope.
Import QU QZ Qap Qa2 Qpy Qa7 QaZ QJ Qlk Qos Qtj QaM QmC Qbr Qa5 Qbb Qax Qer QcZ Qlt Qt9.
Import alignment.
Import Qvh Qar Qaa Qos QJ.
Import SourceSemantics Parameters.
Import QHb Qqz QHd Qab Qq8 QJo QiX.
  Theorem YfR5 {F}(s t:state 64 F)ev rec tail empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->child_arena s rec ->Ykn ev rec tail ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists site last m fp sp,reached Ybn s launch_tail site/\ evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ Ya site(strlit "cm")m/\memaddrs s m/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ w2n fp<=w2n m/\w2n m+176<=w2n sp/\globals site=globals s|+ (strlit "scratch_ptr",ValWord m) /\ Yl site m 152=Yl s ev 168/\Yl site m 160=Yl s ev 176/\ Yj t=Yj last/\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a/\ forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(Ymc s ->YiP site m).
Proof.
intros C Ev Empty Arena Geo Run.
destruct(YdDj s t ev empty C Ev Empty Run)as(v&last&Here&Bind&Outer&Slots&G&Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qt9.child_msg_site,Ybn in Bind,Here;rewrite YapS in Bind,Here.
destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs&p&ls&rt&rv&endc&final&Args&Look&Body&Rest&BindingExit).
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body)as Shape.
destruct(rv)as[[m]| |];try discriminate Shape.
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body)as Launch.
assert(Cv:code v=Yi)by(rewrite(YlT _ _ _ _ Here);exact C).
destruct(Av)as(fp&sp&Fp&Sp&Order&Below).
destruct Geo as((Floor&Fit&Al) &Gap&_);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(YI3(dec_clock v)vs p ls rt Fn)as(-> &gas&bank&Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(Yd3x(set_locals ls(dec_clock v))endc ev fp sp gas bank(ValWord m)Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia)Typed Body)as(m' & [= <-] &Valid&Low&High&A&B).
destruct(YPx(set_locals ls(dec_clock v))endc fp sp(ValWord m)Cv Sp Fp Order Body)as(m' & [= <-] &_&_&Globals).
assert(Old:forall off,off=168 \/off=176 ->Yl v ev off=Yl s ev off).
{ intros off I;unfold Yl;apply Frame;intros i In Eq;apply Qa7.YdI in Eq; [cbn in In;intuition lia|change(dimword 64)with 18446744073709551616;lia|cbn in In;change(dimword 64)with 18446744073709551616;intuition lia]. }
destruct(YTT(set_locals ls(dec_clock v))endc fp sp gas bank(ValWord m)Cv Sp Fp Order Typed Body)as(region&Above&End&Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(YbH _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite<-G;exact Sp|split;[rewrite<-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite<-G;exact Globals|]]].
split;[exact(eq_trans A(Old 168(or_introl eq_refl)))|split;[exact(eq_trans B(Old 176(or_intror eq_refl)))|]].
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ intro Q;change(YiP endc m);eapply YdDr;[exact Cv|exact(YdDq s v Q Slots)|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a[LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite Yq in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
Import Qgb QfB QwM QIv QPQ Qae Qad Qaa Qap Qey Qs7 Qar Qbb Quw Qbu.
  Lemma YfR6 {F}(s:state 64 F)ev rec hp a:YEa s ev rec ->YH ev ->Yn s hp ->YeP s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev.
Proof.
intros(tab&keys&nodes&ord&c&size&stride&P136&R&Order&Own&Rb&Lh)Fr Hp A.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Order as(O1&O2&O3&O4&O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h&Hh&Hl).
unfold Yn in Hh,Hp;rewrite Hp in Hh;injection Hh as<-;change(w2n Yy)with scratchStart in Hl.
destruct A as[(t' &T' &D)|(l' &L' &i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|B]];[left;reflexivity|right;left;reflexivity|right;right].
destruct(Y9S s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[lia|].
destruct(Yf8o s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];lia.
- destruct Own as(l&data&count&cp&L88&_&Sl&Lp&_).
rewrite L88 in L';injection L' as<-.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply Yq;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
right;right;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
  Theorem YfR7 {F}(s t:state 64 F)ev rec tail empty root stack bs tx msg fence first:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->child_arena s rec ->Ykn ev rec tail ->YZ s ->nested_frames root stack((ev,rec)::tail) ->YFL s bs tx msg fence first((ev,rec)::tail) ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists site last m fp sp,reached Ybn s launch_tail site/\ evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ Ya site(strlit "cm")m/\memaddrs s m/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ w2n fp<=w2n m/\w2n m+176<=w2n sp/\globals site=globals s|+ (strlit "scratch_ptr",ValWord m) /\ Yl site m 152=Yl s ev 168/\Yl site m 160=Yl s ev 176/\ Yj t=Yj last/\(Ymc s ->YiP site m) /\ YFL site bs tx msg fence first((ev,rec)::tail).
Proof.
intros C Ev Empty Arena Geo Ga N(Cs&Full)Run.
destruct(YfR5 s t ev rec tail empty C Ev Empty Arena Geo Run)as(site&last&m&fp&sp&Reach&Rest&Cm&Valid&Sp&Fp&B1&B2&G&A1&A2&St&Keep&Q).
exists site,last,m,fp,sp;repeat(split;[assumption|]).
destruct Ga as(hp&fp' &sp' & (Hpg&Fpg&Spg) & (HpLo&HpHi&FpLo&FS&SpHi&_)).
rewrite Fp in Fpg;injection Fpg as<-;rewrite Sp in Spg;injection Spg as<-.
destruct Arena as(fp2&sp2&Fp2&Sp2&Ord2);rewrite Fp in Fp2;injection Fp2 as<-;rewrite Sp in Sp2;injection Sp2 as<-.
assert(Hp:Yn s hp)by exact Hpg.
pose proof(proj1(proj2 Geo))as GapG.
assert(Kc:forall p r,List.In(p,r)((ev,rec)::tail) ->forall a,YeP s p a ->memory site a=memory s a).
{ intros p r I a A;apply Keep.
destruct(Yf8p s p r hp(YfC s p r(Full p r I))Hp ltac:(destruct I as[E|I];[injection E as<- <-;exact((proj1 Geo))|exact(proj2(Ymh _ _ _ _ _ N p r I))])a A)as[Lo|Hi]; [left;lia|right;split;[|]].
- destruct I as[E|I];[injection E as E1 E2;subst p r;lia|pose proof(proj1(Ymh _ _ _ _ _ N p r I));lia].
- intros off In E;subst a.
pose proof((proj1 Geo))as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w off)%w=w2n ev+off)by(apply Yq;change(dimword 64)with 18446744073709551616;cbn in In;intuition lia).
destruct I as[E|I].
+injection E as<- <-.
destruct(YfR6 s ev rec hp _(YfC s ev rec(Full ev rec(or_introl eq_refl)))((proj1 Geo))Hp A)as[E|[E|E]];try(apply(f_equal(@w2n 64))in E;rewrite Off,Yq in E by(change(dimword 64)with 18446744073709551616;lia));cbn in In;rewrite ?Off in E;intuition lia.
+pose proof(proj1(Ymh _ _ _ _ _ N p r I));rewrite Off in Hi;cbn in In;intuition lia. }
split.
- apply(YfHL s site bs tx msg fence first _ Cs Full(YbH _ _ _ _ Reach)(reached_byte_order _ _ _ _ Reach));[| |exact Kc].
+intros k In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[subst k;cbn in In;intuition discriminate|reflexivity].
+intros a A;apply Keep;left;lia.
- intros p r I;apply(YoF s site p r(Full p r I));[exact(YbH _ _ _ _ Reach)| |exact(Kc p r I)].
intros low(h&H&L);exists h;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact(conj H L)].
Qed.
End QbE9.
Module QbEA.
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
Import QT QN QU QdH.
Import asm.
Import panLang.
Import QoT Qa1 Qam QaO Qa7 QmZ.
Import Qjf Qge Qa9K QJ QY.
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
Import QT QN QU QdH.
Import asm.
Import panLang.
Import QoT Qa1 Qam QaO Qa7 QmZ.
Import Qjf QZ Qc9 Qa2 Qge Qa9J QJ QY QPS.
  Theorem YfR8 {F} tail(s t:state 64 F)ev reg reservoir spill ret:FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->eval s(Yhb 64)=Some(ValWord reg) ->eval s(Yhb 72)=Some(ValWord reservoir) ->eval s(Yhb 192)=Some(ValWord spill) ->evaluate(YaL6 tail,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F)regular' reservoir' spill',evaluate(tail,u)=(Some(panSem.Return ret),last) /\ memory last=memory t/\ globals last=globals t/\memaddrs last=memaddrs t/\be last=be t/\ code u=code t/\ memory u(ev+n2w 64)%w=panSem.Word regular' /\ memory u(ev+n2w 72)%w=panSem.Word reservoir' /\ memory u(ev+n2w 192)%w=panSem.Word spill' /\ w2n regular'<=w2n reg+N.min(w2n reservoir) (w2n spill) /\ w2n regular'+w2n reservoir'<=w2n reg+w2n reservoir/\ w2n regular'+w2n spill'<=w2n reg+w2n spill/\reached(YaL6 tail)s tail u/\ (forall a,(forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
Proof.
intros Ev R B S Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(x&last&Init&Body& ->).
change(eval s(Yhb 72)=Some x)in Init;rewrite B in Init;injection Init as<-.
set(entry:=set_var YaL2(ValWord reservoir)s)in*.
assert(Rep:Ya entry YaL2 reservoir)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cond:eval entry(Cmp Lower(Yhb 192)YaL3)=Some(ValWord(if w2n spill<? w2n reservoir then n2w 1 else n2w 0))).
{ assert(Sp:eval entry(Yhb 192)=Some(ValWord spill))by exact S.
cbn[eval];rewrite Sp;change(eval entry YaL3)with(FLOOKUP(locals entry)YaL2);rewrite Rep.
cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
set(test:=If(Cmp Lower(Yhb 192)YaL3) (Assign Local YaL2(Yhb 192))panLang.Skip).
assert(At:reached(YaL6 tail)s(Seq test(YaL5 tail))entry)by(eapply reached_child;[apply reached_root|apply dec_run with(val:=ValWord reservoir);[exact B|reflexivity]]).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite Cond in Body.
match goal with|- ?conclusion=>assert(Post:forall(st:state 64 F)v,FLOOKUP(globals st) (strlit "ev")=Some(ValWord ev) ->Ya st YaL2 v ->w2n v=N.min(w2n reservoir) (w2n spill) ->eval st(Yhb 64)=Some(ValWord reg) ->eval st(Yhb 72)=Some(ValWord reservoir) ->eval st(Yhb 192)=Some(ValWord spill) ->evaluate(YaL5 tail,st)=(Some(panSem.Return ret),last) ->evaluate(test,entry)=(None,st) ->memory st=memory s ->conclusion)end.
{ intros st v G K Min R' B' S' E Test Same.
destruct(YbO3 _ _ _ _ _ _ _ _ _ G K R' B' S' E)as(u&Tail&C&D&Z&Cut&Keep).
exists u,last,(reg+v)%w,(reservoir-v)%w,(spill-v)%w.
split;[exact Tail|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[symmetry;exact(evaluate_code_invariant _ _ _ _ Tail)|];split;[exact C|];split;[exact D|];split;[exact Z|].
assert(Path:reached(YaL6 tail)s tail u)by(eapply reached_trans;[eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Test)]|exact Cut]).
assert(Mem:forall a,(forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a)by(intros a Outside;rewrite(Keep a Outside),Same;reflexivity).
split;[|split;[|split;[|auto]]];pose proof(YayJ reg v).
all:try rewrite !word_sub_w2n by(apply WORD_LS;lia);lia. }
destruct(w2n spill<? w2n reservoir)eqn:L in Body.
- apply N.ltb_lt in L;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body;cbn iota in Body.
rewrite(evaluate_eqn(Assign _ _ _))in Body;cbn[evaluate_body]in Body.
assert(Sp:eval entry(Yhb 192)=Some(ValWord spill))by exact S;rewrite Sp in Body.
destruct(is_valid_value _ _ _ _)eqn:Valid in Body;[|discriminate Body].
eapply(Post(set_var YaL2(ValWord spill)entry)spill);try eassumption;try lia.
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+unfold test;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Cond,(proj2(N.ltb_lt _ _)L).
change(evaluate(Assign Local YaL2(Yhb 192),entry)=(None,set_var YaL2(ValWord spill)entry));rewrite evaluate_eqn;cbn[evaluate_body];rewrite Sp,Valid;reflexivity.
+reflexivity.
- apply N.ltb_ge in L;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;eapply(Post entry reservoir);try eassumption;try lia.
+unfold test;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Cond;rewrite(proj2(N.ltb_ge _ _)L);change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity.
+reflexivity.
Qed.
Theorem YfR9 {F} (s t:state 64 F)parent child ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->YaLB parent child -> (forall i,List.In i YaLA ->(child+n2w 192)%w<>(parent+n2w i)%w) -> (forall i,List.In i[64;72;192] ->memaddrs s(parent+n2w i)%w) ->evaluate(Yh guestFn_incorporate_child_on_success,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F),evaluate(YYl,u)=(Some(panSem.Return ret),last) /\memory t=memory last/\ globals t=globals last/\memaddrs t=memaddrs last/\be t=be last/\code u=Yi/\ spendable u parent<=spendable s parent+spendable s child/\ reached(Yh guestFn_incorporate_child_on_success)s YYl u/\ (forall a,YC9 parent a ->memory u a=memory s a).
Proof.
intros Code Ev Child Sep ChildSp Dom Run.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)as Ct.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt.
rewrite success_merge_site in Run;destruct(YbO2 _ _ _ _ _ Code Child Run)as(en&post&mid&value&Merge&Gen&Men&Kid&Gmid&Mmid&Lmid&Tail&First).
assert(G:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by(rewrite Gen;exact Ev).
destruct(YaLC _ _ _ _ _ G Kid Sep Merge)as(Gl&Merged&Outside).
assert(Parent:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord parent))by(rewrite Gmid,Gl;exact G).
assert(KidMid:Ya mid(strlit "child")child)by(unfold Ya;rewrite Lmid;exact Child).
destruct(Merged 64 ltac:(cbn;auto))as(pr&cr&P&Ch&Reg);destruct(Merged 72 ltac:(cbn;auto))as(pb&cb&_&_&Bank).
destruct(Yc4 _ _ _ _ _ _ Tail)as(w&Add&Repay).
destruct(YaL9 _ _ _ _ 192 Parent KidMid Add)as(ps&cs&PS&CS&Debt&Other).
destruct(Ybr _ _ _ _ Add)as(_&Gw).
assert(Ew:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by(rewrite Gw;exact Parent).
assert(Dw:memaddrs w=memaddrs s)by(rewrite<-Dt;symmetry;exact(proj1(evaluate_invariants _ _ _ _ Repay))).
destruct(YfR8 YYl w t parent(pr+cr)%w(pb+cb)%w(ps+cs)%w ret Ew)as(u&last&rr&rb&rs&R&Mem&Gm&Dm&Bm&Cu&Rr&_&Rs&_&_&Credit&Reach&Prefix).
- apply(Yfl _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold Yl;rewrite Other by frame_offsets;rewrite Mmid;exact Reg].
- apply(Yfl _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold Yl;rewrite Other by frame_offsets;rewrite Mmid;exact Bank].
- apply(Yfl _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|exact Debt].
- exact Repay.
- unfold Yl in P,Ch,PS,CS;rewrite Men in P,Ch;rewrite Mmid in PS,CS.
rewrite Outside in PS by(intros i In;destruct In as[<-|[<-|[<-|[]]]];frame_offsets).
rewrite Outside in CS by exact ChildSp;rewrite Men in PS,CS.
exists u,last;split;[exact R|split;[symmetry;exact Mem|split;[symmetry;exact Gm|split;[symmetry;exact Dm|split;[symmetry;exact Bm|split;[congruence|]]]]]].
split;[|split].
+unfold spendable,Ybw,Yl;rewrite Rr,Rs,P,Ch,PS,CS.
pose proof(YayJ pr cr);pose proof(YayJ ps cs);lia.
+rewrite success_merge_site;eapply reached_trans;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Add)]|exact Reach].
+intros a Dist;rewrite Prefix,Other,Mmid,Outside,Men;try reflexivity.
*intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
*apply Dist;cbn;auto.
*intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
Qed.
End QbEA.
Module QbEB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QU Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qa9 Qaj4 Qul Qgo QUw Qbi Q8X QakT Qaku Qby QaQ Qau Qm5 Qakx QjU Qb2 Qap QUO QEo QazI Q6o QaR Qay Qao QeR QazH Qa4.
Theorem YfRA {F}(s t:state 64 F)bs tx msg fence first owns child floor account storage rv k:mapped s ->Ya s(strlit "child")child ->YH child ->YfF s floor child account storage ->Ybi s child msg ->Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return rv),t) ->source_work YA(Yh guestFn_rollback_child_access)s=Some k ->k<=paired_access_quote(memory s)child/\Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ Ywz(fun a=>YE8 account a \/YE8 storage a)(memory s)(memory t) /\ exists hp old fresh,YIA s bs tx msg fence first hp old fresh[account;storage]owns/\ (forall a,Yi1 bs tx msg(old++fresh)a ->memory t a=memory s a).
Proof.
intros M Ch(Low&Roof&_)Access Links(hp&old&fresh&warm&L)Bs Tx Msg Run Work.
pose proof L as(H&Al&Hi&BL&TL&MF&Fst&Limit&BG&TG&B&T&Warm&Gr&ND&Bounds).
destruct(YWl s hp floor child msg old fresh warm account storage _ Warm Gr Access Links)as(-> &AR&SR).
destruct Access as(A&S&A20&S52&_&_&Sep&_).
change(w2n child+280<=2965299200)in Roof;change(w2n hp<=scratchStart)in Hi.
destruct(YeWv s t child hp account storage rv k M Ch ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)A S A20 S52 AR SR Sep Run Work)as(Price&AT&ST&Write).
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(YbU key _(YbM key 12)_ _ s t _(proj1 M)Run);vm_compute;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YeXC s t bs tx msg fence first hp old fresh account storage owns L Bs Tx Msg Keys Dom Byte Write AT ST)as(Post&Cold).
split;[exact Price|split;[exists hp,old,fresh,[account;storage];exact Post|]].
split;[|split;[exact Write|exists hp,old,fresh;auto]].
refine(proj2(YeXA s t hp owns _ account storage Gr ND _ _ Dom Byte Write AT ST));apply in_or_app;right;cbn;auto.
Qed.
End QbEB.
Module QoY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qam Qap Qab Qa1 QdH QZ.
Import asm.
Import QmZ QQ QaP Qao Qay Qf0 QpE QJ.
Import alignment.
Import Qad Qbe Qam QU Qap Qau QZ QD6 Qa7 Qaa Qa1 QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q4b QD6 QmI QVb Qac QDa QP5.
Import SourceAllocation.
Import QE1 Qmi Qbu Qau QD6 QmI QVb Q6u QPQ Qbv QV8 Qey QbAy Qs7 QfB.
Open Scope N_scope.
Import Qab Qnc.
Lemma YfRB {F}(x:state 64 F)bs tx msg fence first frames:Ycx(Yj x)bs tx msg fence first frames ->Ycx x bs tx msg fence first frames.
Proof.
intros(owns&Rt&Res);exists owns;split.
- exact(Yji(Yj x)x bs tx msg fence first owns Rt eq_refl eq_refl(fun k _=>eq_refl)(fun a _=>eq_refl)).
- intros p r I b len Seg;exact(Res p r I b len Seg).
Qed.
Lemma YfRC {F}(x:state 64 F)bs tx msg fence first frames:Ycx x bs tx msg fence first frames ->Ycx(Yj x)bs tx msg fence first frames.
Proof.
intros(owns&Rt&Res);exists owns;split.
- exact(Yji x(Yj x)bs tx msg fence first owns Rt eq_refl eq_refl(fun k _=>eq_refl)(fun a _=>eq_refl)).
- intros p r I b len Seg;exact(Res p r I b len Seg).
Qed.
  Theorem union_reserved {F}(s t:state 64 F)root stack ev rec tail tab keys nodes ord cap size stride rv bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->mapped s ->Ya s(strlit "dst")tab ->YnX s tab keys nodes ord cap size stride ->YsR tab keys nodes ord ev stride cap ->YzI s tail -> (forall p r b len,List.In(p,r)tail ->YeY s p b len ->forall a,YD b len a ->YOJ s tab stride a) ->Yl s ev 136=panSem.Word tab ->Ycx s bs tx msg fence first((ev,rec)::tail) ->evaluate(Yh guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->Ycx t bs tx msg fence first((ev,rec)::tail).
Proof.
intros N M Dst R Order Tf Sp P136 C Run.
set(P:=fun st:state 64 F=>Ycx st bs tx msg fence first((ev,rec)::tail) /\YzI st tail/\ (forall p r b len,List.In(p,r)tail ->YeY st p b len ->forall a,YD b len a ->YOJ st tab stride a) /\ Yl st ev 136=panSem.Word tab).
enough(H:P(Yj t))by exact(YfRB t _ _ _ _ _ _(proj1 H)).
refine(YblH s P(proj1 M)_ t rv Run(conj(YfRC s _ _ _ _ _ _ C)(conj Tf(conj Sp P136)))).
intros entry finish v At Set_(Cq&Tf' &Sp' &Q136).
destruct(YblN s entry tab(proj1 M)Dst At)as(caller&key&val&_&T&K&V&_).
pose proof(Yf7o s entry tab keys nodes ord cap size stride M Dst R At)as Re.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(ready_heap entry tab keys nodes ord cap size stride Re)as(hp&Hp&_).
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Order as(O1&O2&O3&O4&O5).
assert(Keep:forall x,w2n ev+88<=w2n x ->memory finish x=memory entry x).
{ intros x A;apply(Yf6R entry finish tab keys nodes ord key x cap size stride(Word val)v Re Me T K V Set_); [change(w2n Yy)with scratchStart;lia|unfold YGl,Yuk;repeat split;right;lia]. }
split;[|split;[|split]].
- try apply YfRC;destruct(YfRB entry _ _ _ _ _ _ Cq)as(owns&Rt&Res).
destruct(Yf9B entry finish bs tx msg fence first owns ev tab keys nodes ord cap size stride key(Word val)v Rt Fe Q136 Re Order(Res ev rec(or_introl eq_refl))Me T K V Set_)as(Rt' &Act).
eexists;split;[exact Rt'|].
intros q r'[E|I]b len Seg;[injection E as E1 E2;subst q r';exact(Act b len Seg)|].
destruct(Ymh _ _ _ _ _ N q r' I)as(Above&Fq).
pose proof(YfC entry q r'(Tf' q r' I))as(tq&ok&on&oo&oc&sz&st&Pq&_&Oq&_&Rq104&_).
pose proof Oq as(Q1&Q2&Q3&Q4&Q5).
pose proof Fq as(_&Rq&_);change scratchEnd with 2965299200 in Rq.
assert(Rs:YeY entry q b len).
{ apply(YDb entry finish q tq b len Pq).
- apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I2;apply Keep;rewrite Yq by(cbn in I2;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I2;intuition lia.
- exact Seg. }
destruct(Res q r'(or_intror I)b len Rs)as(O&A);split;[left;exact O|exact A].
- exact(Yf9C entry finish root stack ev rec tail tab keys nodes ord cap size stride key(Word val)v hp N Tf' Hp Re Order Me T K V Sp' Set_).
- exact(Yf9D entry finish root stack ev rec tail tab keys nodes ord cap size stride key(Word val)v N Tf' Re Order Me T K V Sp' Set_).
- change(memory finish(ev+n2w 136)%w=panSem.Word tab);rewrite Keep;[exact Q136|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
Import QbAp Qny.
  Import QaQ QKh Qbu QDa Qad Qaa Qap QZ.
  Import Qac.
  Definition YfRD {F}(st:state 64 F)(ev:word 64)(tail:list(word 64*word 64)):=forall q r,List.In(q,r)tail ->exists tq,Yl st q 136=panSem.Word tq/\w2n ev+88<=w2n tq/\w2n tq+88<=w2n q.
  Theorem YfRE {F}(s t:state 64 F)root stack ev rec tail tab keys nodes ord cap size stride rv bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->mapped s ->Ya s(strlit "dst")tab ->YnX s tab keys nodes ord cap size stride ->YsR tab keys nodes ord ev stride cap ->Yl s ev 136=panSem.Word tab ->YfRD s ev tail ->Ycx s bs tx msg fence first((ev,rec)::tail) ->evaluate(Yh guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->Ycx t bs tx msg fence first((ev,rec)::tail) /\Yl t ev 136=panSem.Word tab/\ (forall q r,List.In(q,r)tail ->Yl t q 136=Yl s q 136).
Proof.
intros N M Dst R Order P136 Hd C Run.
set(P:=fun st:state 64 F=>Ycx st bs tx msg fence first((ev,rec)::tail) /\YfRD st ev tail/\Yl st ev 136=panSem.Word tab/\ (forall q r,List.In(q,r)tail ->Yl st q 136=Yl s q 136)).
enough(H:P(Yj t))by(destruct H as(H1&_&H3&H4);exact(conj(YfRB t _ _ _ _ _ _ H1)(conj H3 H4))).
refine(YblH s P(proj1 M)_ t rv Run(conj(YfRC s _ _ _ _ _ _ C)(conj Hd(conj P136(fun _ _ _=>eq_refl))))).
intros entry finish v At Set_(Cq&Hq&Q136&QE).
destruct(YblN s entry tab(proj1 M)Dst At)as(caller&key&val&_&T&K&V&_).
pose proof(Yf7o s entry tab keys nodes ord cap size stride M Dst R At)as Re.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Order as(O1&O2&O3&O4&O5).
assert(Keep:forall x,w2n ev+88<=w2n x ->memory finish x=memory entry x).
{ intros x A;apply(Yf6R entry finish tab keys nodes ord key x cap size stride(Word val)v Re Me T K V Set_); [change(w2n Yy)with scratchStart;lia|unfold YGl,Yuk;repeat split;right;lia]. }
assert(Qoff:forall q r,List.In(q,r)tail ->forall j,j<=232 ->w2n(q+n2w j)%w=w2n q+j).
{ intros q r I j J;destruct(Ymh _ _ _ _ _ N q r I)as(_&Fq);pose proof Fq as(_&Rq&_);change scratchEnd with 2965299200 in Rq.
apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(Qabove:forall q r,List.In(q,r)tail ->w2n ev+176<=w2n q).
{ intros q r I;destruct(Ymh _ _ _ _ _ N q r I)as(Hr&Fq).
destruct(Hq q r I)as(tq&_&L1&L2);lia. }
split;[|split;[|split]].
- apply YfRC;destruct(YfRB entry _ _ _ _ _ _ Cq)as(owns&Rt&Res).
destruct(Yf9B entry finish bs tx msg fence first owns ev tab keys nodes ord cap size stride key(Word val)v Rt Fe Q136 Re Order(Res ev rec(or_introl eq_refl))Me T K V Set_)as(Rt' &Act).
eexists;split;[exact Rt'|].
intros q r'[E|I]b len Seg;[injection E as E1 E2;subst q r';exact(Act b len Seg)|].
destruct(Hq q r' I)as(tq&Tq&L1&L2).
assert(Rs:YeY entry q b len).
{ apply(YDb entry finish q tq b len Tq).
- apply Keep;rewrite(Qoff q r' I 136)by lia;pose proof(Qabove q r' I);lia.
- intros i I2;apply Keep;rewrite Yq by(cbn in I2;pose proof(w2n_lt q);intuition lia);cbn in I2;intuition lia.
- exact Seg. }
destruct(Res q r'(or_intror I)b len Rs)as(O&A);split;[left;exact O|exact A].
- intros q r I;destruct(Hq q r I)as(tq&Tq&L1&L2);exists tq;split;[|split;[exact L1|exact L2]].
change(memory finish(q+n2w 136)%w=panSem.Word tq);rewrite Keep;[exact Tq|rewrite(Qoff q r I 136)by lia;pose proof(Qabove q r I);lia].
- change(memory finish(ev+n2w 136)%w=panSem.Word tab);rewrite Keep;[exact Q136|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros q r I;rewrite<-(QE q r I);change(memory finish(q+n2w 136)%w=memory entry(q+n2w 136)%w);apply Keep.
rewrite(Qoff q r I 136)by lia;pose proof(Qabove q r I);lia.
Qed.
  Import Qam Que.
      Lemma Yib {F}(s t:state 64 F)bs tx msg fence first frames:memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Ycx s bs tx msg fence first frames ->Ycx t bs tx msg fence first frames.
Proof.
intros Mem G Dom Be(owns&Rt&Res);exists owns;split.
- apply(Yji s t bs tx msg fence first owns Rt Dom Be);[intros k _;rewrite G;reflexivity|intros a _;rewrite Mem;reflexivity].
- intros p r I b len Seg;apply(Res p r I b len).
destruct Seg as(tab&keys&nodes&ord&cap&T136&K&N&O&C&Small&Heap&Eb&L).
unfold Yl in*;rewrite Mem in T136,K,N,O,C;exists tab,keys,nodes,ord,cap;unfold Yl;auto 10.
Qed.
Import extra.
Import alist.
Import QkZ Qay Qao QmI QVb Que Q8e Qbv QKh.
Local Definition YfRF:=match Yu2 with Seq _(Seq p _)=>p|_=>panLang.Skip end.
Local Example union_site_shape:YfRF=panLang.Call(Some(None,None))(strlit "htab_union_into")[Ybc(strlit "ev")136;YlN 136].
Proof. reflexivity. Qed.
  Theorem union_call_reserved {F}(b z:state 64 F)parent prec older root stack tab keys nodes ord cap size stride bs tx msg fence first:mapped b ->FLOOKUP(globals b)(strlit "ev")=Some(ValWord parent) ->Yl b parent 136=panSem.Word tab ->YfRD b parent older ->YnX b tab keys nodes ord cap size stride ->YsR tab keys nodes ord parent stride cap ->nested_frames root stack((parent,prec)::older) ->Ycx b bs tx msg fence first((parent,prec)::older) ->evaluate(YfRF,b)=(None,z) ->Ycx z bs tx msg fence first((parent,prec)::older) /\ Yl z parent 136=panSem.Word tab/\(forall q r,List.In(q,r)older ->Yl z q 136=Yl b q 136).
Proof.
intros Mb Ev P136 Hd R Order N C Call.
rewrite union_site_shape in Call.
destruct(Yaz YA(panLang.Call(Some(None,None))(strlit "htab_union_into")[Ybc(strlit "ev")136;YlN 136])b)as(j&W).
destruct(YCb _ _ _ _ _ Call W)as(vs&fn&ls&sh&val&fin&k&Args&Look&Body&_& -> &_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval b(Ybc(strlit "ev")136))as[tv|]eqn:T;[|discriminate Args].
destruct(eval b(YlN 136))as[sv|]eqn:S;[|discriminate Args].
injection Args as<-.
unfold Ybc in T;cbn[eval]in T;rewrite(YdQ b _ parent 136 Ev)in T.
cbn[mem_load mem_load_f ValWord is_wf_shape]in T.
destruct(classical_dec _)as[Dom|];[|discriminate T].
rewrite(loaded_word(memory b)(parent+n2w 136)%w)in T;injection T as<-.
assert(Lt:load_table(memory b)parent 136=tab)by(unfold load_table;unfold Yl in P136;rewrite P136;reflexivity).
assert(Fn:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yh guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
set(en:=set_locals _(dec_clock b))in Body.
assert(Men:mapped en)by exact Mb.
assert(D:Ya en(strlit "dst")tab).
{ unfold Ya,en;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;cbn.
unfold load_table in Lt;rewrite<-Lt;reflexivity. }
pose proof(YfRE en fin root stack parent prec older tab keys nodes ord cap size stride val bs tx msg fence first N Men D ltac:(apply(YWM b en tab keys nodes ord cap size stride R eq_refl);[intros low L;exact L|intros;reflexivity])Order P136 Hd(Yib b en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl C)Body)as(Cf&F136&FO).
split;[exact(Yib fin(set_locals(locals b)fin)_ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Cf)|split;[exact F136|exact FO]].
Qed.
  Import Qa1 Q9S.
  Lemma YfRG {F} root(start:state 64 F)key sh e q(s t:state 64 F)v:reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->exists x u,reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\ memory t=memory u/\globals t=globals u/\memaddrs t=memaddrs u/\be t=be u.
Proof.
intros At E;destruct(YbO9 _ _ _ _ _ _ _ _ _ At E)as(x' &u' &X' &A' &B' &_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&X&B& ->).
rewrite X in X';injection X' as<-;rewrite B in B';injection B' as<-.
exists x,u;repeat split;assumption.
Qed.
Import QbAp.
  Import Q3y.
  Import QZ.
  Import QoL FrameIterationWork QtL.
    End QoY.
Module QbEC.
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
Import QT QN Qam.
Open Scope N_scope.
Import QU Qap Qa2 Qpy Qly Qa7 QaZ QpT QsU Qm9 Qa1 QaA QJ QC7 Qab Qlk.
Theorem YfRH {F}(s t:state 64 F)ev empty flag:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->flag=ValWord(n2w 0) /\exists u last,reached Ybn s YTn u/\ evaluate(YTn,u)=(Some(panSem.Return flag),last) /\Yj t=Yj last/\globals u=globals s/\ (forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros Code Ev Empty Run Nonone.
pose proof(reached_root Ybn s)as Root;rewrite begin_generic_shape in Run;change(reached Ybn s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YE0(Dec(strlit "msg")One(Ybc(strlit "ev")112)Yap2)))s)in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e&z&Read&Next&End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YdO _ _ _ _ _(YnG YE0 eq_refl)Next)as(y&Clear&Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcNm x y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&last&V&Tail&End2).
destruct(Qly.YTk _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ybc(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YVy(snd YxW),u)=(Some(panSem.Return flag),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YVy,u))as[[r|]mid]eqn:Guard.
2:{ exfalso;exact(Nonone(Yap5 _ _ _ Tail)). }
injection Tail as -> ->;split;[exact(YapV _ _ _ Guard)|].
unfold YVy in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u(fst(fst YxW)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate].
exists u,last;split.
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run(fst(fst YxW))YTn panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]].
Qed.
End QbEC.
Module Q7k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import QZ Qka QbQ.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import QrX Qj6.
Definition Ykg:list N:=[64;72;144;152;192;216].
Lemma YfRI {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:YH ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,(forall i,List.In i Ykg ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Gl Dom Byte Keep((V&C&B&Stack) &Ix).
assert(Cells:forall j,List.In j[8;16;232] ->Yl t ev j=Yl s ev j).
{ intros j J;unfold Yl;apply Keep;intros i I Eq;apply YdI in Eq;cbn[Ykg List.In]in*;change(dimword 64)with 18446744073709551616 in*;intuition lia. }
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;rewrite Gl,!Cells by(cbn;auto);exact Fields. }
apply(YVZ s t bs pl rows n bo arr tx log builder msg fence first Ix);try assumption;[intros;now rewrite Gl|].
intros addr Low;apply Keep;intros i I;apply Yrv;try exact Fr;cbn[Ykg List.In]in I;intuition lia.
Qed.
End Q7k.
Module QbED.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qcf Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO QaO Qbe.
Import asm.
Import lemmas.
Import QrX QaK Q7k.
Lemma YfRJ {F}(s t:state 64 F)ev rec a e bs pl rows n bo arr tx log builder msg fence first:YwN Ykg a e=true ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Store a e,s)=(None,t) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Safe Fr Live Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| |]|]eqn:A,(eval s e)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YB8 _ _ _ s ev dst v Safe(proj1(proj1 Live))A V)as(i&scalar&In& -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YfRI s t ev rec bs pl rows n bo arr tx log builder msg fence first Fr(proj2(Ybr _ _ _ _ Run))D B);[|exact Live].
intros addr Away;apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run)));exact(Away i In).
Qed.
End QbED.
Module QbEE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa4 Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import QrX.
Import Qbr Q7k QJn QvD Qa5z Qco ProtectedGlobal.
Lemma YfRK {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YqQ,s)=(None,t) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run;pose proof(proj1(proj1 Live))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbU k _(YbM k 3) (YqQ)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(YfRI s t ev rec bs pl rows n bo arr tx log builder msg fence first Fr Gl D B);[|exact Live].
rewrite evaluate_eqn in Run;cbn[YqQ evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YYa s t _ _(panLang.Const(n2w 183600)) (n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycr s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(YayZ entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybx entry ev 64)(Ybx entry ev 72)(Ybx entry ev 192)Call)as(_&_&_&Other).
intros addr Away;apply Other;apply Away;cbn[Ykg List.In];auto 8.
Qed.
End QbEE.
Module QbEF.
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
Import Qby QQ ProtectedGlobal.
Import Qam Qfx Qgu Qfa.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import QbED QbEE QsU QC7 QvD QaB QrX.
Definition YLr:=match snd(fst YxW)with Seq _ tail=>tail|_=>panLang.Skip end.
Example reject_refund_shape:YTn=Seq(Ywf 64 "gas")(Seq(Ywf 72 "reservoir")(Seq YqQ YLr)).
Proof. reflexivity. Qed.
Example reject_push_effect:Yeo(effect_function YcN 2)YLr=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfRL {F}(s t:state 64 F)ev rec rv bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YTn,s)=(Some(panSem.Return rv),t) ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run;rewrite reject_refund_shape in Run.
destruct(YaG(Ywf 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaG(Ywf 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaG YqQ _ _ _ _ eq_refl End)as(w&Cond&Push).
pose proof(YfRJ s u ev rec(YfP(strlit "ev")64)(Op Add[Ybc(strlit "ev")64;Var Local(strlit "gas")])bs pl rows n bo arr tx log builder msg fence first eq_refl Fr I A)as Iu.
pose proof(YfRJ u v ev rec(YfP(strlit "ev")72)(Op Add[Ybc(strlit "ev")72;Var Local(strlit "reservoir")])bs pl rows n bo arr tx log builder msg fence first eq_refl Fr Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(YfRK v w ev rec bs pl rows n bo arr tx log builder msg fence first Mv Fr Iv Cond)as Iw.
exact(Ysa YLr w t ev rec 2 _ bs pl rows n bo arr tx log builder msg fence first reject_push_effect(YI _ _ _ _ Cond Mv)Fr Iw Push Logic.I).
Qed.
End QbEF.
Module QbEG.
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
Import Qby QQ ProtectedGlobal.
Import Qbk Qac.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import Q7k QrX QbEC QbEF Qbk Qlk.
Theorem YfRM {F}(s t:state 64 F)ev rec flag bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->flag=ValWord(n2w 0) /\YeN t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run Reject;pose proof(proj1 I)as(Ev&Cur& (empty&Empty) &Placed).
destruct(YfRH s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero&u&last&At&Branch&End&Gl&Mem).
split;[exact Zero|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YeN u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(YfRI s u ev rec bs pl rows n bo arr tx log builder msg fence first Fr Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbk.reached_byte_order _ _ _ _ At)| |exact I].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykg List.In]in*;tauto. }
exact(YkO last t ev rec bs pl rows n bo arr tx log builder msg fence first End(YfRL u last ev rec flag bs pl rows n bo arr tx log builder msg fence first Mu Fr Iu Branch)).
Qed.
End QbEG.
Module QbEH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qcf Qa4 Qbc QaQ Qap QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ QbQ.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO QaO Qbe.
Import asm.
Import lemmas.
Import QaK Qbr Q7k QJn QvD Qa5z Qco ProtectedGlobal.
  Import Qs6 QdU.
Lemma YfRN {F}(s t:state 64 F)ev rec:YH ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,(forall i,List.In i Ykg ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->YjK s ev rec ->YjK t ev rec.
Proof.
intros Fr Gl Dom Byte Keep((V&C&B&Stack) &Ix).
assert(Cells:forall j,List.In j[8;16;232] ->Yl t ev j=Yl s ev j).
{ intros j J;unfold Yl;apply Keep;intros i I Eq;apply YdI in Eq;cbn[Ykg List.In]in*;change(dimword 64)with 18446744073709551616 in*;intuition lia. }
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;rewrite Gl,!Cells by(cbn;auto);exact Fields. }
apply(YjP s t ev);[now rewrite Gl| |exact Ix].
intros j J;unfold Yl;apply Keep;intros i I Eq;apply YdI in Eq;cbn[Ykg List.In]in I;unfold Yn8 in J;change(dimword 64)with 18446744073709551616 in*;intuition lia.
Qed.
Lemma YfRO {F}(s t:state 64 F)ev rec a e:YwN Ykg a e=true ->YH ev ->YjK s ev rec ->evaluate(panLang.Store a e,s)=(None,t) ->YjK t ev rec.
Proof.
intros Safe Fr Live Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| |]|]eqn:A,(eval s e)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YB8 _ _ _ s ev dst v Safe(proj1(proj1 Live))A V)as(i&scalar&In& -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YfRN s t ev rec Fr(proj2(Ybr _ _ _ _ Run))D B);[|exact Live].
intros addr Away;apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run)));exact(Away i In).
Qed.
Lemma YfRP {F}(s t:state 64 F)ev rec:mapped s ->YH ev ->YjK s ev rec ->evaluate(YqQ,s)=(None,t) ->YjK t ev rec.
Proof.
intros M Fr Live Run;pose proof(proj1(proj1 Live))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbU k _(YbM k 3) (YqQ)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(YfRN s t ev rec Fr Gl D B);[|exact Live].
rewrite evaluate_eqn in Run;cbn[YqQ evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YYa s t _ _(panLang.Const(n2w 183600)) (n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycr s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(YayZ entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybx entry ev 64)(Ybx entry ev 72)(Ybx entry ev 192)Call)as(_&_&_&Other).
intros addr Away;apply Other;apply Away;cbn[Ykg List.In];auto 8.
Qed.
End QbEH.
Module QbEI.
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
Import Qby QQ ProtectedGlobal.
Import Qam Qbk Qac.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import Q7k QsU QC7 QvD QaB QbEH QbEF QbEC Qbk Qlk Qs6 QIo.
Lemma YfRQ {F}(s t:state 64 F)ev rec rv:mapped s ->YH ev ->YjK s ev rec ->evaluate(YTn,s)=(Some(panSem.Return rv),t) ->YjK t ev rec.
Proof.
intros M Fr I Run;rewrite reject_refund_shape in Run.
destruct(YaG(Ywf 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaG(Ywf 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaG YqQ _ _ _ _ eq_refl End)as(w&Cond&Push).
pose proof(YfRO s u ev rec(YfP(strlit "ev")64)(Op Add[Ybc(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr I A)as Iu.
pose proof(YfRO u v ev rec(YfP(strlit "ev")72)(Op Add[Ybc(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(YfRP v w ev rec Mv Fr Iv Cond)as Iw.
exact(Ytd YLr w t ev rec 2 _ reject_push_effect(YI _ _ _ _ Cond Mv)Fr Iw Push Logic.I).
Qed.
Theorem YfRR {F}(s t:state 64 F)ev rec flag:mapped s ->YH ev ->YjK s ev rec ->evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->flag=ValWord(n2w 0) /\YjK t ev rec.
Proof.
intros M Fr I Run Reject;pose proof(proj1 I)as(Ev&Cur& (empty&Empty) &Placed).
destruct(YfRH s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero&u&last&At&Branch&End&Gl&Mem).
split;[exact Zero|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YjK u ev rec).
{ apply(YfRN s u ev rec Fr Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbk.reached_byte_order _ _ _ _ At)| |exact I].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykg List.In]in*;tauto. }
exact(YQq last t ev rec End(YfRQ u last ev rec flag Mu Fr Iu Branch)).
Qed.
End QbEI.
Module QGj.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaM Qay QbM QQ QSF.
Open Scope N_scope.
Import finite_map.
Import QN QlI QJ Qa5.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Import QAQ Qji Qax Qab QU.
Definition after_started:prog 64:=Seq(If(Cmp Equal(Var Local(strlit "started")) (panLang.Const(n2w 0))) (panLang.Call(Some(None,None)) (strlit "pc_add") [panLang.Const(n2w 1)])panLang.Skip) (panLang.Return(panLang.Const(n2w 0))).
Lemma started_skip {F}(s t:state 64 F)ret:Ya s(strlit "started")(n2w 1) ->evaluate(after_started,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[after_started evaluate_body]in E.
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
unfold Ya in H;rewrite H in E.
change(word_cmp Equal(n2w 1)(n2w 0:word 64))with false in E.
cbn[ValWord]in E;change(bool_decide(n2w 0=n2w 0:>word 64))with true in E.
cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=? _)%N in E;congruence.
Qed.
Import QEt Qq8 QcA QjM Qaj Qac Qap QrX Qfx Qgu Qfa.
Example started_tail_checked:Yeo(effect_function YcN 1)after_started=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfRS {F} op(p:prog 64)(s t:state 64 F)ret: (op=244 \/op=250) ->fst(Yls p)=fst(Yls(YpE op)) ->prefix_target YgI[]p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls p))after_started) ->mapped s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists pre en mid flag,evaluate(Ydu p,s)=(None,pre) /\Yx pre=Yx en/\ reached p s(Yh guestFn_generic_call)en/\evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\ Ymc en/\(flag=ValWord(n2w 1) ->Yj t=Yj mid) /\ (forall ev rec bs pl rows n bo arr tx log builder msg fence first,YH ev ->YeN mid ev rec bs pl rows n bo arr tx log builder msg fence first ->YeN t ev rec bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros Kind Actual Cut M Run.
destruct(Yhh _ _ _ _ Cut _ _ _ _ _(reached_root p s)Run)as(site&last&Path&Site&_&Bind).
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs&b&ls&rt&flag&mid&fin&Args&Look&R&Body&Reach&Tail).
assert(Q:Ymc(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite<-(proj1 M),<-(YlT _ _ _ _ Site)).
rewrite Actual in Args;pose proof(YdEI op site vs b ls rt Kind Args Installed)as T;destruct T as(tr&addr&a&c&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(YlT _ _ _ _ Site),(proj1 M)in Fn;apply Yap8 in Fn;subst b.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
exists pre,(set_locals ls(dec_clock site)),mid,flag;split;[exact Exec|split;[exact Data|split;[exact R|split;[exact Body|split;[exact Q|]]]]].
assert(End:Yj t=Yj fin).
{ destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs' &b' &ls' &rt' &val&z&u&A&L&B&T&E).
rewrite Args in A;injection A as<-;rewrite Look in L;injection L as<- <- <-;rewrite Body in B;injection B as<- <-;rewrite Tail in T;injection T as<-;rewrite Exit,E;reflexivity. }
split.
2:{ intros ev rec bs pl rows n bo arr tx log builder msg fence first Fr Im.
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in*.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
apply(YkO fin t ev rec bs pl rows n bo arr tx log builder msg fence first End).
exact(Ysa after_started post fin ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first started_tail_checked Mp Fr(YkO mid post ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Im)Tail Logic.I). }
intros ->;assert(Same:fin=empty_locals(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals site)mid))).
{ apply(started_skip _ _ ret);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]. }
rewrite End,Same;reflexivity.
Qed.
End QGj.
Module QSe.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ.
Open Scope N_scope.
Import QaM Qbl.
Local Opaque evaluate.
  Theorem YDG {F} mark p target:prefix_target mark[]p=Some target ->forall root(start s t:state 64 F)tag err,reached root start p s ->evaluate(p,s)=(Some(Exception tag err),t) ->evaluate(before_mark mark p,s)=(Some(Exception tag err),t) \/exists u last,caller_path mark target u p s/\reached root start target u/\ evaluate(target,u)=(Some(Exception tag err),last).
Proof.
induction p;intros Q root start st t tag err Reach E;cbn[prefix_target]in Q;match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;try solve[injection Q as<-;right;exists st,t;split;[apply at_mark;exact Mark|auto]];try discriminate Q.
- cbn[before_mark];rewrite Mark,evaluate_eqn;rewrite evaluate_eqn in E;cbn[evaluate_body]in E|-*.
destruct(eval st e)as[val|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate E].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
pose proof(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))as R.
destruct(IHp Q _ _ _ _ _ _ R Tail)as[Early|(u&last&Path&T&Run)].
+left;unfold set_var,upd_locals in Early;rewrite Early;reflexivity.
+right;exists u,last;split;[eapply after_dec;eassumption|auto].
- destruct(_&&_)%bool in Q;[|discriminate Q].
cbn[before_mark];rewrite Mark,evaluate_eqn;rewrite evaluate_eqn in E;cbn[evaluate_body]in E|-*.
rewrite fix_clock_evaluate in E|-*.
destruct(evaluate(p1,st))as[[r|]z]eqn:A;[left;exact E|].
pose proof(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ A))as R.
destruct(IHp2 Q _ _ _ _ _ _ R E)as[Early|(u&last&Path&T&Run)].
+left;exact Early.
+right;exists u,last;split;[eapply Yxi;eassumption|auto].
- cbn[before_mark];rewrite Mark,evaluate_eqn;rewrite evaluate_eqn in E;cbn[evaluate_body]in E|-*.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock st=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E|-*.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
2:{ left;exact E. }
destruct(_&&_)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
destruct(IHp Q _ _ _ _ _ _ R Tail)as[Early|(u&last&Path&Target&Run)].
+left;rewrite Early;reflexivity.
+right;exists u,last;split;[eapply after_bind;eassumption|auto].
Qed.
End QSe.
Module QbEJ.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaM Qay QbM QQ QSF.
Open Scope N_scope.
Import finite_map.
Import QN QlI QJ Qa5.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Import QAQ Qji Qax Qab QU QGj QEt Qq8 QcA QjM Qaj Qac Qap.
  Theorem YfRT {F} op(p:prog 64)(s t:state 64 F)ret: (op=244 \/op=250) ->fst(Yls p)=fst(Yls(YpE op)) ->prefix_target YgI[]p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls p))after_started) ->mapped s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists pre en mid flag post fin,evaluate(Ydu p,s)=(None,pre) /\Yx pre=Yx en/\ reached p s(Yh guestFn_generic_call)en/\evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\ Ymc en/\(flag=ValWord(n2w 1) ->Yj t=Yj mid) /\ Yj post=Yj mid/\mapped post/\evaluate(after_started,post)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros Kind Actual Cut M Run.
destruct(Yhh _ _ _ _ Cut _ _ _ _ _(reached_root p s)Run)as(site&last&Path&Site&_&Bind).
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs&b&ls&rt&flag&mid&fin&Args&Look&R&Body&Reach&Tail).
assert(Q:Ymc(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite<-(proj1 M),<-(YlT _ _ _ _ Site)).
rewrite Actual in Args;pose proof(YdEI op site vs b ls rt Kind Args Installed)as T;destruct T as(tr&addr&a&c&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(YlT _ _ _ _ Site),(proj1 M)in Fn;apply Yap8 in Fn;subst b.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
assert(End:Yj t=Yj fin).
{ destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs' &b' &ls' &rt' &val&z&u&A&L&B&T&E).
rewrite Args in A;injection A as<-;rewrite Look in L;injection L as<- <- <-;rewrite Body in B;injection B as<- <-;rewrite Tail in T;injection T as<-;rewrite Exit,E;reflexivity. }
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in*.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
exists pre,(set_locals ls(dec_clock site)),mid,flag,post,fin.
split;[exact Exec|split;[exact Data|split;[exact R|split;[exact Body|split;[exact Q|split]]]]].
- intros ->;assert(Same:fin=empty_locals(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals site)mid))).
{ apply(started_skip _ _ ret);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]. }
rewrite End,Same;reflexivity.
- split;[reflexivity|split;[exact Mp|split;[exact Tail|exact End]]].
Qed.
Import Qf2 QSe.
Local Opaque evaluate source_work Yi Yh.
Local Example tail_quiet_c:evm_free YeU after_started=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem YfRU {F} op(p:prog 64)(s t:state 64 F)err: (op=244 \/op=250) ->fst(Yls p)=fst(Yls(YpE op)) ->prefix_target YgI[]p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls p))after_started) ->mapped s ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->evaluate(Ydu p,s)=(Some(Exception(strlit "EvmErr")err),t) \/exists pre en mid,evaluate(Ydu p,s)=(None,pre) /\Yx pre=Yx en/\ reached p s(Yh guestFn_generic_call)en/\ Ymc en/\ evaluate(Yh guestFn_generic_call,en)=(Some(Exception(strlit "EvmErr")err),mid) /\ Yj t=Yj mid.
Proof.
intros Kind Actual Cut M Run.
destruct(YDG _ _ _ Cut _ _ _ _ _ _(reached_root _ s)Run)as[Early|(site&last&Path&Site&Bind)];[left;exact Early|right].
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Bind].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate Bind].
destruct(clock site=?0)eqn:Tick;[discriminate Bind|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Bind.
assert(Q:Ymc(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite<-(proj1 M),<-(YlT _ _ _ _ Site)).
rewrite Actual in Args;pose proof(YdEI op site vs b ls rt Kind Args Installed)as T;destruct T as(tr&addr&a&c&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(YlT _ _ _ _ Site),(proj1 M)in Fn;apply Yap8 in Fn;subst b.
assert(Entry:QJ.entry_call site(strlit "generic_call")(fst(Yls p))(Yh guestFn_generic_call)ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ _ _ _ _ Entry))as At.
destruct(evaluate(Yh guestFn_generic_call,_))as[[r|]mid]eqn:Body;[destruct r|];try discriminate Bind.
- destruct(_&&_)%bool;[|discriminate Bind].
destruct(evaluate(after_started,_))as[r fin]eqn:Tail;injection Bind as ->_.
exfalso;refine(YjH(after_started,_)_ tail_quiet_c _ _ Tail err eq_refl).
exact(proj1(YI _ _ _ _ Body(path_mapped _ _ _ _ M At))).
- injection Bind as -> -> <-.
exists pre,(set_locals ls(dec_clock site)),mid;exact(conj Exec(conj Data(conj At(conj Q(conj Body Exit))))).
Qed.
End QbEJ.
Module QbEK.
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
Import QT QN Qam.
Open Scope N_scope.
Import QU Qap Qa2 Qpy Qly Qa7 QaZ QpT QsU Qm9 QJ QC7 Qab Qlk Qf2 Ql4.
Local Opaque evaluate Yi.
Lemma YH2 {F} p q(s t:state 64 F)err:code s=Yi ->evm_free YeU p=true ->evaluate(Seq p q,s)=(Some(Exception evm_tag err),t) ->exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(Some(Exception evm_tag err),t).
Proof.
intros C Free E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:A.
- injection E as -> <-;exfalso;exact(YjH(p,s)C Free _ _ A err eq_refl).
- exists u;auto.
Qed.
Local Example clear_quiet:evm_free YeU YE0=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfRV {F}(s t:state 64 F)ev empty err:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybn,s)=(Some(Exception evm_tag err),t) ->exists u last branch,(branch=YTn \/branch=snd YxW) /\ reached Ybn s branch u/\ evaluate(branch,u)=(Some(Exception evm_tag err),last) /\Yj t=Yj last/\globals u=globals s/\ (forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros Code Ev Empty Run.
pose proof(reached_root Ybn s)as Root;rewrite begin_generic_shape in Run;change(reached Ybn s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YE0(Dec(strlit "msg")One(Ybc(strlit "ev")112)Yap2)))s)in Root.
destruct(Yd6l true _ _ _ _ _ _ err Run)as(e&z&Read&Next&End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YH2 YE0 _ x z err Code clear_quiet Next)as(y&Clear&Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcNm x y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(Yd6l true _ _ _ _ _ _ err Body)as(v&last&V&Tail&End2).
destruct(Qly.YTk _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ybc(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YVy(snd YxW),u)=(Some(Exception evm_tag err),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YVy,u))as[[r|]mid]eqn:Guard.
2:{ destruct(YapU _ _ Guard)as(-> &_).
exists u,last,(snd YxW);split;[now right|split].
- exact(reached_child _ _ _ _ _ _ D(seq_right_run _ _ _ _ Guard)).
- split;[exact Tail|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]]. }
injection Tail as -> ->.
unfold YVy in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u(fst(fst YxW)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate Guard].
exists u,last,YTn;split;[now left|split].
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run(fst(fst YxW))YTn panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]].
Qed.
End QbEK.
Module QbEL.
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
Import QT QN.
Open Scope N_scope.
Import QZ Qap Qa2 Qpy Qa7 QJ QaM Qlt.
Import alignment.
Import Qaa QJ.
Import SourceSemantics Parameters.
Import Qqz.
Import MessageFields QSx QaG Qct.
Local Opaque evaluate Yi.
Import Qs6 QdU.
Lemma YfRW {F}(s t:state 64 F)ev rec gas bank val:code s=Yi ->YH ev ->YjK s ev rec ->YapJ s gas bank ->evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return val),t) -> (exists m,val=ValWord m) /\ YjK t ev rec.
Proof.
intros C Fr((Ev&Cur& (empty&Empty) &Stack) &Ix)Args Run.
pose proof Stack as(base&height&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Floor&Ord&Top).
destruct(YPx s t fp sp val C Sp Fp Ord Run)as(m&V&Low&High&Globals).
destruct(YTT s t fp sp gas bank val C Sp Fp Ord Args Run)as(region&Above&End&Keep).
assert(Key:forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Globals,FLOOKUP_UPDATE;match goal with|-context[if ?b then _ else _]=>destruct b eqn:E end;[congruence|reflexivity]. }
split;[now exists m|split].
- unfold Ya9,YF;rewrite Key by discriminate;split;[exact Ev|].
rewrite Key by discriminate;split;[exact Cur|split].
+exists empty;rewrite Key by discriminate;exact Empty.
+apply(YfA2 s t ev Stack).
*intros a(i&In& ->);apply Keep;right.
pose proof(proj1(proj2 Fr))as Fit;change(w2n ev+280<=2965299200)in Fit.
assert(i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*exists fp,m;split;[rewrite Key by discriminate;exact Fp|].
rewrite Globals,FLOOKUP_UPDATE;split;[reflexivity|lia].
- apply(YjP s t ev);[apply Key;discriminate| |exact Ix].
intros i I;unfold Yl;apply Keep;right.
pose proof(proj1(proj2 Fr))as Fit;change(w2n ev+280<=2965299200)in Fit.
unfold Yn8 in I;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbEL.
Module QbEM.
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
Import QT QN QaY.
Open Scope N_scope.
Import QU Qpy Qa7 QJ Qaj Qa2 QaM QzN Qtj Qm9 Qap Qab QB7 QJz Qf2 QMG Ql4 QbEK.
Local Opaque evaluate Yi.
Lemma YfRX {F}(s t:state 64 F)err:code s=Yi ->Ya s(strlit "kind")(n2w 1) ->evaluate(Yh guestFn_start_child,s)=(Some(Exception evm_tag err),t) ->Yx t=Yx s.
Proof.
intros C Kind Run;rewrite start_child_exn_shape in Run.
destruct(Yd6l true _ _ _ _ _ _ err Run)as(v&u& [= <-] &B& ->).
lazymatch type of B with evaluate(?q,_) =_=>change(evaluate(q,YhZ s)=(Some(Exception evm_tag err),u))in B end.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate,(proj1(YapX s Kind))in B.
destruct(YMz _ _ _ _ _ B)as[(r&_&Guard)|(v&Guard&Rest)].
- destruct(YdIg _ _ _ _ _ _ Guard)as(M&G);exact(f_equal2 pair M G).
- exfalso;pose proof(evaluate_code_invariant _ _ _ _ Guard)as Cv.
change(code v=code s)in Cv;rewrite C in Cv.
destruct(YH2 panLang.Skip _ v u err Cv eq_refl Rest)as(w&Skip&Start).
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YH2 YdIf _ v u err Cv ltac:(vm_compute;reflexivity)Start)as(z&Open&After).
exact(YdAc z u err(eq_trans(evaluate_code_invariant _ _ _ _ Open)Cv)After).
Qed.
Lemma YfRY {F}(s t:state 64 F)m err:code s=Yi ->Ya s(strlit "cm")m ->evaluate(launch_tail,s)=(Some(Exception evm_tag err),t) ->Yx t=Yx s.
Proof.
intros C Cm E.
change(evaluate(Seq(discard "start_child" launch_args)(panLang.Return(panLang.Const(n2w 1))),s)=(Some(Exception evm_tag err),t))in E.
unfold discard in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in E.
cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,_))as[[r|]z]eqn:Body;[destruct r|];try discriminate E.
- destruct(negb _)in E;[discriminate E|];rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;discriminate E.
- injection E as -> -> <-.
cbn[launch_args launch_tail MessageFields.local_arg extra.OPT_MMAP eval]in A.
change(eval s(Var Local(strlit "cm")))with(FLOOKUP(locals s)(strlit "cm"))in A;rewrite Cm in A.
repeat lazymatch type of A with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)eqn:? in A;[|discriminate A]end.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One)) ["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(YdDu,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
injection A as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
exact(YfRX entry z err C eq_refl Body).
Qed.
End QbEM.
Module Qhb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ Qay Qao Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qkh.
Import QbS QEx Qkz QPT Qj5 Qbp QaP Qa3 QR7.
Import QT QN Qbc QaQ Qap QeG QaH QJ Qab.
Import Qby ProtectedGlobal.
Import QZ Qay Qao Qaj Qa7 QwK Qvj QdM Qbe QQ QBh Qbu.
Import Q4N QKN Qgp Qar FrameIterationWork QmM Qa2 Qc8.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma YfRZ {F}(s t:state 64 F)root stack ev rec tail l k:mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->YZ s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->YfEW s t k \/xinv ev rec tail l t.
Proof.
intros M N Live(hp&fp&sp& (Hp&_) &_&Hi&_)Run Work.
destruct(Ym9 s t k(proj1 M)Run Work)as[Finish|(pc&u&b&j&Pc&Fetch&Call&Grade&End&Cost)];[left;now left|].
destruct(YrB(w2n b))eqn:C;[|left;right;exists pc,b;auto].
set(en:=Ybp(YaZ s)pc)in*.
pose proof(YfA1 en u root stack ev rec tail l hp(w2n b)C Fetch M N Hp Hi Live Call)as Lu.
right;apply(YfR u t root stack ev rec tail l N(f_equal(@Yx _)End));[|exact Lu].
apply YCh;[exact(YI _ _ _ _ Call M)|exact(YI _ _ _ _ Run M)].
Qed.
Lemma Yhj {F}(s t:state 64 F)ev rec xs:memory t=memory s ->spill_chain s ev rec xs ->spill_chain t ev rec xs.
Proof.
intros Mem C;induction C as[ev rec R|ev rec parent prev kind msg tail K L C IH].
- apply spill_root;unfold Yl in*;rewrite Mem;exact R.
- apply(spill_child t ev rec parent prev kind msg tail K);[|exact IH].
unfold Yju,Yl in*;rewrite Mem;exact L.
Qed.
Import Qbp QQ Qay.
Import SourceSemantics.
  End Qhb.
Module QbEN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import QZ Qaa.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qkh.
Import QEx Qkz QPT Qj5 Qbp QaP Qa3 QR7.
Import QT QN Qbc QaQ Qap QeG QaH QJ Qab.
Import Qby ProtectedGlobal.
Import QZ Qaa Qa7 QwK Qvj Qbe.
Import Qgp FrameIterationWork Qa2.
Import Qs7 QfB QBh Qmi QZV Qbu.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Fixpoint parked_packets {F}(s:state 64 F)(tail:list(word 64*word 64)):Prop:=match tail with[]=>True|(p,r)::older=>(exists l,YEY s p r l/\Yl s p 88=panSem.Word l) /\Yf9G s p older/\parked_packets s older end.
Lemma YfRa {F}(s t:state 64 F)root stack p r older:nested_frames root stack((p,r)::older) ->YcG s p r ->YzI s older ->Yf9G s p older -> (forall a,w2n r+104<=w2n a ->memory t a=memory s a) ->Yf9G t p older.
Proof.
intros N Act Tl Sep High tab stride T136 T8 Sb q u b len In Rt a Cw.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
destruct(Ymh _ _ _ _ _ N q u In)as(Above&Fq).
pose proof Act as(tab0&k0&n0&o0&c0&z0&st0&P136&R0&O0&_&Rb&_).
pose proof O0 as(O1&O2&O3&O4&O5).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(E136:Yl t p 136=Yl s p 136)by(unfold Yl;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite E136,P136 in T136;injection T136 as<-.
assert(Hdr:forall i,i<88 ->Yl t tab0 i=Yl s tab0 i)by(intros i I;unfold Yl;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Hdr in T8 by lia.
pose proof(YfC s q u(Tl q u In))as(tab' &ok&on&oo&oc&size' &stride' &Q136&R' &Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fq as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall i,i<=136 ->Yl t tab' i=Yl s tab' i/\Yl t q i=Yl s q i).
{ intros i I;unfold Yl;split;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:YeY s q b len).
{ destruct Rt as(tb&k&n&o&c&R136&K32&N40&O48&C80&Cb&Low& -> &Len).
rewrite(proj2(KH 136 ltac:(lia)))in R136;rewrite Q136 in R136;injection R136 as<-.
rewrite(proj1(KH 32 ltac:(lia)))in K32;rewrite(proj1(KH 40 ltac:(lia)))in N40;rewrite(proj1(KH 48 ltac:(lia)))in O48;rewrite(proj1(KH 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(Yf91 s t tab0 stride a Hdr(Sep tab0 stride P136 T8 Sb q u b len In Rs a Cw)).
Qed.
Theorem YfRb {F}(s t:state 64 F)root stack ev rec tail:nested_frames root stack((ev,rec)::tail) ->YzI s tail ->parked_packets s tail -> (forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->parked_packets t tail.
Proof.
revert root stack ev rec;induction tail as[|(p,r)older IH];intros root stack ev rec N Tl Pk High;[exact I|].
inversion N as[|root' stack' parent prev tail' child rec' Old Frame Below Gap];subst.
destruct Pk as((l&Pl&L88) &Sep&Rest).
destruct(YaK _ _ _ Old)as((Fp&Gp&_) &_).
pose proof Fp as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Tl':YzI s older)by(intros q u In;exact(Tl q u(or_intror In))).
assert(Off:forall i,i<=232 ->w2n(p+n2w i)%w=w2n p+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall i,i<=232 ->memory t(p+n2w i)%w=memory s(p+n2w i)%w)by(intros i I;apply High;rewrite Off by lia;lia).
split;[|split].
- exists l;split;[intros b c Bb Cc;unfold Yl in Bb,Cc;rewrite Kp in Bb,Cc by lia;exact(Pl b c Bb Cc)|unfold Yl;rewrite Kp by lia;exact L88].
- apply(YfRa s t root stack' p r older Old(Tl p r(or_introl eq_refl))Tl' Sep).
intros a A;apply High;lia.
- apply(IH root stack' p r Old Tl' Rest);intros a A;apply High;lia.
Qed.
End QbEN.
Module QCW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap Qaa QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qaa Qay Qao.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qkh.
Import QEx Qkz QPT Qj5 QaP Qa3 QR7.
Import QT QN Qbc QaQ Qap QaG QeG QaH QJ Qab.
Import Qby ProtectedGlobal.
Import Qaa Qao Qa7 QwK.
Import Qbe.
Import FrameIterationWork.
Import Qhb QfB QBh Qbu QdM.
Import QbEN QKN QkN Qgp Qar QbJ Qa2 Qhh Qvj Qbp QQ Qay.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yv2 {F}(start s:state 64 F):=YWL start s/\ forall ev rec tail,YaC s ev rec tail ->(exists l,xinv ev rec tail l s) /\parked_packets s tail.
Lemma YfRc {F}(s t:state 64 F)root stack ev rec tail:nested_frames root stack((ev,rec)::tail) ->YzI s tail ->memory t=memory s ->parked_packets s tail ->parked_packets t tail.
Proof. intros N Tl Mem Pk;exact(YfRb s t root stack ev rec tail N Tl Pk(fun a _=>f_equal(fun m=>m a)Mem)). Qed.
Lemma YfRd {F}(s:state 64 F)tail:parked_packets s tail ->parked_packets(dec_clock s)tail.
Proof. induction tail as[|(p,r)older IH];[auto|intros(A&B&C);exact(conj A(conj B(IH C)))]. Qed.
Lemma YfRe {F}(start s:state 64 F):Yv2 start s ->Yv2 start(dec_clock s).
Proof.
intros(B&X);split;[exact(YfEg start s B)|].
intros ev rec tail(E&R&C);destruct(X ev rec tail(conj E(conj R(Yhj(dec_clock s)s ev rec _ eq_refl C))))as(Xl&Pk).
exact(conj Xl(YfRd s tail Pk)).
Qed.
Theorem YfRf {F}(start s t:state 64 F)k:mapped s ->Yv2 start s ->YZ s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k -> (YfEW s t k ->Yv2 start t) ->Yv2 start t.
Proof.
intros M(B&X)Arena Run Work Rest.
pose proof B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &Pk).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YfRZ s t root stack ev rec tail l k M Nest Xs Arena Run Work)as[Other|Xt];[exact(Rest Other)|].
destruct(YfEX s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next&Keep)];[exact(Rest Other)|].
destruct(YZa start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp&La).
pose proof Xs as(_& (_&Tl&_) &_).
assert(Pt:parked_packets t tail).
{ apply(YfRb s t root stack ev rec tail Nest Tl Pk).
intros a A;apply Keep;split;[right;exact A|].
intro E;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi;lia);lia. }
split.
- exact(YfEh start s t k M B Arena Run Work(fun O=>proj1(Rest O))).
- intros ev' rec' tail'(E&R&C).
pose proof(proj1 Next)as(Et&Ct&_).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(YmQ t ev rec _ Sp _ C)as Eq;injection Eq as<-.
exact(conj(ex_intro _ l Xt)Pt).
Qed.
Import Qb0.
  Theorem YfRg {F}(start s:state 64 F):Yoy s ->YWL start s -> (forall ev rec,YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->exists l,xinv ev rec[]l s) ->Yv2 start s.
Proof.
intros(p&r&E&R&Tag)B X;split;[exact B|].
intros ev rec tail(E' &R' &C).
rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(YmQ s p r _ C _(spill_root s p r Tag))as Eq;injection Eq as ->.
split;[exact(X p r E R)|exact I].
Qed.
End QCW.
Module QbEO.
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
Import QT QN.
Open Scope N_scope.
Import QQ QZ Qap Qa2 Qpy Qa7 QaZ QJ Qlk QaM Qaj QmC Qbr Qbb.
Import alignment.
Import QHM Qac QY Qar Qbv Qco Qjj Qah Qg5 QjY QbQ QG QbP QJ.
Import SourceSemantics Parameters.
Import Quk Qae.
Import Qa4 Qc8 Qqk Qlr Qct Qbh Qbk QBp QI3 QdJ Qj1 QIZ ProtectedGlobal Qat Qa9 QcU.
Lemma linked_header_below_scratch {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->forall off,off=168 \/off=176 ->w2n(load_table(memory s)ev off)+32<=scratchStart.
Proof.
intros(G& (h&Rows) &A&B).
destruct(YGI s bs pl rows n bo arr tx log builder msg fence first ev h a b G Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&_).
assert(Bound:forall r,YaT s hp r ->w2n(Yo r)+88<=w2n hp).
{ intros r((Base&Width&Wide&Rep) &_);exact(proj2(proj2(YcE s hp _ _ _ _ Rep Base Wide _ _(or_introl(conj eq_refl eq_refl))))). }
change(w2n hp<=scratchStart)in Limit;intros off[->| ->];[rewrite<-Pa;pose proof(Bound _ Ra)|rewrite<-Pb;pose proof(Bound _ Rb)];lia.
Qed.
Import QUA QiX Qq8 Qab Qaj Qads QF1 QeU Qb4n.
Theorem YfRh input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybn s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->Ykn ev rec tail ->Yff s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydk s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists en opened child,reached Ybn s(Yh guestFn_frame_open)en/\reached QG.entry_call start(Yh guestFn_frame_open)en/\evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\ FLOOKUP(globals opened)(strlit "ev")=Some(ValWord child) /\YH child/\w2n child+280<=w2n ev/\ YTv opened child 168 264/\YTv opened child 176 272/\(exists childrec,scratchStart<=w2n childrec/\w2n childrec+104<=w2n child/\Ya9 opened child childrec) /\(Yff opened bs pl rows n bo arr tx log builder rootmsg fence first/\Ydk opened bs pl rows n bo arr tx log builder rootmsg fence first child a b) /\ exists ready endcall rv,reached Ybn s Qhw.YnP ready/\Yj ready=Yj opened/\Qhw.Yiz ready(strlit "csnap"::Qhw.YfL) /\evaluate(Qhw.YnP,ready)=(Some(panSem.Return rv),endcall) /\Yx t=Yx endcall/\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off[144;152;216] ->addr<>(ev+n2w off)%w) ->memory ready addr=memory s addr) /\exists cm,Yl ready child 112=panSem.Word cm/\w2n child+280<=w2n cm/\w2n cm+176<=dimword 64/\(Ymc s ->YiP ready cm).
Proof.
intros D start Site Ev(hp&fp&sp& (Hp&Fp&Sp) &Order)Ar Geo Ix Group Run.
pose proof(linked_header_below_scratch s bs pl rows n bo arr tx log builder rootmsg fence first ev a b Group)as Tabs.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(Ye8 input ctxt s0 k _ _ _(strlit "evm_empty")D Site(or_introl eq_refl))as(empty&Empty).
destruct(YdDs s t ev rec tail empty(proj1 Ms)Ev Empty Ar Geo Run)as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S&Fp' &Low&High&G&Addr&Stor&Outer&Keep&Qmsg).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S;injection S as<-.
pose proof(reached_trans _ _ _ _ _ _ Site R)as At.
destruct(YdDx Ybn s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last).
pose proof(reached_trans _ _ _ _ _ _ Site LocalOpen)as Reach.
assert(Mem:memory en=memory site)by exact(f_equal fst Data).
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaH en hp fp msg)by(unfold YaH;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbD hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YJZ;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbD;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(A:load_table(memory en)msg 152=load_table(memory s)ev 168).
{ unfold load_table;rewrite Mem;unfold Yl in Addr;rewrite Addr;reflexivity. }
assert(B:load_table(memory en)msg 160=load_table(memory s)ev 176).
{ unfold load_table;rewrite Mem;unfold Yl in Stor;rewrite Stor;reflexivity. }
pose proof Order as(_&Limit&Floor&_).
assert(Dom:memaddrs en=memaddrs s)by(rewrite(YbH _ _ _ _ Reach),(YbH _ _ _ _ Site);reflexivity).
assert(Endian:be en=be s)by(rewrite(reached_byte_order _ _ _ _ Reach),(reached_byte_order _ _ _ _ Site);reflexivity).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Map Reach)as Me.
pose proof(YH7 en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(exact(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D Reach(or_introl eq_refl))).
assert(Cont:Yrz en)by(exact(Ye8 input ctxt s0 k _ _ en(strlit "cur_cont")D Reach ltac:(cbn;auto))).
destruct(YXu en opened ev(n2w 1)msg hp fp msg frame Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Hend&Old&_).
assert(Before:w2n msg<=w2n ev).
{ destruct Ar as(f&top&_&T&_&Cl);rewrite Sp in T;injection T as<-;destruct Geo as(_&Gap&_);lia. }
destruct(Y7E en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before(proj1 Geo)Open)as(child& -> &Fr&End&SeparatedRanges).
destruct(Yd0A input ctxt s0 k en opened msg(n2w 1) (ValWord child)hp fp msg D Reach K M ltac:(unfold YaH;rewrite Gen,!FLOOKUP_UPDATE;auto)Ord(N.le_refl _)Room CodeRoom ltac:(intros i[->| ->];[rewrite A;apply Tabs;auto|rewrite B;apply Tabs;auto])Open)as(child2& [= <-] &Active& (H1&H2) &S1&S2).
destruct(YVJ en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom(Ybx en msg 40) (Ybx en msg 48)Open)as(other&Far& [= <-] &_&_&Ptr&_).
exists en,opened,child;split;[exact LocalOpen|];split;[exact Reach|split;[exact Open|split;[exact Active|split;[exact Fr|split]]]].
- lia.
- split;[exact S1|split;[exact S2|split]].
{ pose proof(YIz en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YV4 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&Stack&_).
exists cr;split;[exact Bottom|split;[exact Gap|split;[exact Act|split;[exact Cur|split;[exact(Yuv _ _ _ _(strlit "evm_empty")Em Open)|exact Stack]]]]]. }
split.
2:{ exists ready,endcall,rv;split;[exact After|split;[exact AF|split;[exact Scalars|split;[exact Resumed|split;[exact(eq_trans(f_equal(@Yx _)Outer)Last)|]]]]].
split.
2:{ exists msg;split;[change(Yl(Yj ready)child 112=panSem.Word msg);rewrite AF;exact Ptr|split;[exact End|split;[exact Room|]]].
intro Q;change(YiP(Yj ready)msg);rewrite AF;change(YiP opened msg).
apply(YdDf site opened msg(w2n msg)Room(N.le_refl _));[rewrite(proj1(evaluate_invariants _ _ _ _ Open)),(YbH _ _ _ _ LocalOpen),(YbH _ _ _ _ R);reflexivity|intros x Hi;rewrite(Far Em x Hi),Mem;reflexivity|exact(Qmsg Q)]. }
intros addr H Away;pose proof(f_equal(@Yx _)AF)as Frozen;change(Yx ready=Yx opened)in Frozen;rewrite(f_equal fst Frozen:memory ready=memory opened),(Far Em addr ltac:(lia)),Mem;apply Keep;auto. }
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts"] ->FLOOKUP(globals opened)key=FLOOKUP(globals s)key).
{ intros key In;assert(Full:List.In key(map strlit["bs";"ts";"heap_ptr"]))by(destruct In as[<-|[<-|[]]];cbn;auto);pose proof((proj1(forallb_forall _ _))opening_group_keys key Full)as Checked;apply andb_true_iff in Checked as(_&Bound);rewrite(YbU key _(YbM key 10)_ Bound en opened _(proj1 Me)Open),Gen;destruct In as[<-|[<-|[]]];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(evaluate_invariants _ _ _ _ Open)as(Do&_&By&_).
split.
{ apply(YerC s opened bs pl rows n bo arr tx log builder rootmsg fence first hp Hp Hend Ix);try congruence.
- intros key[<-|[<-|[<-|[]]]];[exact(eq_trans Hend(eq_sym Hp))|apply Keys;now left|apply Keys;right;now left].
- intros addr Small;rewrite Old,Mem;[apply Keep;left;lia|change(w2n hp<=scratchStart)in Limit;lia]. }
apply(YdDc s opened bs pl rows n bo arr tx log builder rootmsg fence first ev child a b Group Fr);[intros h H;unfold Yn in H;rewrite Hp in H;injection H as<-;exact Hend|apply Keys;cbn;auto|apply Keys;cbn;auto|congruence|congruence| |congruence|congruence].
intros addr Small;rewrite Old,Mem;[apply Keep;left;lia|exact Small].
Qed.
End QbEO.
Module QbEP.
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
Import QbBM Qil QjF QG Qaf QJ SiteTracker Qag Qr8 QQ QT Qap.
Import Qab Qil Qdc QbBl QU.
Import QbBn QbBm QfB Q4N QwM QQ QbAq QCn QaQ Qaa Qae Qad Qap QaG QG Qag Qaf Qac Qqp Qfd Qav QT Qr8 Qcu.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma YfRi {F}(s t:state 64 F)ev rec entry cursor rv a:YcG s ev rec ->mapped s ->YH ev ->Yn s cursor ->w2n cursor<=w2n Yy ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->w2n ev+280<=w2n a ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh&Cl)M Fr Hp Lim E Log Hi Run.
set(P:=fun x=>x=(ev+n2w 88)%w \/x=a).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall x,P x ->w2n x+8<=w2n cursor \/scratchStart<=w2n x)by(intros x[->| ->];right;[rewrite Off by lia|];lia).
assert(OwnP:YjJ s ev P).
{ destruct Own as(l&data&count&c&L88&Words&Sl&Lp&Pos&Fit&Span&Disj).
exists l,data,count,c;repeat(split;[assumption|]).
intros x[->| ->]W;[exact(Disj _(or_introl eq_refl)W)|].
destruct W as[(j&J&E2)|(Lo&Hi2)];[|lia].
apply(f_equal(@w2n 64))in E2;destruct J as[<-|[<-|[<-|[]]]];rewrite Yq in E2 by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Yf8b s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity)OwnP E Log Run)as(_&Keep).
exact(Keep a(or_intror eq_refl)).
Qed.
  Theorem YfRj input ctxt s0 k en t ev rec hp rv a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)en ->YH ev ->YF en ev ->Yn en hp ->w2n hp<=w2n Yy ->YcG en ev rec ->(forall a,YeP en ev a ->scratchStart<=w2n a) ->w2n ev+280<=w2n a ->evaluate(Yh guestFn_emit_transfer_log,en)=(Some(panSem.Return rv),t) ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr Ha Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lo:scratchStart<=w2n a)by lia.
destruct(YfEQ en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- rewrite(f_equal fst Same:memory t=memory en);reflexivity.
- pose proof(YN _ _(proj1 Me)_ _ At)as Cx.
destruct(ProofBatch0082.QbBn.heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached(Yh guestFn_emit_transfer_log)en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaR _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(Yom _ en(w2n hp)(proj1 Me)NoReset YfEO Table Marks Pure(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))ProofBatch0082.QbBn.log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ProofBatch0082.QbBn.ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Px:YcG x ev rec).
{ apply(YoF en x ev rec Pk(YCh en x Me Mx)).
- intros low(h0&H0&L0&U0);exists h;split;[exact Ptr|];unfold Yn in H;rewrite H in H0;injection H0 as<-;lia.
- intros c A;exact(YfEP input ctxt s0 k en x ProofBatch0082.QbBn.log_site ProofBatch0082.QbBn.log_args c D(proj1 M)Enter(Scr c A)At(conj eq_refl eq_refl)). }
destruct(YdG x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0082.QbBn.append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(YdG x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0082.QbBn.append_decl eq_refl eq_refl)as(entry&_&_&Log).
rewrite(f_equal fst Same:memory t=memory z).
rewrite(YfRi(set_locals ls(dec_clock x))z ev rec entry h v a Px Mx Fr Ptr(proj2 Bound)Name Log Ha Ex).
exact(YfEP input ctxt s0 k en x ProofBatch0082.QbBn.log_site ProofBatch0082.QbBn.log_args _ D(proj1 M)Enter Lo At(conj eq_refl eq_refl)).
Qed.
End QbEP.
Module Q0S.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAP QdI QbBJ QiK Qil Qap Qaci QZJ Qbf QaV QJ Qaq Qaf QG QN QT Qav.
Open Scope N_scope.
Local Opaque evaluate.
Import QjF QaU QcK.
Local Definition YfRk(p:prog 64):bool:=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "emit_transfer_log")|_=>false end.
Local Example emitter_prefix_checked:forallb(YaD YfRk ProofBatch0082.QjF.YfBK)(functions guestAst)=true/\ reached_prefix_check YfRk ProofBatch0082.QjF.YfBK(arithmetic_read_only prologue_reads)ProofBatch0082.QjF.YfBL prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YZn input ctxt initial k en s site a lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start prologue en ->lower<=clock(snd(evaluate(prologue,en))) -> (forall p u args body ls rt r z,reached prologue en p u ->YJ p(strlit "move_ether")args ->QJ.entry_call u(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,z) ->Yah r ->lower<=clock z ->memory z a=memory u a) ->reached prologue en site s ->(exists args,YJ site(strlit "emit_transfer_log")args) ->memory s a=memory en a.
Proof.
intros D start Root Time Transfer Visit Here.
assert(C0:code start=Yi).
{ change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D). }
pose proof(YN _ _ C0 _ _ Root)as C.
assert(Mark:YfRk site=true).
{ destruct Here as(args&H);destruct site;cbn in H|-*;try contradiction;destruct H as[->_];reflexivity. }
pose proof(emitter_prefix_checked)as(Closed&Prefix).
refine(reached_prefix_sound YfRk ProofBatch0082.QjF.YfBK(arithmetic_read_only prologue_reads)ProofBatch0082.QjF.YfBL prologue en(YnW a(memory en a))(YyH a(memory en a))_ _ Closed prologue Prefix en site s C(reached_root _ _)eq_refl Visit Mark).
- intros p Pure u outcome t At Prior Run Flow.
apply(YyH _ _ u t);[|exact Prior].
exact(YdJ prologue_reads YbNM p Pure u t outcome(YN _ _ C _ _ At)Run).
- intros p f args Summary Called u body ls rt outcome t At Prior Enter Run Flow.
unfold ProofBatch0082.QjF.YfBL in Summary;apply orb_true_iff in Summary as[Pure|Move].
+pose proof Enter as(vs&Operands&Lookup&Tick).
pose proof(YN _ _ C _ _ At)as Cu;rewrite Cu in Lookup.
apply(YyH _ _ u t);[|exact Prior].
exact(YbNM f Pure vs body ls rt Lookup(set_locals ls(dec_clock u))t outcome Cu Run).
+apply bool_decide_spec in Move;subst f;unfold YnW in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Called Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Cut;rewrite Run in Cut;cbn[snd]in Cut.
exact(eq_trans(Transfer p u args body ls rt outcome t At Called Enter Run Flow ltac:(lia))Prior).
Qed.
End Q0S.
Module QbEQ.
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
Import QbBH QbBM Qil QjF QdI QG Qaf QJ SiteTracker Qj9 Qag QY QQ QT Qap.
Import Qaj Qab Qil QbBk Qdc QaS QbBn QfB Q4N QwM QXv QbBq QVF QbCE QZ QJ QY Qag Qj9 QdI QjF Qac Qaf Qf2 QbCH QaG QG QlX Qca QaV QQ Qaa QbCI Qey QbEP QbBH QbP Quw QbCJ QPQ Qae Qad.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfRl {F}(p:state 64 F)ev rec bs tx msg fence first frames(x:state 64 F):=YfHD p ev rec x/\YFL x bs tx msg fence first frames.
Lemma YfRm {F}(x y:state 64 F)bs tx msg fence first frames:Yx y=Yx x ->mapped x ->mapped y ->be y=be x ->YFL x bs tx msg fence first frames ->YFL y bs tx msg fence first frames.
Proof.
intros E Mx My B(C&Full).
pose proof(f_equal fst E:memory y=memory x)as Mem;pose proof(f_equal snd E:globals y=globals x)as Gl.
split.
- apply(YfHL x y bs tx msg fence first frames C Full(YCh x y Mx My)B); [intros k _;rewrite Gl;reflexivity|intros a _;rewrite Mem;reflexivity|intros p r _ a _;rewrite Mem;reflexivity].
- intros p r I;exact(proj1(YfHG x y p r E Mx My(Full p r I))).
Qed.
  Theorem YfRn input ctxt s0 k p z rr ev rec bs tx msg fence first frames:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start prologue p ->YF p ev ->YH ev ->YcG p ev rec -> (forall a,YeP p ev a ->scratchStart<=w2n a) -> (forall a,YeP p ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) -> (forall a,YeP p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->YxS p a) ->YFL p bs tx msg fence first frames -> (forall q r,List.In(q,r)frames ->YH q/\w2n ev+280<=w2n r+104) -> (forall site f u args body ls rt r t,(f=strlit "move_ether" \/f=strlit "run_precompile") ->reached prologue p site u ->YJ site f args ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Yah r ->YFL u bs tx msg fence first frames ->YFL t bs tx msg fence first frames) -> (forall site u args body ls rt,reached prologue p site u ->YJ site(strlit "emit_transfer_log")args ->QJ.entry_call u(strlit "emit_transfer_log")args body ls rt ->YiN(set_locals ls(dec_clock u))(strlit "vm_system_address") /\YfAx(set_locals ls(dec_clock u))) ->evaluate(prologue,p)=(rr,z) ->Yah rr ->YfRl p ev rec bs tx msg fence first frames z.
Proof.
intros D start M Root Act Fr Pk0 Scr Out Move C0 Frs Mut EmitF Run Flow.
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
set(L:=fun x:state 64 HostMemory.HostMemory=>forall y,Yx y=Yx x ->mapped y ->be y=be p ->YfRl p ev rec bs tx msg fence first frames y).
pose proof(YI _ _ _ _ Run Mp)as Mz.
assert(Bz:be z=be p)by exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))).
enough(Lz:L z)by exact(Lz z eq_refl Mz Bz).
apply(YfEo p z L 0 rr Cp Run Flow(N.le_0_l _)).
- intros u t E Lu y Ey My By;exact(Lu y(eq_trans Ey E)My By).
- intros y E My By;split.
+apply(YfHE p p y ev rec E Mp My);split;[exact Pk0|split;[auto|split;[reflexivity|split;reflexivity]]].
+exact(YfRm p y bs tx msg fence first frames E Mp My By C0).
- intros site f args u body ls rt r t Wr Here At Enter Ex Fl _ Pu y E My By.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Ru.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(YN _ _ Cp _ _ At)as Cu.
assert(Bu:be u=be p)by exact(reached_byte_order _ _ _ _ At).
destruct(Pu u eq_refl Mu Bu)as(Qu&Cq).
set(en:=set_locals ls(dec_clock u))in*.
assert(Child:child_run site u body en).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->]; [exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_child _ _ _ _ _ _ Ru Child)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(YI _ _ _ _ Ex Men)as Mt.
assert(Bt:be t=be u)by exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ex)))).
assert(Bty:be y=be t)by(rewrite By,Bt,Bu;reflexivity).
pose proof(eq_trans(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At))Act)as EvU.
assert(Mono:forall low,YaJ low(globals u) ->YaJ low(globals t))by(intros low Lw;exact(Y1W u t f args body ls rt r low Cu(Y5T f Wr)Enter Lw Ex Fl)).
pose proof Qu as(Pk&Ow&K8&K232&K88).
assert(Sub:forall a,YeP u ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->YeP p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w)by(intros a[O|R];[left;exact(Ow a O)|right;exact R]).
assert(Cen:YFL en bs tx msg fence first frames)by exact(YfRm u en bs tx msg fence first frames eq_refl Mu Men eq_refl Cq).
enough(Qt:YfRl p ev rec bs tx msg fence first frames t).
{ destruct Qt as(Qt&Ct);split;[exact(YfHE p t y ev rec E Mt My Qt)|exact(YfRm t y bs tx msg fence first frames E Mt My Bty Ct)]. }
destruct(Y5T f Wr)as[->|[->| ->]].
+split;[|exact(Mut site _ u args body ls rt r t(or_introl eq_refl)At Here Enter Ex Fl Cq)].
apply(q_step p u t ev rec Qu Mu Mt Mono).
intros a A;exact(Move a(Sub a A)site u args body ls rt At Here Enter r t Ex Fl).
+split;[|exact(Mut site _ u args body ls rt r t(or_intror eq_refl)At Here Enter Ex Fl Cq)].
apply(q_step p u t ev rec Qu Mu Mt Mono).
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1 ProofBatch0082.QbCI.writer_bodies)in Eb;subst body.
intros a A;assert(High:scratchStart<=w2n a)by(destruct(Sub a A)as[B|[->| ->]];[exact(Scr a B)|rewrite Off by lia;lia|rewrite Off by lia;lia]).
pose proof(@QlX.Y5R HostMemory.HostMemory a High)as Ma.
destruct A as[O|[->| ->]].
*destruct(Out a(Ow a O))as[->|[->|Outside]].
-- exact(YfH0 input ctxt s0 k site u args ls rt ev 88 r t D Ru Here Enter EvU Fr(or_introl eq_refl)Ex Fl).
-- exact(YfH0 input ctxt s0 k site u args ls rt ev 136 r t D Ru Here Enter EvU Fr(or_intror eq_refl)Ex Fl).
-- exact(YfGc input ctxt s0 k site u args ls rt ev a r t D Ru Here Enter EvU Fr(Scr a(Ow a O))(or_introl Outside)Ma Ex Fl).
*refine(YfGc input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr _ _ Ma Ex Fl); [rewrite Off by lia;lia|right;exists 8;split;[right;left;reflexivity|reflexivity]].
*refine(YfGc input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr _ _ Ma Ex Fl); [rewrite Off by lia;lia|right;exists 232;split;[right;right;right;reflexivity|reflexivity]].
+destruct(EmitF site u args body ls rt At Here Enter)as(Sys&Layout).
pose proof(YsZ u _ args body ls rt Cu Enter(proj2(proj2 ProofBatch0082.QbCI.writer_bodies)))as Quiet.
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1(proj2 ProofBatch0082.QbCI.writer_bodies))in Eb;subst body.
destruct r as[res|];[|contradiction].
destruct res;cbn in Fl;try contradiction.
2:{ subst;exfalso;exact(YjH(_,en)(YN _ _(proj1 M)_ _ Ren)Quiet _ _ Ex _ eq_refl). }
assert(Hp:exists hp,Yn u hp/\w2n hp<=w2n Yy)by(destruct Pk as(tab&keys&nodes&ord&cap&size&stride&_&R&_);exact(ready_heap u _ _ _ _ _ _ _ R)).
destruct Hp as(hp&H&Hi).
assert(Pen:YcG en ev rec)by(apply(YoF u en ev rec Pk eq_refl);[intros low Lw;exact Lw|intros;reflexivity]).
assert(Sen:forall a,YeP en ev a ->scratchStart<=w2n a)by(intros a A;exact(Scr a(Ow a(YfHB u en ev rec a Pk ltac:(intros;reflexivity)A)))).
split.
*split;[|split;[|split;[|split]]].
-- exact(YfER input ctxt s0 k en t ev rec hp _ D M Ren Fr EvU H Hi Pen Sen Ex).
-- intros a A;apply Ow;apply(YfHC u t ev rec a Pk);[|exact A].
intros tab T b B;exact(YfEV input ctxt s0 k en t ev rec hp _ tab b D M Ren Fr EvU H Hi Pen Sen T B Ex).
-- rewrite(YfET input ctxt s0 k en t ev rec hp _ 8 D M Ren Fr EvU H Hi Pen Sen(or_introl eq_refl)Ex);exact K8.
-- rewrite(YfET input ctxt s0 k en t ev rec hp _ 232 D M Ren Fr EvU H Hi Pen Sen(or_intror(or_intror eq_refl))Ex);exact K232.
-- rewrite(YfET input ctxt s0 k en t ev rec hp _ 88 D M Ren Fr EvU H Hi Pen Sen(or_intror(or_introl eq_refl))Ex);exact K88.
*pose proof Cen as((owns&Rt&_) &_).
pose proof Rt as(h2&_&_&_&H2&Al2&Lim2&_).
apply(YfHR en t h2 _ bs tx msg fence first frames Men Sys H2 Al2 Lim2 Layout Ex Cen(fun q r I=>proj1(Frs q r I))).
intros q r I a A B;pose proof(proj2(Frs q r I))as G.
exact(YfRj input ctxt s0 k en t ev rec hp _ a D M Ren Fr EvU H Hi Pen Sen ltac:(lia)Ex).
Qed.
Import Q0S QbBk Qil QjF.
  Theorem YfRo input ctxt s0 k p z rr ev rec bs tx msg fence first frames cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start prologue p ->YF p ev ->YH ev ->YcG p ev rec -> (forall a,YeP p ev a ->scratchStart<=w2n a) -> (forall a,YeP p ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) -> (forall a,YeP p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->YxS p a) ->YFL p bs tx msg fence first frames -> (forall q r,List.In(q,r)frames ->YH q/\w2n ev+280<=w2n r+104) -> (forall site f u args body ls rt r t,(f=strlit "move_ether" \/f=strlit "run_precompile") ->reached prologue p site u ->YJ site f args ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Yah r ->YFL u bs tx msg fence first frames ->YFL t bs tx msg fence first frames) ->Yhy p ev cut ->scratchStart<=w2n cut ->evaluate(prologue,p)=(rr,z) ->Yah rr ->YfRl p ev rec bs tx msg fence first frames z.
Proof.
intros D start M Root Act Fr Pk0 Scr Out Move C0 Frs Mut Fresh Low Run Flow.
apply(YfRn input ctxt s0 k p z rr ev rec bs tx msg fence first frames D M Root Act Fr Pk0 Scr Out Move C0 Frs Mut);[|exact Run|exact Flow].
intros site u args body ls rt At Here Enter.
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as Cu.
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1(proj2 ProofBatch0082.QbCI.writer_bodies))in Eb;subst body.
set(en:=set_locals ls(dec_clock u)).
assert(Child:child_run site u(Yh guestFn_emit_transfer_log)en).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->]; [exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_child _ _ _ _ _ _ At Child)as To.
pose proof(reached_trans _ _ _ _ _ _ Root To)as Ren.
split.
- apply(Yse _ _ _ _ _ Ren);change(YiN s0(strlit "vm_system_address")).
exact(Y5x _ guestAst _ s0 false ltac:(discriminate)D ProofBatch0082.QbBk.system_word).
- destruct Fresh as(l&data&Lt&Ld&Le&L88&L0&L8&L16).
assert(Kc:forall a,YeP p ev a ->memory u a=memory p a).
{ intros a Oa.
refine(YZn input ctxt s0 k p u site a 0 D Root(N.le_0_l _)_ At(ex_intro _ args Here)).
intros q w args' b' ls' rt' r' z' At' Here' Enter' E' F' _.
exact(Move a(or_introl Oa)q w args' b' ls' rt' At' Here' Enter' r' z' E' F'). }
destruct Pk0 as(tab&keys&nodes&ord&cap&size&stride&P136&_).
assert(O88:YeP p ev(ev+n2w 88)%w)by(left;exists tab;split;[exact P136|left;reflexivity]).
assert(Ol:forall i,List.In i[0;8;16] ->YeP p ev(l+n2w i)%w)by(intros i I;right;exists l;split;[exact L88|exists i;split;[exact I|reflexivity]]).
apply(YfEM input ctxt s0 k p en ev cut D(proj1 M)Root To Act Fr);[|exact Low].
exists l,data;split;[exact Lt|split;[exact Ld|split;[exact Le|]]].
unfold Yl in*;change(memory en)with(memory u).
rewrite(Kc _ O88),(Kc _(Ol 0 ltac:(cbn;auto))),(Kc _(Ol 8 ltac:(cbn;auto))),(Kc _(Ol 16 ltac:(cbn;auto))).
split;[exact L88|split;[exact L0|split;[exact L8|exact L16]]].
Qed.
End QbEQ.
Module QbER.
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
Import QoT Qa7 QmZ.
Import Qaa Qar QkO Qf0.
Import alignment.
Import Qap Qc8 QIY QbQ.
Import ProtectedGlobal.
Import QP5 Q4G QE1 QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QQ Qa7 Qap Qaa.
Import QbQ ProtectedGlobal Qab.
Import QP5.
Import Parameters.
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
Import QoT Qa7 QmZ.
Import Qaa Qar QkO Qf0.
Import alignment.
Import Qap Qc8 QQ QIY QbQ.
Import ProtectedGlobal.
Import QP5 QE1.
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
Import QAw QN QT QU.
Import FrameIterationWork QeG.
Import Qc8 Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ QbQ Qaa Qab QbP QaH Qbb Qaf QG.
Import SourceSemantics.
Import Qah Qc8 QbQ QbP QP5 Qar QnC QE1.
Import Q5v QOd QaQ.
Import QwM Q3T.
Open Scope N_scope.
Local Opaque evaluate.
  Import Q3T QwM QP5.
  Theorem YfRp input ctxt s0 k s t kind msg ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_open)s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->YZ t ->empty_word t ->exists child rec,ret=ValWord child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ forall a,YeP t child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/(w2n rec+104<=w2n a/\w2n a<w2n child).
Proof.
intros D At Kind Msg Run Arena Empty.
assert(Code:code(set_clock k s0)=Yi)by(change(code s0=Yi);exact(evaluate_decls_functions _ _ _ D)).
assert(M:mapped s)by(split;[exact(YN _ _ Code _ _ At)|rewrite(YbH _ _ _ _ At);exact(YQ _ _ _ D)]).
assert(Prev:Yrz s)by(apply(Ye8 input ctxt s0 k _ _ _ _ D At);cbn;auto).
destruct(Ye8 input ctxt s0 k _ _ _(strlit "ev")D At ltac:(cbn;auto))as(parent&Ev).
destruct(Yf8l s t parent kind msg ret M Ev Prev Kind Msg Run)as(child&rec&tab&f& -> &_&Cur&Gap&Cells&Key&Ext&Pub&Fresh).
destruct(Yf8Q s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run Empty)as(c&Eq&_& (l&data&tab' &L88&L0&L136&Ord)).
injection Eq as<-.
rewrite(Pub Empty)in L136;injection L136 as<-.
destruct(YcOD s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run)as(c&rec' &Eq&_&_&_&_& (l' &data' & (fp' &Below) &D32&L24&G88&G0&G8&G16)).
injection Eq as<-.
rewrite G88 in L88;injection L88 as<-;rewrite G0 in L0;injection L0 as<-.
pose proof Arena as(hp&fp&sp& (Hpg&Fp&Sp) & (Lo&HpHi&Low&_)).
change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord f))in Key;rewrite Fp in Key;injection Key as<-.
destruct(Fresh Low)as(keys&nodes&ord&Al&An&Order&Fields&Rb).
pose proof(proj1 Cells)as Room.
pose proof Order as(O1&O2&O3&O4&O5).
exists child,rec;split;[reflexivity|split;[exact Cur|]].
intros a[(t' &T' &Dl)|(l&L&i&I& ->)].
- rewrite(Pub Empty)in T';injection T' as<-.
destruct Dl as[->|[->|[(Hl&Hh)|(nodes' &cap&Cap&N40&N80&Hl&Hh)]]];[left;reflexivity|right;left;reflexivity| |].
+right;right;lia.
+rewrite(Fields 40 nodes ltac:(cbn;tauto))in N40;injection N40 as<-.
rewrite(Fields 80(n2w 4)ltac:(cbn;tauto))in N80;injection N80 as N80.
rewrite !N.mod_small in N80 by(change(dimword 64)with 18446744073709551616;lia);subst cap.
right;right;lia.
- rewrite G88 in L;injection L as<-;pose proof(w2n_lt child)as Wc.
right;right;rewrite Yq by(destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616 in*;lia).
destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
End QbER.
Module QbES.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QVF QbBz QBR Qap Qea QiH QdI Qf5 QG Qak QJ Qaq Qaf QY QaQ QaV QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Local Example dispatch_declaration:FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(Yia,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YfRq input ctxt initial k en ev rec site s args body ls rt r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)prologue en ->reached prologue en site s ->YJ site(strlit "run_precompile")args ->QJ.entry_call s(strlit "run_precompile")args body ls rt ->Yre s ev rec ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->let a:=(rec+n2w 16)%w in @modular_division_memory_frame HostMemory.HostMemory a ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yah r ->holds(Yjx a(panSem.Word(n2w 0)))(memory t).
Proof.
intros Decls Visit At Here Entry(Active&Cur&Tag)Record Floor Gap a Exp Run Flow.
assert(C0:code(set_clock k initial)=Yi).
{ change(code initial=Yi);exact(evaluate_decls_functions _ _ _ Decls). }
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
pose proof(YN _ _ C0 _ _ Site)as Cs.
pose proof Entry as(vs&Operands&Lookup&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cs dispatch_declaration Lookup)as ->.
assert(Addr:w2n a=w2n rec+16).
{ unfold a;apply YxH.
destruct Record as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(Above:scratchStart<=w2n a)by(rewrite Addr;lia).
assert(Below:w2n a<w2n ev)by(rewrite Addr;lia).
change(memory t a=panSem.Word(n2w 0)).
rewrite(YfGd input ctxt initial k site s args ls rt ev a r t Decls Site Here Entry Active Record Above(or_introl Below)Exp Run Flow).
exact Tag.
Qed.
End QbES.
Module Qna.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdF QbES QbBM Qil QbBJ QBR Qap Qea QAP QdI QiH Qf2 Qag Qcu Qq3 Qeh Qav QJ Qaf QY QG Qaq Qab QN QT Qip QbBL QjF Qai Qck QvI QcS QiK Qb0.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition YfRr(xs:list(exp 64)):bool:=match xs with Var Global x::[_]=>bool_decide(x=strlit "ev")|_=>false end.
Local Definition YfRs(p:prog 64):bool:=match p with|Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "log_append") &&negb(YfRr xs) |_=>false end.
Local Definition YfRt:=let fs:=call_closure 5000[] [strlit "frame_prologue"]in fun f=>memb f fs.
Local Example prologue_append_operands:forallb(YaD YfRs YfRt)(functions guestAst)=true/\ excludes_site YfRs YfRt prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example prologue_preserves_ev:keeps_key(strlit "ev")YnL prologue=true.
Proof. vm_compute;reflexivity. Qed.
Local Example append_quiet:YeU(strlit "log_append")=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[YfRt].
Local Lemma YfRu {F}(en s:state 64 F)site xs:code en=Yi ->reached prologue en site s ->YJ site(strlit "log_append")xs ->exists value,xs=[Var Global(strlit "ev");value].
Proof.
intros Code Visit Called.
pose proof(YaR _ _(proj1 prologue_append_operands)_ _ _ _ Code(proj2 prologue_append_operands)Visit)as Valid.
assert(Args:YfRr xs=true).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> ->];cbn[YfRs]in Valid;rewrite(proj2(bool_decide_spec(strlit "log_append"=strlit "log_append"))eq_refl)in Valid;apply Bool.negb_false_iff;exact Valid. }
destruct xs as[|owner[|value[|extra xs]]];try discriminate Args.
all:destruct owner;cbn[YfRr]in Args;try discriminate Args.
all:destruct v;try discriminate Args.
apply bool_decide_spec in Args;subst;exists value;reflexivity.
Qed.
Definition YfRv {F}(en:state 64 F)ev a:Prop:=forall site s xs,reached prologue en site s ->YJ site(strlit "log_append")xs ->Yhy s ev a.
Theorem YfRw input ctxt initial k en ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start prologue en ->Yre en ev rec ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->let a:=(rec+n2w 16)%w in YxS en a ->YfRv en ev a -> @modular_division_memory_frame HostMemory.HostMemory a ->YcN2 en ev rec.
Proof.
intros D start Pro Initial Record Floor Gap a Transfer LogLayout Modexp.
assert(StartCode:code start=Yi).
{ change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D). }
pose proof(YN _ _ StartCode _ _ Pro)as Code.
assert(Above:scratchStart<=w2n a).
{ unfold a;rewrite YxH;[lia|].
destruct Record as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
intros site f xs Mut Called s body ls rt outcome t At Entry Root Run Flow.
pose proof(YN _ _ Code _ _ At)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Pro At)as All.
unfold YIC,YbNL in Mut;apply existsb_exists in Mut as(name&Seen&Same).
apply bool_decide_spec in Same;subst f;destruct Seen as[<-|[<-|[<-|[]]]].
- change(memory t a=panSem.Word(n2w 0)).
rewrite(Transfer site s xs body ls rt At Called Entry outcome t Run Flow).
exact(proj2(proj2 Root)).
- change(memory t a=panSem.Word(n2w 0)).
refine(eq_trans(YfBv input ctxt initial k prologue en site s xs body ls rt a D Pro At Called Cs Entry Above _ outcome t Run Flow)(proj2(proj2 Root))).
intros p u actual bd als art Visit Append Cu Enter r last Eval Good.
destruct(YcD u last(strlit "log_append")actual bd als art r Cu append_quiet Enter Eval Good)as(rv& ->).
destruct(YfRu en u p actual Code Visit Append)as(value& ->).
pose proof(proj2(Yaf _ _(proj1 active_writer_table)prologue en p u Code prologue_preserves_ev Visit))as Current.
rewrite(proj1 Initial)in Current.
exact(YdyR u last _ bd als art ev a rv Cu Enter(ex_intro _(Var Global(strlit "ev"))(ex_intro _ value(conj eq_refl Current)))Record(LogLayout p u _ Visit Append)Eval).
- exact(YfRq input ctxt initial k en ev rec site s xs body ls rt outcome t D Pro At Called Entry Root Record Floor Gap Modexp Run Flow).
Qed.
Theorem YfRx input ctxt initial k lower x en r fin ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yhy en ev(rec+n2w 16)%w ->lower<=clock x ->reached QG.entry_call start Ycj x ->reached QG.entry_call start prologue en ->Yj en=Yj x ->Yre x ev rec ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->evaluate(prologue,en)=(r,fin) ->Yb6d r ->lower<=clock fin -> (forall a,scratchStart<=w2n a ->YeK(w2n a)(globals en) ->YxS en a) -> @modular_division_memory_frame HostMemory.HostMemory(rec+n2w 16)%w ->Yre fin ev rec.
Proof.
intros D start Earlier Saved Logs Low Origin Visit Frame Root Record Floor Gap Whole End Time Scopes Modexp.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
pose proof(YN _ _ Code _ _ Visit)as Ce.
destruct(Ydyb start x Code Origin)as(saved&Current&Scratch).
rewrite(proj1(proj2 Root))in Current;injection Current as<-.
set(a:=(rec+n2w 16)%w)in*.
assert(Tag:w2n a=w2n rec+16).
{ unfold a;apply YxH.
destruct Record as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(Above:scratchStart<=w2n a)by lia.
assert(SameRoot:Yre en ev rec)by(change(Yre(Yj en)ev rec);rewrite Frame;exact Root).
assert(Transfer:forall cell,w2n a<=w2n cell ->YxS en cell).
{ intros cell Later.
apply(Scopes cell ltac:(lia)).
change(YeK(w2n cell)(globals(Yj en)));rewrite Frame.
destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(Tags:YcN2 en ev rec).
{ exact(YfRw input ctxt initial k en ev rec D Visit SameRoot Record Floor Gap(Transfer a(N.le_refl _)) (YfC0 input ctxt initial k en ev a D Code Visit Record Logs Above(fun cell Later=>Transfer cell ltac:(lia)))Modexp). }
apply(YbNQ fin ev rec),(YbNP en fin ev rec YYi r Ce).
- exact(proj1(YbNQ en ev rec)SameRoot).
- exact(YcN3 en ev rec Ce Tags).
- exact Whole.
- exact End.
Qed.
End Qna.
Module Q3h.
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
Import QbBM Qil QjF QdI QG Qaf QJ SiteTracker Qj9 Qag QY Qr8 QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Import QbBk QbBK QaG Qaa QcK QzX QdF Qna QvO QiK Qag.
Import lemmas.
Theorem YfRy input ctxt s0 k p q x args b ls rt ev floor addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in code start=Yi ->reached QG.entry_call start prologue p ->YF p ev ->YH ev ->scratchStart<=w2n floor ->w2n ev<=w2n addr -> (forall site caller actual,reached prologue p site caller ->YJ site(strlit "emit_transfer_log")actual ->Yhy caller ev floor) ->reached prologue p q x ->YJ q(strlit "emit_transfer_log")args ->entry_call x(strlit "emit_transfer_log")args b ls rt ->YpO addr x b ls.
Proof.
intros D start C Root Ev Fr Low Above Live At Here Enter.
pose proof(YN _ _ C _ _ Root)as Cp.
assert(Scratch:scratchStart<=w2n addr)by(destruct Fr as(L&_);lia).
refine(YfBv input ctxt s0 k prologue p q x args b ls rt addr D Root At Here(YN _ _ Cp _ _ At)Enter Scratch _).
intros site u xs bd als art Visit Called Cu Entry r t Run Flow.
destruct(YcD u t _ _ _ _ _ r Cu Qna.append_quiet Entry Run Flow)as(value& ->).
destruct(YfBT p u site xs Cp Visit Called)as(pr&caller&actual&locs&sh&Before&_&Call&E&Inner).
set(en:=set_locals locs(dec_clock caller))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Before Call E)as To.
assert(Fresh:Yhy en ev floor)by exact(Live pr caller actual Before Call).
destruct(YfEL input ctxt s0 k en u site xs ev floor D C(reached_trans _ _ _ _ _ _ Root To)Fr Fresh Low Inner Called)as(l&data&Old&Gap&Span&Field&Data&Count&Cap).
destruct(Qna.YfRu p u site xs Cp Visit Called)as[expr ->].
pose proof(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)Visit))as Key.
destruct(YdG u _ _ _ _ _ _ _ _ 0%nat _ _ Cu Entry ProofBatch0082.QbBk.decl eq_refl eq_refl)as(w& -> &Read&Owner).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord w))in Read;rewrite Key,Ev in Read;injection Read as<-.
destruct(YdG u _ _ _ _ _ _ _ _ 1%nat _ _ Cu Entry ProofBatch0082.QbBk.decl eq_refl eq_refl)as(log&_&_&Log).
apply(YcNi(set_locals als(dec_clock u))t ev log l data(n2w 0)(n2w 4)value Cu Owner Log Field Data Count Cap ltac:(vm_compute;reflexivity)Run addr).
- intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(w2n_lt ev);lia);lia.
- rewrite word_mul_n2w,(proj1 WORD_ADD_0);intro Bad;subst addr;lia.
Qed.
End Q3h.
Module Qng.
Import Qab QbF.
Import QaV Qil SiteTracker.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6Y Q3h Q0S QAP QdI QiK Qap Qaa QG Qaf QJ Qaq QjF QaG QN QT.
Open Scope N_scope.
  Theorem YfRz input ctxt s0 k p z outcome child floor a lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YF p child ->YH child ->Yhy p child floor ->scratchStart<=w2n floor ->w2n floor<w2n child ->w2n child<=w2n a ->evaluate(prologue,p) = (outcome,z) ->Yah outcome ->lower<=clock z -> (forall site x args b ls rt r y,reached prologue p site x ->YJ site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args b ls rt ->evaluate(b,set_locals ls(dec_clock x)) = (r,y) ->Yah r ->lower<=clock y ->forall w,w2n floor<w2n w ->memory y w=memory x w) -> (forall site x args b ls rt r y,reached prologue p site x ->YJ site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->evaluate(b,set_locals ls(dec_clock x)) = (r,y) ->Yah r ->lower<=clock y ->memory y a=memory x a) ->memory z a=memory p a.
Proof.
intros D start Root Active Record Fresh Low Before High Run Flow Clock Move Precompile.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(AtEmitter:forall site x args,reached prologue p site x ->YJ site(strlit "emit_transfer_log")args ->Yhy x child floor).
{ intros site x args At Call.
apply(YuF p x child floor Record Fresh).
intros w Later.
refine(YZn input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Call)).
- rewrite Run;exact Clock.
- intros. eapply Move;eassumption. }
apply(YfEn p z a lower outcome(YN _ _ Code _ _ Root)Run Flow Clock).
intros site f args x b ls rt r y Writer Call At Entry Eval Good Time.
unfold YIC,YbNL in Writer.
cbn[existsb]in Writer.
repeat rewrite orb_true_iff in Writer.
destruct Writer as[W| [W| [W|W]]];try discriminate W;apply bool_decide_spec in W;subst f.
- exact(Move site x args b ls rt r y At Call Entry Eval Good Time a ltac:(lia)).
- exact(YfRy input ctxt s0 k p site x args b ls rt child floor a D Code Root Active Record Low High AtEmitter At Call Entry r y Eval Good).
- exact(Precompile site x args b ls rt r y At Call Entry Eval Good Time).
Qed.
Import finite_map.
Import QdX.
Lemma YfS0 child rec off:YH child ->w2n rec+104<=w2n child -> (off=168 \/off=176) ->Yfq child rec(child+n2w off)%w/\ w2n child<=w2n(child+n2w off)%w.
Proof.
intros(_&Bound&_)Gap Off.
change scratchEnd with 2965299200 in Bound.
assert(Room:w2n child+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split; [split|rewrite Yq by lia;lia].
- intros i I Eq;apply(f_equal w2n)in Eq.
cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;rewrite !Yq in Eq by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
End Qng.
Module Qwz.
Import QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qng Qap Qil QiK Qaa QaG QQ QJ SiteTracker Qab QbF QT QOd Qx4 Qc8.
Open Scope N_scope.
  Theorem YfS1 {F} (s t:state 64 F)parent kind msg fp sp ret:mapped s ->YF s parent ->Yrz s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->FLOOKUP(globals s) (strlit "frame_mem_ptr") =Some(ValWord fp) ->FLOOKUP(globals s) (strlit "scratch_ptr") =Some(ValWord sp) ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->evaluate(Yh guestFn_frame_open,s) = (Some(panSem.Return ret),t) ->exists child rec,ret=ValWord child/\ YF t child/\ FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ YH child/\ w2n rec+104<=w2n child/\ Yhy t child(rec+n2w 103)%w.
Proof.
intros M Ev C K Msg Fp Sp Low Order High Run.
destruct(YcOC s t parent kind msg ret M Ev C K Msg Run)as(child&rec&Result&Active&Cur&Gap&_&Logs&Bounds).
destruct(YcMW s t fp sp ret(proj1 M)Fp Sp Low Order High Run)as(other&Result' &Record&_).
rewrite Result in Result';injection Result' as<-.
exists child,rec;refine(conj Result(conj Active(conj Cur(conj Record(conj Gap _))))).
apply(YdyQ t child _ Logs).
intros l data List Base. specialize(Bounds l data List Base).
rewrite Yq by(pose proof(w2n_lt child);lia);lia.
Qed.
  End Qwz.
Module QbET.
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
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import Qa4 ProtectedGlobal.
Import Qh6 QdX QQ QbQ Qaa QA9 QdI QgH Qaj Qab QbP.
Local Opaque evaluate.
Import QaH QG.
Import SourceSemantics.
Import QY QbF QfP Qa5A QdI Qab.
Local Opaque evaluate Yi guestAst.
Import Qac QaV QbB4 QfP Qcu Qag Qk1 QbCI QbB0 QfB QwM Q4N QPQ QjF Qae QG QaG Qap.
Import Parameters.
Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)YnY)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem YfS2 input ctxt s0 k s t ev rec ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YcG s ev rec -> (forall a,YeP s ev a ->scratchStart<=w2n a) -> (forall a,YeP s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) -> (forall en,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->forall a,YeP s ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->YxS en a) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YcG t ev rec/\(forall a,YeP t ev a ->YeP s ev a) /\ memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w/\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w/\ memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Move Run.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YW9 _ _ _(proj1 Ms)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(reached_trans _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(MG:Yx en=Yx s)by(unfold Yx;rewrite Mem,Glo;reflexivity).
destruct(YfHE s s en ev rec MG Ms Men(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl)))))as(Pen&Oen&_&_&_).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yah rr/\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr") /\ forall a,Yfq ev rec a ->memory before a=memory z a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|intros a _;reflexivity]]]].
- destruct(Yiv handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(YiN z(strlit "evm_empty")).
refine(Yuv _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(Ypr st u ev rec err rv[strlit "heap_ptr"]heap_key_handler Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YNU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u).
split;[exact B|split;[reflexivity|split;[exact Cu|split]]].
+rewrite(Keys _(or_introl eq_refl));exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gs).
+intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr&B&Flow&Rb&Hb&Kb).
destruct(YLE _ _ _ _ Rb Tail)as(G&W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Kt:forall a,Yfq ev rec a ->memory t a=memory z a).
{ intros a Away;rewrite(f_equal memory End:memory t=memory last),<-(Kb a Away).
destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))]. }
pose proof(YI _ _ _ _ B Men)as Mz.
pose proof(YI _ _ _ _ Run Ms)as Mt.
destruct(YfHF input ctxt s0 k en z rr ev rec D M Ren ltac:(unfold YF;rewrite Glo;exact Ev)Fr Pen(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A)) (fun a A=>Move en Site Entry a ltac:(destruct A as[O|R];[left;exact(Oen a O)|right;exact R]))B Flow)as(Pz&Oz&K8&K232&K88).
assert(Hpz:exists hp,Yn z hp)by(destruct Pz as(tab&keys&nodes&ord&cap&size&stride&_&R&_);destruct(ready_heap z _ _ _ _ _ _ _ R)as(hp&H&_);exists hp;exact H).
destruct Hpz as(hp&Hpz).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Bank:forall j,(j=8 \/j=232 \/j=88) ->Yfq ev rec(ev+n2w j)%w).
{ intros j J;split;[intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];destruct J as[-> |[-> | ->]];rewrite !Off in E by lia;lia|intro E;apply(f_equal(@w2n 64))in E;destruct J as[-> |[-> | ->]];rewrite Off,R32 in E by lia;lia]. }
assert(Keep:forall a,YeP z ev a ->memory t a=memory z a)by(intros a A;exact(Kt a(Yf9S z ev rec hp a(YfC z ev rec Pz)Fr Hpz Rlow A))).
split;[|split;[|split;[|split]]].
- apply(YoF z t ev rec Pz(YCh z t Mz Mt));[|exact Keep].
intros low(h&H&L);exists h;rewrite Gt,Hb;exact(conj H L).
- intros a A;apply Oen,Oz;exact(YfHB z t ev rec a Pz Keep A).
- rewrite(Kt _(Bank 8(or_introl eq_refl))),K8;exact(f_equal(fun m=>m(ev+n2w 8)%w)Mem).
- rewrite(Kt _(Bank 232(or_intror(or_introl eq_refl)))),K232;exact(f_equal(fun m=>m(ev+n2w 232)%w)Mem).
- rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl)))),K88;exact(f_equal(fun m=>m(ev+n2w 88)%w)Mem).
Qed.
End QbET.
Module QbEU.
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
Import QT QN QQ QZ Qap Qa2 Qpy Qa7 QaZ QJ Qlk QaM Qaj QmC Qbr.
Import alignment.
Import Qac QY Qar Qco Qah Qaa QjY QbQ QG QbP QJ.
Import SourceSemantics Parameters.
Import Quk.
Import Qc8 Qlr Qbk Qag ProtectedGlobal Qat Qa9.
Import Qab Qaj QF1 QbE9 Qey QbEQ Qbu Qs7 Qco Qqk Qap Quw Q4N.
Open Scope N_scope.
  Import QfB QbER Qwz QiK QwM QbCI Qil QaS QZV.
  Theorem YfS3 input ctxt s0 k s t ev rec tail root stack bs tx msgR fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybn s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->Ykn ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YFL s bs tx msgR fence first((ev,rec)::tail) ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists entry final out child childrec,reached QG.entry_call start(Yh guestFn_frame_start)entry/\mapped entry/\empty_word entry/\ FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord childrec) /\ YH child/\w2n childrec+104<=w2n child/\scratchStart<=w2n childrec/\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final/\ YFL entry bs tx msgR fence first((ev,rec)::tail) /\ (forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) /\ YcG entry child childrec/\ (forall a,YeP entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/(w2n childrec+104<=w2n a/\w2n a<w2n child)) /\ Yhy entry child(childrec+n2w 103)%w/\ exists l,YEY entry child childrec l/\Yl entry child 88=panSem.Word l.
Proof.
intros D start Site Ev Ga Ar Geo N Cs Run.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(Ye8 input ctxt s0 k _ _ _(strlit "evm_empty")D Site(or_introl eq_refl))as(empty&Empty).
destruct(YfR7 s t ev rec tail empty root stack bs tx msgR fence first(proj1 Ms)Ev Empty Ar Geo Ga N Cs Run)as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S&Fp' &Low&High&G&Addr&Stor&Outer&_&Csite).
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S;injection S as<-.
destruct(YdDx Ybn s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last).
pose proof(reached_trans _ _ _ _ _ _ Site LocalOpen)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Site R)as Rsite.
pose proof(path_mapped _ _ _ _ Map Rsite)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaH en hp fp msg)by(unfold YaH;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbD hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YJZ;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbD;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Map Reach)as Me.
pose proof(YH7 en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(exact(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D Reach(or_introl eq_refl))).
assert(Cont:Yrz en)by(exact(Ye8 input ctxt s0 k _ _ en(strlit "cur_cont")D Reach ltac:(cbn;auto))).
assert(Before:w2n msg<=w2n ev).
{ destruct Ar as(f&top&_&T&_&Cl);rewrite Sp in T;injection T as<-;destruct Geo as(_&Gap&_);lia. }
assert(SpRec:w2n sp<=w2n rec)by(destruct Ar as(f&top&_&T&Cl);rewrite Sp in T;injection T as<-;lia).
destruct(Y7E en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before(proj1 Geo)Open)as(child& -> &Fr&End&_).
assert(Bnd:forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n msg<=w2n r+104/\w2n child+280<=w2n r+104).
{ intros p r[E|I];[injection E as E1 E2;subst p r;split;[exact(proj1 Geo)|lia]|].
destruct(Ymh _ _ _ _ _ N p r I)as(Hr&Fp2);split;[exact Fp2|lia]. }
assert(Cen:YFL en bs tx msgR fence first((ev,rec)::tail)).
{ apply(YfRm site en bs tx msgR fence first _ Data Msite Me);[|exact Csite].
rewrite(reached_byte_order _ _ _ _ Reach),(reached_byte_order _ _ _ _ Rsite);reflexivity. }
pose proof(YfHT en opened ev(n2w 1)msg hp fp msg _ _ _ _ bs tx msgR fence first _ Me Em P Ord(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom(Ybx en msg 40)(Ybx en msg 48)Ee Cont K M Open Cen(fun p r I=>conj(proj1(Bnd p r I))(proj1(proj2(Bnd p r I)))))as Copen.
pose proof(YI _ _ _ _ Open Me)as Mo.
pose proof(YIz en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YV4 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yj ready));rewrite AF;exact Mo).
assert(MGr:Yx ready=Yx opened)by(unfold Yx;rewrite(f_equal memory AF:memory ready=memory opened),(f_equal globals AF:globals ready=globals opened);reflexivity).
pose proof(YfRm opened ready bs tx msgR fence first _ MGr Mo Mr(f_equal be AF)Copen)as Cready.
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
pose proof Cready as((owns&Rt&_) &_).
pose proof Rt as(h2&_&_&_&H2&_&Lim2&_).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
assert(CrB:forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n cr+104<=w2n r+104).
{ intros p r I;destruct(Bnd p r I)as(F1&_&F3);split;[exact F1|lia]. }
destruct(YfHU QG.entry_call start ready endcall cr rv bs tx msgR fence first h2 _(reached_trans _ _ _ _ _ _ Site After)Mr CurR Scalars Resumed Bottom Room2 Cready H2 Lim2 CrB)as(entry&final&out&Re&Men&Ge&Keep&Body&Fin&Centry).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
assert(EmO:empty_word opened)by(pose proof(Yuv _ _ _ _(strlit "evm_empty")Em Open)as(e&Ew);exists e;exact Ew).
destruct(Yf94 input ctxt s0 k en opened(n2w 1)msg(ValWord child)D Reach K M Open Post EmO)as(c1&r1&R1&Cur1&_&Full1).
injection R1 as<-;rewrite Cur in Cur1;injection Cur1 as<-.
pose proof(Full1 ltac:(destruct Fr as(_&Rf&_);lia))as Po.
destruct(YfRp input ctxt s0 k en opened(n2w 1)msg(ValWord child)D Reach K M Open Post EmO)as(c2&r2&R2&Cur2&Wo).
injection R2 as<-;rewrite Cur in Cur2;injection Cur2 as<-.
destruct(YfS1 en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(Ko:forall a,YeP opened child a ->memory entry a=memory opened a).
{ intros a A;apply Above;destruct(Wo a A)as[->|[->|(Lo&_)]];[rewrite Yq by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia|rewrite Yq by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia|exact Lo]. }
exists entry,final,out,child,cr.
split;[exact Re|split;[exact Men|split;[|split;[|split;[|split;[exact Fr|split;[exact Gap|split;[exact Bottom|split;[exact Body|split;[|split;[exact Centry|split;[|split;[|split;[|split]]]]]]]]]]]]]].
- pose proof(Yuv _ _ _ _(strlit "evm_empty")Em Open)as(e&Ew);exists e;rewrite Gentry;exact Ew.
- rewrite Gentry;exact Act.
- rewrite Gentry;exact Cur.
- transitivity(Yx last);[unfold Yx;rewrite(f_equal memory Outer:memory t=memory last),(f_equal globals Outer:globals t=globals last);reflexivity|rewrite Last;exact Fin].
- intros p r I;exact(conj(proj1(Bnd p r I))(proj2(proj2(Bnd p r I)))).
- apply(YoF opened entry child cr Po(YCh opened entry Mo Men));[intros low Lw;unfold YaJ in*;rewrite Gentry;exact Lw|exact Ko].
- intros a A;exact(Wo a(YfHB opened entry child cr a Po Ko A)).
- apply(YuF opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Yf9Q en opened ev(n2w 1)msg(ValWord child)Me Em Ee Cont K M Open)as(c4&r4&l&R4&Cur4&L88&Pl).
injection R4 as<-;rewrite Cur in Cur4;injection Cur4 as<-.
assert(Fk:forall j,(j=8 \/j=88 \/j=232) ->memory entry(child+n2w j)%w=memory opened(child+n2w j)%w).
{ intros j J;apply Above;rewrite Yq by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;destruct J as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia. }
exists l;split.
+intros base cap B8 B232;apply Pl;unfold Yl in*;[rewrite<-(Fk 8 ltac:(auto));exact B8|rewrite<-(Fk 232 ltac:(auto));exact B232].
+unfold Yl in*;rewrite(Fk 88 ltac:(auto));exact L88.
Qed.
Import QbET QjF QdI QaV QN QT QJ Qag Qcu QaG QY QQ Qac Qaq QbCJ Quw.
  Theorem YfS4 input ctxt s0 k s t ev rec tail root stack bs tx msgR fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybn s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->Ykn ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YFL s bs tx msgR fence first((ev,rec)::tail) -> (forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->YeP entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->YxS en a) -> (forall(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) -> (f=strlit "move_ether" \/f=strlit "run_precompile") ->reached prologue en site u ->YJ site f args ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yah r ->YFL u bs tx msgR fence first((ev,rec)::tail) ->YFL t' bs tx msgR fence first((ev,rec)::tail)) ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists(final:state 64 HostMemory.HostMemory)child cr,Yx t=Yx final/\mapped final/\be t=be final/\ FLOOKUP(globals final)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\w2n cr+104<=w2n child/\scratchStart<=w2n cr/\ Ycx final bs tx msgR fence first((child,cr)::(ev,rec)::tail) /\ (forall p r,List.In(p,r)((ev,rec)::tail) ->YcG final p r/\w2n child+280<=w2n r+104) /\YcG final child cr/\ (forall a,YeP final child a ->scratchStart<=w2n a) /\ exists l,YEY final child cr l/\Yl final child 88=panSem.Word l.
Proof.
intros D start Site Ev Ga Ar Geo N Cs MoveC MutC Run.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
destruct(YfS3 input ctxt s0 k s t ev rec tail root stack bs tx msgR fence first D Site Ev Ga Ar Geo N Cs Run)as(entry&final&out&child&cr&Re&Men&Emp&Ev' &Cur' &Fr&Gap&Bot&Body&Fin&Cen&Frs&Pkc&Wc&Frc& (l&Ple&L88e)).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n child)in Pf.
assert(Off:forall j,j<=232 ->w2n(child+n2w j)%w=w2n child+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(ScrE:forall a,YeP entry child a ->scratchStart<=w2n a)by(intros a A;destruct(Wc a A)as[->|[->|(Lo&_)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(OutE:forall a,YeP entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/w2n a<w2n child \/w2n child+280<=w2n a)by(intros a A;destruct(Wc a A)as[E|[E|(_&Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).
assert(Pro:forall en z rr,reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->evaluate(prologue,en)=(rr,z) ->Yah rr ->YFL en bs tx msgR fence first((ev,rec)::tail) ->YFL z bs tx msgR fence first((ev,rec)::tail)).
{ intros en z rr R SF B F Cr.
assert(Mn:mapped en)by(change(mapped(Yj en));rewrite SF;exact Men).
assert(MG:Yx en=Yx entry)by(unfold Yx;rewrite(f_equal memory SF:memory en=memory entry),(f_equal globals SF:globals en=globals entry);reflexivity).
destruct(YfHG entry en child cr MG Men Mn Pkc)as(Pn&On).
assert(Act:YF en child)by(unfold YF;rewrite(f_equal globals SF:globals en=globals entry);exact Ev').
assert(Fn:Yhy en child(cr+n2w 103)%w)by(apply(YuF entry en child _ Fr Frc);intros cell _;exact(f_equal(fun m=>m cell)(f_equal memory SF:memory en=memory entry))).
destruct(YfRo input ctxt s0 k en z rr child cr bs tx msgR fence first _(cr+n2w 103)%w D M(reached_trans _ _ _ _ _ _ Re R)Act Fr Pn(fun a A=>ScrE a(On a A))(fun a A=>OutE a(On a A)) (fun a A=>MoveC entry en child a Re R SF Ev' ltac:(destruct A as[O|Rr];[left;exact(On a O)|right;exact Rr]))Cr Frs(fun site f u args body ls rt r t'=>MutC entry en child site f u args body ls rt r t' Re R SF Ev' Frs)Fn ltac:(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia)B F)as(_&Cz).
exact Cz. }
pose proof(YfHV entry final child cr out bs tx msgR fence first _ Men Emp Ev' Cur' Fr Gap Bot Pro Cen Frs Body)as(Cf&Pf2).
destruct(YfS2 input ctxt s0 k entry final child cr out D M Re Emp Ev' Cur' Fr Gap Bot Pkc ScrE OutE(fun en R SF a A=>MoveC entry en child a Re R SF Ev' A)Body)as(Pcf&Ocf&K8&K232&K88).
pose proof(YI _ _ _ _ Body Men)as Mf.
exists final,child,cr;split;[exact Fin|split;[exact Mf|split;[|split;[|split;[|split;[exact Fr|split;[exact Gap|split;[exact Bot|split;[|split;[|split;[exact Pcf|split]]]]]]]]]]].
- rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))).
rewrite(reached_byte_order _ _ _ _ Re),(reached_byte_order _ _ _ _ Site);reflexivity.
- rewrite<-Ev';exact(Yao _ _(proj1 active_writer_table)(Yh guestFn_frame_start,entry)(proj1 Men)ltac:(vm_compute;reflexivity)_ _ Body).
- rewrite<-Cur';exact(Yao _ _(proj2 active_writer_table)(Yh guestFn_frame_start,entry)(proj1 Men)ltac:(vm_compute;reflexivity)_ _ Body).
- exact(YfHO final bs tx msgR fence first _ child cr Cf(fun a A=>ScrE a(Ocf a A))).
- intros p r I;exact(conj(Pf2 p r I)(proj2(Frs p r I))).
- intros a A;exact(ScrE a(Ocf a A)).
- exists l;split;[intros base cap B8 B232;apply Ple;unfold Yl in*;[rewrite<-K8;exact B8|rewrite<-K232;exact B232]|unfold Yl in*;rewrite K88;exact L88e].
Qed.
End QbEU.
Module QbEV.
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
Import QT Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab Qey Qbu Qap.
Open Scope N_scope.
Import Qwz QiK Qil QjF QT QJ Qey.
  Import FrameIterationWork Qft.
Local Lemma launch_body op:(op=244 \/op=250) ->exists f,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\Yh(Yax op)=Yh f.
Proof. intros[->| ->];[exists guestFn_op_delegatecall|exists guestFn_op_staticcall];auto. Qed.
  Import Qa2 QbJ.
  Lemma YfS5 {F}(t:state 64 F)a b tl0 bs tx msg fence first:Ycx t bs tx msg fence first((a,b)::tl0) ->YaC t a b tl0 ->forall ev r tl,YaC t ev r tl ->Ycx t bs tx msg fence first((ev,r)::tl).
Proof.
intros C(Ea&Eb&Ca)ev r tl(E&R&Ch).
rewrite Ea in E;injection E as<-;rewrite Eb in R;injection R as<-.
pose proof(YmQ t a b _ Ca _ Ch)as Eq;injection Eq as<-;exact C.
Qed.
End QbEV.
Module QbEW.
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
Import QT QN QZ Qap QQ Qao Qay Qfe Qbe.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbM Qaa Q8u QgM Qad QCd Qby.
Import alignment.
Import QrX.
Import QSY Qpy QJ QUR QSt QU4 Qakt Q8u QUO QeR Qfe QaQ Qat Qka.
Theorem YfS6 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->YAa s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yqd,s)=(None,t) -> (forall i,(i=168 \/i=176) ->Yl t ev i=Yl s ev i) /\ (exists hp old fresh warm,YZ9 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
Proof.
intros M Fr(Stack&Ix)Valid Run;pose proof Stack as(Ev&Cur& (empty&Empty) &Pl).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,(i=168 \/i=176) ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i[->| ->];apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(Away:forall i,(i=168 \/i=176) ->forall j,List.In j[144;152;216] ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros i[->| ->]j[<-|[<-|[<-|[]]]]E;apply WORD_EQ_ADD_LCANCEL in E;discriminate. }
assert(Sep:forall a,w2n a+8<=scratchStart ->forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros a A j J;apply Yrv;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|lia]. }
destruct(YdfP s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcNn s t ev empty(proj1 M)Len Ev Empty Run)as(Gl&Keep);split;[intros i I;apply Keep;exact(Away i I)|].
destruct(YCH s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp&old&fresh&warm&L).
exists hp,old,fresh,warm;split;[exact L|].
intros a A;apply Keep,Sep;pose proof(proj1 L)as(_&_&Hi&_);change(w2n hp<=scratchStart)in Hi.
pose proof(YuH s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm(proj1 L)a A);lia.
- destruct(Yl s ev 216)as[cap]eqn:Capacity.
pose proof(YWg s ev 216 cap M Fr Ev ltac:(cbn;auto)Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+destruct(YCH s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Hi&_).
destruct(Ydeg s t ev hp len cap(proj1 M)Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(Keys&Span&_&_&_&Keep).
split.
*intros i I;apply Keep;[right;rewrite(Off i I);change(w2n Yy)with scratchStart in Span;lia|exact(Away i I)].
*exists hp,old,fresh,warm;split;[exact L|].
intros a A;pose proof(YuH s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm(proj1 L)a A)as B.
apply Keep;[left;exact B|apply Sep;change(w2n hp<=scratchStart)in Hi;lia].
+destruct(YdfX _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp&old&fresh&warm&dst&cap' &Layout&Dst&Cap' &Bound&Disj).
rewrite Capacity in Cap';injection Cap' as<-;pose proof(proj1 Layout)as(_&_&Hi&_);change(w2n hp<=scratchStart)in Hi.
destruct(Yaz YA Yqd s)as(k&W).
destruct(YdeY s t ev dst cap len k(proj1 M)Ev Len Cap(YWg s ev 144 dst M Fr Ev ltac:(cbn;auto)Dst)NZ Within Fit ltac:(pose proof(w2n_lt hp);lia)Run W)as(_&Keys&_&Keep).
split;[intros i I;apply Keep;[right;rewrite(Off i I);lia|apply(Away i I);cbn;auto]|].
exists hp,old,fresh,warm;split;[exact Layout|].
intros a A;apply Keep.
*specialize(Disj a A);unfold Yok in Disj;lia.
*apply(Sep a);[pose proof(YuH s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm(proj1 Layout)a A);lia|cbn;auto].
Qed.
End QbEW.
Module QbEX.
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
Import QT QN QZ Qap QQ Qao Qay Qbe.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbM Q8u QgM Qad Qae Qaks QCd Qby.
Import alignment.
Import QrX.
Import QSY Qpy QJ QUR QSt QU4 Qakt Q8u QUO QaQ Qat.
  Theorem YfS7 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->YAa s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yqd,s)=(None,t) ->forall a,scratchStart<=w2n a ->(forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w) ->memory t a=memory s a.
Proof.
intros M Fr(Stack&Ix)Valid Run;pose proof Stack as(Ev&Cur& (empty&Empty) &Pl).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(YdfP s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
intros a Sa Away.
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcNn s t ev empty(proj1 M)Len Ev Empty Run)as(Gl&Keep);exact(Keep a Away).
- destruct(Yl s ev 216)as[cap]eqn:Capacity.
pose proof(YWg s ev 216 cap M Fr Ev ltac:(cbn;auto)Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+destruct(YCH s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Hi&_).
destruct(Ydeg s t ev hp len cap(proj1 M)Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(Keys&Span&_&_&_&Keep).
apply Keep;[right;change(w2n Yy)with scratchStart in Span;lia|exact Away].
+destruct(YdfX _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp&old&fresh&warm&dst&cap' &Layout&Dst&Cap' &Bound&Disj).
rewrite Capacity in Cap';injection Cap' as<-;pose proof(proj1 Layout)as(_&_&Hi&_);change(w2n hp<=scratchStart)in Hi.
destruct(Yaz YA Yqd s)as(k&W).
destruct(YdeY s t ev dst cap len k(proj1 M)Ev Len Cap(YWg s ev 144 dst M Fr Ev ltac:(cbn;auto)Dst)NZ Within Fit ltac:(pose proof(w2n_lt hp);lia)Run W)as(_&Keys&_&Keep).
apply Keep;[right;lia|apply Away;cbn;auto].
Qed.
Import Qakt Qaks.
Import alignment.
  Theorem YfS8 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->YAa s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yqd,s)=(None,t) ->exists hs stop,Yn s hs/\Yn t stop/\aligned 3 stop/\w2n hs<=w2n stop<=w2n Yy/\ FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts").
Proof.
intros M Fr(Stack&Ix)Valid Run;pose proof Stack as(Ev&Cur& (empty&Empty) &Pl).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(YdfP s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(YCH s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Hi&_).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcNn s t ev empty(proj1 M)Len Ev Empty Run)as(Gl&_).
exists hp,hp;split;[exact Ptr|split;[unfold Yn;rewrite Gl;exact Ptr|split;[exact Al|split;[lia|rewrite Gl;split;reflexivity]]]].
- destruct(Yl s ev 216)as[cap]eqn:Capacity.
pose proof(YWg s ev 216 cap M Fr Ev ltac:(cbn;auto)Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+destruct(Ydeg s t ev hp len cap(proj1 M)Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(Keys&Span&_).
exists hp,(Ydeb hp len);split;[exact Ptr|split;[unfold Yn;rewrite Keys,FLOOKUP_UPDATE;reflexivity|split]].
*unfold Ydeb,Yac;apply aligned_align.
*split;[lia|split;[now rewrite Keys,FLOOKUP_UPDATE|now rewrite Keys,FLOOKUP_UPDATE]].
+destruct(YdfX _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp2&old2&fresh2&warm2&dst&cap' &Layout&Dst&Cap' &Bound&Disj).
rewrite Capacity in Cap';injection Cap' as<-;pose proof(proj1 Layout)as(Ptr2&_&Hi2&_).
unfold Yn in Ptr,Ptr2;rewrite Ptr in Ptr2;injection Ptr2 as<-.
destruct(Yaz YA Yqd s)as(k&W).
destruct(YdeY s t ev dst cap len k(proj1 M)Ev Len Cap(YWg s ev 144 dst M Fr Ev ltac:(cbn;auto)Dst)NZ Within Fit ltac:(pose proof(w2n_lt hp);change(w2n hp<=scratchStart)in Hi;lia)Run W)as(_&Keys&_).
exists hp,hp;split;[exact Ptr|split;[unfold Yn;rewrite Keys;exact Ptr|split;[exact Al|split;[lia|split;apply Keys]]]].
Qed.
End QbEX.
Module Qtl.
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
Import QZ Qaa Qap QaG QQ QT QN QJ QU Qbv QaQ Qae QaZ QaY QaA Qeh Qag QtL Qmt QvD QAJ QCd QDD QazG Q74 QU4 QoD Qwj Qv5 Qes Qfa Qct QdU QXw QW8 Qao Qay Qat QcU Que.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition parent_fields {F}(s t:state 64 F)ev:=forall i,List.In i YB3 ->Yl t ev i=Yl s ev i.
Definition YfS9 {F}(s t:state 64 F)ev:=forall a,hcell ev a ->memory t a=memory s a.
Lemma frame_offset ev i:YH ev ->i<=280 ->w2n(ev+n2w i)%w=w2n ev+i.
Proof. intros(_&Roof&_)I;change(w2n ev+280<=2965299200)in Roof;apply Yq;change(dimword 64)with 18446744073709551616;lia. Qed.
Lemma YfSA ev i j:YH ev ->i<=280 ->j<=280 ->i<>j ->(ev+n2w i)%w<>(ev+n2w j)%w.
Proof. intros Fr I J D E;apply(f_equal w2n)in E;rewrite(frame_offset ev i Fr I),(frame_offset ev j Fr J)in E;lia. Qed.
Lemma YfSB i:List.In i YB3 ->i<=280.
Proof. unfold YB3;cbn;lia. Qed.
Lemma YfSC ev a:hcell ev a ->exists i,a=(ev+n2w i)%w/\List.In i YB3.
Proof.
unfold YB3;intros[[->|[->|[->|[-> | ->]]]]| ->]; [exists 8|exists 24|exists 32|exists 40|exists 232|exists 16];split;try reflexivity;cbn;tauto.
Qed.
Lemma YfSD {F}(s t:state 64 F)ev:parent_fields s t ev ->YfS9 s t ev.
Proof. intros P a Ha;destruct(YfSC ev a Ha)as(i& -> &I);exact(P i I). Qed.
Lemma YfSE {F}(s u t:state 64 F)ev:parent_fields s u ev ->parent_fields u t ev ->parent_fields s t ev.
Proof. intros A B i I;rewrite(B i I);exact(A i I). Qed.
Lemma YfSF {F}(s u t:state 64 F)ev:YfS9 s u ev ->YfS9 u t ev ->YfS9 s t ev.
Proof. intros A B a Ha;rewrite(B a Ha);exact(A a Ha). Qed.
  Lemma YfSG {F}(s t:state 64 F)child hp account storage parent:mapped s ->Ya s(strlit "child")child ->w2n hp<=w2n child ->YH child ->YH parent ->w2n child<=w2n parent ->Yo account=load_table(memory s)child 168 ->Yo storage=load_table(memory s)child 176 ->Yaw account=20 ->Yaw storage=52 ->YaT s hp account ->YaT s hp storage ->Yau(YV storage)account ->evaluate(YiJ,s)=(None,t) ->parent_fields s t parent.
Proof.
intros M Ch Floor(_&RoofC&_)Fp Above Ac St A20 S52 AR SR Away E i I.
change(w2n child+280<=2965299200)in RoofC.
destruct(Yaz YA YiJ s)as(k&W).
destruct(YeX7 s t child hp account storage k M Ch Floor ltac:(change(dimword 64)with 18446744073709551616;lia)Ac St A20 S52 AR SR Away E W)as(_&_&_&Write).
pose proof(YfSB i I)as Small.
unfold Yl;apply Write;intros[In|In];[apply(YeX8 s hp account AR)in In|apply(YeX8 s hp storage SR)in In];rewrite(frame_offset parent i Fp Small)in In;lia.
Qed.
  Lemma YfSH {F}(s t:state 64 F)parent r:code s=Yi ->YF s parent ->YH parent ->evaluate(Yo9,s)=(r,t) ->parent_fields s t parent.
Proof.
intros C Ev Fr Run i I;unfold Yl;apply(YNQ s t parent r C Ev Run).
pose proof(YfSB i I)as Small;unfold YB3 in I.
intros j J;unfold accounting_slots in J;apply YfSA;[exact Fr|exact Small|cbn in J;lia|cbn in I,J;lia].
Qed.
    Lemma YfSI {F}(s t:state 64 F)(parent prev rd cp hp ew:word 64):mapped s ->YF s parent ->YH parent ->Yl s parent 144=panSem.Word rd ->Yl s parent 216=panSem.Word cp ->w2n rd+w2n cp<=w2n prev ->Yn s hp ->w2n hp<=scratchStart ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->evaluate(Yqd,s)=(None,t) ->YfS9 s t parent.
Proof.
intros M Ev Fr R144 R216 Old Hp Hpl Low Gap Emp E a Ha.
destruct(YdfP s t M E)as(nv&N&Bound).
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
change(extra.OPT_MMAP(eval s)[YlN 120;YlN 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(YlN 120))as[v|]in Args;try discriminate Args.
rewrite N in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
change(memory z a=memory s a).
assert(Fit:w2n nv+40<dimword 64)by(change(w2n nv<=33806089704+31)in Bound;change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Run with evaluate(_,?en)=_=>exact(YdhN en z parent prev nv rd cp hp ew rv(proj1 M)Ev eq_refl Fit R144 R216 Old Hp Hpl Low Emp Fr Gap Run a Ha)end.
Qed.
Import QUR Qakt QSY Qad.
Lemma YfSJ ev a:hcell ev a ->exists i,a=(ev+n2w i)%w/\List.In i[8;16;24;32;40;232].
Proof. intros[[->|[->|[->|[-> | ->]]]]| ->];[exists 8|exists 24|exists 32|exists 40|exists 232|exists 16];split;try reflexivity;cbn;tauto. Qed.
  Lemma YfSK {F}(s t:state 64 F)(parent prev rd cp hp ew:word 64):mapped s ->YF s parent ->YH parent ->Yl s parent 144=panSem.Word rd ->Yl s parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->Yn s hp ->w2n hp<=scratchStart ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->evaluate(Yqd,s)=(None,t) ->YfS9 s t parent.
Proof.
intros M Ev Fr R144 R216[Z|Old]Hp Hpl Low Gap Emp E;[|exact(YfSI s t parent prev rd cp hp ew M Ev Fr R144 R216 Old Hp Hpl Low Gap Emp E)].
subst cp;intros a Ha;destruct(YfSJ parent a Ha)as(i& -> &I).
assert(Small:i<=280)by(cbn in I;lia).
assert(Away:forall j,List.In j[144;152;216] ->(parent+n2w i)%w<>(parent+n2w j)%w).
{ intros j J;apply YfSA;[exact Fr|exact Small|cbn in J;lia|cbn in I,J;lia]. }
destruct(YdfP s t M E)as(nv&N&Bound).
destruct(decide(nv=n2w 0))as[->|NZ].
- destruct(YcNn s t parent ew(proj1 M)N Ev Emp E)as(_&Keep);exact(Keep _ Away).
- pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
pose proof(YWg s parent 216(n2w 0)M Fr Ev ltac:(cbn;auto)R216)as Cap.
assert(Pos:w2n(n2w 0:word 64)<w2n nv).
{ change(w2n(n2w 0:word 64))with 0;destruct(N.eq_dec(w2n nv)0)as[Z|Z];[exfalso;apply NZ;rewrite<-(n2w_w2n nv),Z;reflexivity|lia]. }
assert(Fit:w2n nv+32<dimword 64)by(change(w2n nv<=33806089704+31)in Bound;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydeg s t parent hp nv(n2w 0)(proj1 M)Ev Hp ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)N Cap Pos Fit E)as(_&Span&_&_&_&Keep).
apply Keep;[right;rewrite(frame_offset parent i Fr Small);change(w2n Yy)with scratchStart in Span;lia|exact Away].
Qed.
Definition Yss {F}(s:state 64 F)(parent prev:word 64):=Yl s parent 216=panSem.Word(n2w 0) \/exists rd cp,Yl s parent 144=panSem.Word rd/\Yl s parent 216=panSem.Word cp/\w2n rd+w2n cp<=w2n prev.
Lemma YfSL {F}(s t:state 64 F)(parent prev:word 64):parent_fields s t parent ->Yss s parent prev ->Yss t parent prev.
Proof.
intros P[Z|(rd&cp&A&B&C)];[left;rewrite(P 216 ltac:(cbn;tauto));exact Z|].
right;exists rd,cp;rewrite(P 144 ltac:(cbn;tauto)),(P 216 ltac:(cbn;tauto));auto.
Qed.
Lemma YfSM {F}(s t:state 64 F)(parent prev hp ew:word 64):mapped s ->YF s parent ->YH parent ->Yss s parent prev ->Yn s hp ->w2n hp<=scratchStart ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->evaluate(Yqd,s)=(None,t) ->YfS9 s t parent.
Proof.
intros M Ev Fr[R216|(rd&cp&R144&R216&Old)]Hp Hpl Low Gap Emp E; [|exact(YfSI s t parent prev rd cp hp ew M Ev Fr R144 R216 Old Hp Hpl Low Gap Emp E)].
intros a Ha;destruct(YfSJ parent a Ha)as(i& -> &I).
assert(Small:i<=280)by(cbn in I;lia).
assert(Away:forall j,List.In j[144;152;216] ->(parent+n2w i)%w<>(parent+n2w j)%w).
{ intros j J;apply YfSA;[exact Fr|exact Small|cbn in J;lia|cbn in I,J;lia]. }
destruct(YdfP s t M E)as(nv&N&Bound).
destruct(decide(nv=n2w 0))as[->|NZ].
- destruct(YcNn s t parent ew(proj1 M)N Ev Emp E)as(_&Keep);exact(Keep _ Away).
- pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
pose proof(YWg s parent 216(n2w 0)M Fr Ev ltac:(cbn;auto)R216)as Cap.
assert(Pos:w2n(n2w 0:word 64)<w2n nv).
{ change(w2n(n2w 0:word 64))with 0;destruct(N.eq_dec(w2n nv)0)as[Z|Z];[exfalso;apply NZ;rewrite<-(n2w_w2n nv),Z;reflexivity|lia]. }
assert(Fit:w2n nv+32<dimword 64)by(change(w2n nv<=33806089704+31)in Bound;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydeg s t parent hp nv(n2w 0)(proj1 M)Ev Hp ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)N Cap Pos Fit E)as(_&Span&_&_&_&Keep).
apply Keep;[right;rewrite(frame_offset parent i Fr Small);change(w2n Yy)with scratchStart in Span;lia|exact Away].
Qed.
  Definition pre_names:=Eval vm_compute in call_closure 5000[] (map strlit["rollback_child_access";"incorporate_child_on_error";"credit_state_gas_refund";"set_retdata";"incorporate_child_on_success";"address_to_u256"]).
Definition YfSN f:=existsb(fun g=>bool_decide(g=f))pre_names.
Definition YfSO:=Eval vm_compute in call_closure 5000[] (map strlit["rollback_child_access";"incorporate_child_on_error";"credit_state_gas_refund"]).
Definition YfSP f:=existsb(fun g=>bool_decide(g=f))YfSO.
Definition YfSQ:=map strlit["frame_mem_ptr";"scratch_ptr";"ev";"cur_cont";"evm_empty"].
Definition YPM {F}(s t:state 64 F):=forall k,List.In k YfSQ ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Lemma YfSR:forallb(fun k=>forallb(entry_ok k YfSN)(functions guestAst))YfSQ=true/\ forallb(entry_ok(strlit "heap_ptr")YfSP)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfSS:forallb(fun p=>forallb(fun k=>keeps_key k YfSN p)YfSQ) [YiJ;Yo9;Yqd;Ydt]=true/\ keeps_key(strlit "heap_ptr")YfSP YiJ=true/\keeps_key(strlit "heap_ptr")YfSP Yo9=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma pre_keys {F} p(s t:state 64 F)r:code s=Yi ->List.In p[YiJ;Yo9;Yqd;Ydt] ->evaluate(p,s)=(r,t) ->YPM s t.
Proof.
intros C P E k I;refine(Yao k YfSN _(p,s)C _ r t E).
- exact(proj1(forallb_forall _ _)(proj1 YfSR)k I).
- exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)(proj1 YfSS)p P)k I).
Qed.
Lemma YfST {F} p(s t:state 64 F)r:code s=Yi ->(p=YiJ \/p=Yo9) ->evaluate(p,s)=(r,t) ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr").
Proof.
intros C P E;refine(Yao _ YfSP(proj2 YfSR)(p,s)C _ r t E).
destruct P as[->| ->];[exact(proj1(proj2 YfSS))|exact(proj2(proj2 YfSS))].
Qed.
Lemma YfSU {F}(s u t:state 64 F):YPM s u ->YPM u t ->YPM s t.
Proof. intros A B k I;rewrite(B k I);exact(A k I). Qed.
Lemma YKC {F}(s t:state 64 F)ev:YPM s t ->YF s ev ->YF t ev.
Proof. intros K E;unfold YF;rewrite(K(strlit "ev")ltac:(cbn;tauto));exact E. Qed.
Lemma YfSV {F}(s t:state 64 F)ew:YPM s t ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->FLOOKUP(globals t)(strlit "evm_empty")=Some(ValWord ew).
Proof. intros K E;rewrite(K(strlit "evm_empty")ltac:(cbn;tauto));exact E. Qed.
  Theorem YfSW {F}(ds a c x:state 64 F)(parent prev rd cp hp ew:word 64):mapped ds ->YF ds parent ->YH parent ->Yl ds parent 144=panSem.Word rd ->Yl ds parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->Yn ds hp ->w2n hp<=scratchStart ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew) ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent ->evaluate(Yo9,a)=(None,c) ->evaluate(Yqd,c)=(None,x) ->YfS9 ds x parent/\YPM ds x.
Proof.
intros M Ev Fr R144 R216 Old Hp Hpl Low Gap Emp Roll Pa Acc Ret.
pose proof(YI _ _ _ _ Roll M)as Ma;pose proof(YI _ _ _ _ Acc Ma)as Mc.
pose proof(pre_keys YiJ _ _ _(proj1 M)ltac:(cbn;tauto)Roll)as Ka.
pose proof(pre_keys Yo9 _ _ _(proj1 Ma)ltac:(cbn;tauto)Acc)as Kc.
pose proof(pre_keys Yqd _ _ _(proj1 Mc)ltac:(cbn;tauto)Ret)as Kx.
pose proof(YfSH a c parent None(proj1 Ma)(YKC _ _ _ Ka Ev)Fr Acc)as Pc.
pose proof(YfSE _ _ _ _ Pa Pc)as Pac.
assert(Hc:Yn c hp).
{ unfold Yn;rewrite(YfST Yo9 _ _ _(proj1 Ma)(or_intror eq_refl)Acc),(YfST YiJ _ _ _(proj1 M)(or_introl eq_refl)Roll);exact Hp. }
assert(Ec:YF c parent)by exact(YKC _ _ _(YfSU _ _ _ Ka Kc)Ev).
pose proof(YfSK c x parent prev rd cp hp ew Mc Ec Fr ltac:(rewrite(Pac 144 ltac:(cbn;tauto));exact R144)ltac:(rewrite(Pac 216 ltac:(cbn;tauto));exact R216)Old Hc Hpl Low Gap(YfSV _ _ _(YfSU _ _ _ Ka Kc)Emp)Ret)as Px.
split;[exact(YfSF _ _ _ _(YfSD _ _ _ Pac)Px)|exact(YfSU _ _ _(YfSU _ _ _ Ka Kc)Kx)].
Qed.
  Theorem YfSX {F}(ds a x:state 64 F)(parent prev rd cp hp ew:word 64):mapped ds ->YF ds parent ->YH parent ->Yl ds parent 144=panSem.Word rd ->Yl ds parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew) ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent ->Yn a hp ->w2n hp<=scratchStart ->evaluate(Yqd,a)=(None,x) ->YfS9 ds x parent/\YPM ds x.
Proof.
intros M Ev Fr R144 R216 Old Low Gap Emp Merge Pa Hp Hpl Ret.
pose proof(YI _ _ _ _ Merge M)as Ma.
pose proof(pre_keys Ydt _ _ _(proj1 M)ltac:(cbn;tauto)Merge)as Ka.
pose proof(pre_keys Yqd _ _ _(proj1 Ma)ltac:(cbn;tauto)Ret)as Kx.
pose proof(YfSK a x parent prev rd cp hp ew Ma(YKC _ _ _ Ka Ev)Fr ltac:(rewrite(Pa 144 ltac:(cbn;tauto));exact R144)ltac:(rewrite(Pa 216 ltac:(cbn;tauto));exact R216)Old Hp Hpl Low Gap(YfSV _ _ _ Ka Emp)Ret)as Px.
split;[exact(YfSF _ _ _ _(YfSD _ _ _ Pa)Px)|exact(YfSU _ _ _ Ka Kx)].
Qed.
  Lemma YfSY {F}(s t:state 64 F)ev:YfS9 s t ev ->YPM s t ->Yhs s ev ->Yhs t ev.
Proof.
intros W K(base&sp&cap&fp&top&C8&C16&C232&Rest).
assert(Fp:FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr"))by(apply K;cbn;tauto).
assert(Sp:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr"))by(apply K;cbn;tauto).
exists base,sp,cap,fp,top;unfold Yl in*;rewrite !W by(unfold hcell,YdIR;tauto);rewrite Fp,Sp;auto.
Qed.
Corollary YfSZ {F}(ds x:state 64 F)parent:Yhs ds parent ->YfS9 ds x parent ->YPM ds x ->Yhs x parent/\Yd95 x parent.
Proof. intros P W K;pose proof(YfSY ds x parent W K P)as Px;exact(conj Px(Yd9D x parent Px)). Qed.
Lemma YfSa {F}(ds x:state 64 F)parent rec:Ya9 ds parent rec ->YfS9 ds x parent ->YPM ds x ->Ya9 x parent rec.
Proof.
intros(Ev&Cur& (w&Emp) &P)W K;split;[exact(YKC _ _ _ K Ev)|split;[|split;[exists w;exact(YfSV _ _ _ K Emp)|exact(YfSY _ _ _ W K P)]]].
rewrite(K(strlit "cur_cont")ltac:(cbn;tauto));exact Cur.
Qed.
  Lemma YfSb ev i:Yn8 i ->hcell ev(ev+n2w i)%w.
Proof. intros[->|[->| ->]];unfold hcell,YdIR;tauto. Qed.
Theorem YfSc {F}(ds a c x:state 64 F)(parent prev hp ew:word 64):mapped ds ->YF ds parent ->YH parent ->Yss ds parent prev ->Yn ds hp ->w2n hp<=scratchStart ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew) ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent ->evaluate(Yo9,a)=(None,c) ->evaluate(Yqd,c)=(None,x) ->YfS9 ds x parent/\YPM ds x.
Proof.
intros M Ev Fr Room Hp Hpl Low Gap Emp Roll Pa Acc Ret.
pose proof(YI _ _ _ _ Roll M)as Ma;pose proof(YI _ _ _ _ Acc Ma)as Mc.
pose proof(pre_keys YiJ _ _ _(proj1 M)ltac:(cbn;tauto)Roll)as Ka.
pose proof(pre_keys Yo9 _ _ _(proj1 Ma)ltac:(cbn;tauto)Acc)as Kc.
pose proof(pre_keys Yqd _ _ _(proj1 Mc)ltac:(cbn;tauto)Ret)as Kx.
pose proof(YfSH a c parent None(proj1 Ma)(YKC _ _ _ Ka Ev)Fr Acc)as Pc.
pose proof(YfSE _ _ _ _ Pa Pc)as Pac.
assert(Hc:Yn c hp).
{ unfold Yn;rewrite(YfST Yo9 _ _ _(proj1 Ma)(or_intror eq_refl)Acc),(YfST YiJ _ _ _(proj1 M)(or_introl eq_refl)Roll);exact Hp. }
assert(Ec:YF c parent)by exact(YKC _ _ _(YfSU _ _ _ Ka Kc)Ev).
pose proof(YfSM c x parent prev hp ew Mc Ec Fr(YfSL _ _ _ _ Pac Room)Hc Hpl Low Gap(YfSV _ _ _(YfSU _ _ _ Ka Kc)Emp)Ret)as Px.
split;[exact(YfSF _ _ _ _(YfSD _ _ _ Pac)Px)|exact(YfSU _ _ _(YfSU _ _ _ Ka Kc)Kx)].
Qed.
Theorem YfSd {F}(ds a x:state 64 F)(parent prev hp ew:word 64):mapped ds ->YF ds parent ->YH parent ->Yss ds parent prev ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew) ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent ->Yn a hp ->w2n hp<=scratchStart ->evaluate(Yqd,a)=(None,x) ->YfS9 ds x parent/\YPM ds x.
Proof.
intros M Ev Fr Room Low Gap Emp Merge Pa Hp Hpl Ret.
pose proof(YI _ _ _ _ Merge M)as Ma.
pose proof(pre_keys Ydt _ _ _(proj1 M)ltac:(cbn;tauto)Merge)as Ka.
pose proof(pre_keys Yqd _ _ _(proj1 Ma)ltac:(cbn;tauto)Ret)as Kx.
pose proof(YfSM a x parent prev hp ew Ma(YKC _ _ _ Ka Ev)Fr(YfSL _ _ _ _ Pa Room)Hp Hpl Low Gap(YfSV _ _ _ Ka Emp)Ret)as Px.
split;[exact(YfSF _ _ _ _(YfSD _ _ _ Pa)Px)|exact(YfSU _ _ _ Ka Kx)].
Qed.
Theorem YfSe {F}(ds s:state 64 F)(parent rec prev hp:word 64):mapped ds ->YH parent ->Ya9 ds parent rec ->Yss ds parent prev ->Yn ds hp ->w2n hp<=scratchStart ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent -> (forall a,evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent) ->evaluate(YjW,ds)=(None,s) ->forall i,Yn8 i ->Yl s parent i=Yl ds parent i.
Proof.
intros M Fr Start Room Hp Hpl Low Gap Roll Run.
pose proof Start as(Ev&_& (ew&Emp) &_).
rewrite failed_message_code in Run.
destruct(Ya5 _ _ _ _ Run)as(a&Ra&Run1);destruct(Ya5 _ _ _ _ Run1)as(b&Rb&Run2).
destruct(Ya5 _ _ _ _ Run2)as(c&Rc&Run3);rewrite failed_result_shape in Run3.
destruct(Ya5 _ _ _ _ Run3)as(x&Rx&Push).
assert(Acc:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Rb;exact Rc. }
destruct(YfSc ds a c x parent prev hp ew M Ev Fr Room Hp Hpl Low Gap Emp Ra(Roll a Ra)Acc Rx)as(W&K).
pose proof(YI _ _ _ _ Rx(YI _ _ _ _ Acc(YI _ _ _ _ Ra M)))as Mx.
change(evaluate(discard "stack_push"[Y1K 0],x)=(None,s))in Push.
destruct(Yf6k x s _ parent rec None Mx Fr(YfSa _ _ _ _ Start W K)Push(or_introl eq_refl))as(Fields&_).
intros i I;rewrite(Fields i I);exact(W _(YfSb parent i I)).
Qed.
Theorem YfSf {F}(ds s:state 64 F)(parent rec prev:word 64):mapped ds ->YH parent ->Ya9 ds parent rec ->Yss ds parent prev ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent -> (forall a,evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp,Yn a hp/\w2n hp<=scratchStart) ->evaluate(YlG,ds)=(None,s) ->forall i,Yn8 i ->Yl s parent i=Yl ds parent i.
Proof.
intros M Fr Start Room Low Gap Merge Run.
pose proof Start as(Ev&_& (ew&Emp) &_).
unfold YlG in Run.
destruct(Ya5 _ _ _ _ Run)as(a&Ra&Run1);rewrite returned_result_shape in Run1.
destruct(Ya5 _ _ _ _ Run1)as(x&Rx&Push).
destruct(Merge a Ra)as(Pa&hp&Hp&Hpl).
destruct(YfSd ds a x parent prev hp ew M Ev Fr Room Low Gap Emp Ra Pa Hp Hpl Rx)as(W&K).
pose proof(YI _ _ _ _ Rx(YI _ _ _ _ Ra M))as Mx.
change(evaluate(discard "stack_push"[Y1K 1],x)=(None,s))in Push.
destruct(Yf6k x s _ parent rec None Mx Fr(YfSa _ _ _ _ Start W K)Push(or_introl eq_refl))as(Fields&_).
intros i I;rewrite(Fields i I);exact(W _(YfSb parent i I)).
Qed.
Lemma YfSg {F}(s t:state 64 F)(parent prev:word 64):memory t=memory s ->Yss s parent prev ->Yss t parent prev.
Proof. intros Mm R;unfold Yss,Yl in*;rewrite Mm;exact R. Qed.
End Qtl.
Module Q4H.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qam Qap Qab QdH QZ.
Import asm.
Import QmZ QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qbe Qam QU Qap QZ Qa7 Qaa QT QnC QQ.
Import Parameters SourceSemantics.
Import QaZ.
Import QQ Qab Q4b QP5.
Import SourceAllocation.
Import QE1 Qbv Qey Qs7 Qab Qnc QaG QbAp QaQ Qbu Qaa Qap QZ Qag QpW Qam Que.
Import extra.
Import alist.
Import Que Q8e Qbv QbAp Qcu Q3y QZ Qbr.
Import QvD QoL FrameIterationWork QtL.
Open Scope N_scope.
  Import QpW Qnc Qa4 Qag QT.
    Import QAJ QvD QzB.
  Import QSh Qal5 Qbr.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YtP)Yzh=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem copy_reserved {F}(s t:state 64 F)root stack ev rec tail tl bs tx msg fence first:mapped s ->nested_frames root stack((ev,rec)::tail) ->Ykn ev rec tl ->Yyr s scratchStart(w2n ev) ->Qal5.output_window s rec ->evaluate(YtP,s)=(None,t) ->Ycx s bs tx msg fence first((ev,rec)::tail) -> (exists tab,Yl s ev 136=panSem.Word tab/\w2n rec+104<=w2n tab/\w2n tab+88<=w2n ev) -> (forall q qr,List.In(q,qr)tail ->exists tab,Yl s q 136=panSem.Word tab/\w2n ev+280<=w2n tab/\w2n tab+88<=w2n q) ->Ycx t bs tx msg fence first((ev,rec)::tail) /\Yl t ev 136=Yl s ev 136/\ (forall q qr,List.In(q,qr)tail ->Yl t q 136=Yl s q 136).
Proof.
intros M N Geo Range W Run(owns&Rt&Res)HeadP HeadO.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
pose proof(YdeT s t scratchStart(w2n ev)(proj1 M)ltac:(change(dimword 64)with 18446744073709551616;lia)Range Run)as K1.
pose proof(Qal5.copied_message_output s t ev rec tl(proj1 M)Geo W Run)as K2.
assert(HK:forall a,w2n a+8<=scratchStart \/w2n rec<=w2n a ->memory t a=memory s a)by(intros a[A|A];[apply K1;left;exact A|exact(K2 a A)]).
assert(Keys:forall k,List.In k Yzh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbU _ _(YbM _ 8)_((proj1(forallb_forall _ _))copy_registered _ Kk)s t _(proj1 M)Run). }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(KP:Yl t ev 136=Yl s ev 136)by(unfold Yl;apply HK;right;rewrite Off by lia;lia).
assert(KO:forall q qr,List.In(q,qr)tail ->Yl t q 136=Yl s q 136).
{ intros q qr I;destruct(HeadO q qr I)as(tab&T&L1&L2).
destruct(Ymh _ _ _ _ _ N q qr I)as(Hr&Fq);pose proof Fq as(Pq&Rq&_);change scratchEnd with 2965299200 in Rq.
assert(W136:w2n(q+n2w 136)%w=w2n q+136)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
unfold Yl;apply HK;right;rewrite W136;lia. }
split;[|exact(conj KP KO)].
exists owns;split.
- exact(Yji s t bs tx msg fence first owns Rt Dom Be Keys(fun a A=>HK a(or_introl A))).
- intros p q I b len Seg.
destruct I as[E|I].
+injection E as E1 E2;subst p q.
destruct HeadP as(tab&T&L1&L2).
apply(Res ev rec(or_introl eq_refl)b len);apply(YDb s t ev tab b len T);[|intros i Ii|exact Seg].
*apply HK;right;rewrite Off by lia;lia.
*assert(Wt:w2n(tab+n2w i)%w=w2n tab+i)by(apply Yq;cbn in Ii;change(dimword 64)with 18446744073709551616 in*;intuition lia).
apply HK;right;rewrite Wt;lia.
+destruct(HeadO p q I)as(tab&T&L1&L2).
destruct(Ymh _ _ _ _ _ N p q I)as(Hr&Fq);pose proof Fq as(Pq&Rq&_);change scratchEnd with 2965299200 in Rq.
apply(Res p q(or_intror I)b len);apply(YDb s t p tab b len T);[|intros i Ii|exact Seg].
*assert(W136:w2n(p+n2w 136)%w=w2n p+136)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
apply HK;right;rewrite W136;lia.
*assert(Wt:w2n(tab+n2w i)%w=w2n tab+i)by(apply Yq;cbn in Ii;change(dimword 64)with 18446744073709551616 in*;intuition lia).
apply HK;right;rewrite Wt;lia.
Qed.
Import QbI.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yj3)Yzh=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_writes_checked:YqZ Yj3=true.
Proof. vm_compute;reflexivity. Qed.
            Import Q9U QdU Qbv.
  Definition buffer_below_rec {F}(s:state 64 F)(ev rec:word 64):=scratchStart<=w2n(load_table(memory s)ev 24) /\w2n(load_table(memory s)ev 32)<=w2n(load_table(memory s)ev 40) /\ w2n(load_table(memory s)ev 24)+w2n(load_table(memory s)ev 40)<=w2n rec.
Lemma YfSh {F}(s t:state 64 F)(ev rec:word 64): (forall i,Yn8 i ->Yl t ev i=Yl s ev i) ->buffer_below_rec s ev rec ->buffer_below_rec t ev rec.
Proof.
intros K;unfold buffer_below_rec,load_table;unfold Yl in K.
rewrite(K 24 ltac:(left;reflexivity)),(K 32 ltac:(right;left;reflexivity)),(K 40 ltac:(right;right;reflexivity));exact(fun H=>H).
Qed.
  Lemma YfSi {F}(s:state 64 F)(ev rec:word 64)size off base:YF s ev ->buffer_below_rec s ev rec ->eval s(Ybc(strlit "ev")24)=Some(ValWord base) ->Ya s(strlit "out_start")off ->Ya s(strlit "out_size")size ->w2n off+w2n size<=w2n(load_table(memory s)ev 32) ->Yyr s scratchStart(w2n rec).
Proof.
intros Ev(Lo&Len&Hi)Read Off Size Fits.
assert(Base:load_table(memory s)ev 24=base).
{ unfold Ybc in Read;cbn[eval]in Read;rewrite(YdQ s _ ev 24 Ev)in Read.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;try discriminate Read.
unfold load_table;destruct(memory s(ev+n2w 24)%w);injection Read as<-;reflexivity. }
rewrite Base in Lo,Hi;exists size;split;[exact Size|intros len _;right;exists base,off;split;[exact Read|split;[exact Off|]]].
assert(Sum:w2n(base+off)%w=w2n base+w2n off)by(unfold word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt rec);lia]).
rewrite Sum;lia.
Qed.
Import Qc9 Qco.
      Lemma YfSj {F}(v:state 64 F)(parent rec:word 64)size off:mapped v ->YH parent ->YF v parent ->buffer_below_rec v parent rec ->Ya v(strlit "out_size")size ->Ya v(strlit "out_start")off -> (size=n2w 0 \/eval v(YlN 128)=Some(ValWord(n2w 0)) \/w2n off+w2n size<=w2n(load_table(memory v)parent 32)) ->Yyr v scratchStart(w2n rec).
Proof.
intros M Fr Ev Below Sz Off[Z|[Z|Fit]].
- exact(YdfH v size rec Sz(or_introl Z)).
- exact(YdfH v size rec Sz(or_intror Z)).
- apply(YfSi v parent rec size off(load_table(memory v)parent 24)Ev Below);[|exact Off|exact Sz|exact Fit].
exact(Yfl v parent 24 _ Ev(Ycr v parent 24 M Fr ltac:(lia)eq_refl)(Ybx v parent 24)).
Qed.
  Import Qag Qcu QaG.
Local Example arms_keep_ev:keeps_key(strlit "ev")YnL YjW=true/\keeps_key(strlit "ev")YnL YlG=true.
Proof. vm_compute;split;reflexivity. Qed.
      End Q4H.
Module QuE.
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
Import Qa7 QEx Qvj QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qa3.
Import SourceSemantics.
Import Qbu Qa2 Qap.
  Lemma YfSk root stack ev rec tail:nested_frames root stack((ev,rec)::tail) ->YH ev/\w2n rec+104<=w2n ev.
Proof. intros N;inversion N;subst;auto. Qed.
Lemma spill_head {F}(s:state 64 F)ev rec l:spill_chain s ev rec l ->exists tail,l=(ev,rec)::tail.
Proof. intros C;inversion C;subst;eauto. Qed.
End QuE.
Module Q1A.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ Qa3 FrameIterationWork Qbp Qcs Qow Qkz Qab QN QT QaX QaH QZ QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qap QgV.
Import lemmas.
Import Qes QCG QuB QDP Qa2 Qbu.
Lemma YfSl {F}(s t:state 64 F)child parent prev tail:Yhs s child ->w2n child<=w2n parent ->YfEY(memory s)parent prev tail=true -> (forall off,List.In off[8;16;232] ->Yl t parent off=Yl s parent off) -> (forall key,List.In key[strlit "scratch_ptr";strlit "frame_mem_ptr"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->Yhs t parent/\ Yjb t parent.
Proof.
intros(_&_&_&fp&top&_&_&_&_&_&_&_&T&Fp&Low&Order&Hi)Above Park Cells Globals.
unfold YfEY in Park;apply Bool.andb_true_iff in Park as[Park Base];apply N.leb_le in Base.
destruct(proj1(YcOH s parent prev tail)Park)as[(base&sp&cap&B&S&C&_&End&_)Fit].
change(scratchStart<=w2n(theWord(Yl s parent 8)))in Base;rewrite B in Base.
unfold Yjb,Ybw in*;rewrite S,C in Fit;rewrite !Cells by(cbn;auto);rewrite S,C.
split;[|exact Fit];exists base,sp,cap,fp,top;rewrite !Cells by(cbn;auto);rewrite !Globals by(cbn;auto).
repeat split;try assumption;lia.
Qed.
End Q1A.
Module QbEY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa4 Qbc QaQ Qap Qaa QZ QaG QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ Qag ProtectedGlobal Qae Qad QY.
Import QZ Qaa Qfx Qgu Qak QbK Qaq QaV Qac Qaf QgH QaF Qay Qao Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import Qadc Qdx QMy Qct QtD QwK Qvj Qgp.
Import SourceSemantics.
Import QyX QbCp QbCT QBq QeI Qmf QrV Qah Qaw Qag QbDO.
  Theorem YfSm input ctxt s0 k wide s t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(arithmetic_kernel wide)s ->evaluate(arithmetic_kernel wide,s)=(r,t) ->Yah r ->globals t=globals s/\exists ws,FLOOKUP(globals s)Yiu=Some(ValWord ws) /\w2n ws+640<=scratchStart/\ forall a,w2n ws+640<=w2n a ->memory t a=memory s a.
Proof.
intros D start At Run Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Ydt0 start s YfKm _ M(Yaa _ _ _ D)(YHD _ _ D)arithmetic_head_checked(YfKn wide)At)as(ws&_&Ws&hp&_&Fit&Hi).
split.
- apply fmap_eq_flookup;intro key.
exact(YbU key _(YbM key 8)(arithmetic_kernel wide)ltac:(destruct wide;vm_compute;reflexivity)s t r C Run).
- exists ws;split;[exact Ws|split;[change(w2n Yy)with scratchStart in Hi;lia|]].
intros a Fits;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+destruct wide;[exact(YfI0 false start s t ws a rv M At Ws Fits Run)|exact(YfI0 true start s t ws a rv M At Ws Fits Run)|exact(YfIt start s t ws a rv M At Ws Fits Run)|exact(YePI start s t ws rv M At Ws Run a Fits)].
+change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Ylq _(YkU 14)(arithmetic_kernel wide)ltac:(destruct wide;vm_compute;reflexivity)s t _ C Run).
Qed.
Import QbCW Qfp Qkh QbDI QdX QfP Qb1 QeI Qgz QDZ QaF.
  Lemma YfSn input ctxt s0 k(s:state 64 HostMemory.HostMemory)ev rec a v ws site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YH ev ->w2n rec+104<=w2n ev ->Yna ev rec a ->FLOOKUP(globals s)Yiu=Some(ValWord ws) ->w2n ws+640<=w2n a ->division_boundary f=true ->YJ site f args ->YcR Yz s(fun x=>cellP x ev rec a v)site f args.
Proof.
intros D start Root Fr Gap Cls Ws Fa B Here.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
unfold division_boundary in B;repeat rewrite orb_true_iff in B;destruct B as[[Stack|Div]|Mul].
- exact(YD9 Yz s ev rec a v Ms Fr Gap Cls site f args Stack Here).
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(Yh guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_divmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfSm input ctxt s0 k divide_words _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yiu YNl Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Ba&Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(YfKF x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YH8 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YH8 x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+rewrite(Keep a Fa);exact Old.
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_mulmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfSm input ctxt s0 k multiply_mod _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yiu YNl Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Ba&Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(YfKF x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YH8 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YH8 x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+rewrite(Keep a Fa);exact Old.
Qed.
  Theorem YfSo input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec a ws op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YfI4 op=true ->eval s Yar=Some(ValWord op) ->YH ev ->w2n rec+104<=w2n ev ->Yna ev rec a ->Yfq ev rec a ->FLOOKUP(globals s)Yiu=Some(ValWord ws) ->w2n ws+640<=w2n a ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Check Fetch Fr Gap Cls Hand Ws Fa Live Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>cellP x ev rec a(memory s a)).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(cellP_data x y ev rec a(memory s a)Eq)).
set(en:=Ya2 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->P z).
{ intros z r Body Good.
unfold YfI4,Yyl in Check;destruct(Ygr op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(Yjn Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(YH3 _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(Yl2 _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
refine(YvW Yz s P Transport _(Yqm _ _ P Transport division_boundary(fun site f args B H=>YfSn input ctxt s0 k s ev rec a(memory s a)ws site f args D Root Fr Gap Cls Ws Fa B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction. }
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t op kk(proj1 Ms)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(Ypr entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.
Lemma YfSp input ctxt s0 k(s:state 64 HostMemory.HostMemory)ev rec l ws site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)Yiu=Some(ValWord ws) ->division_boundary f=true ->YJ site f args ->YcR Yz s(fun x=>placeP x ev rec l)site f args.
Proof.
intros D start Root Fr Gap Ws B Here.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
unfold division_boundary in B;repeat rewrite orb_true_iff in B;destruct B as[[Stack|Div]|Mul].
- exact(Y8o Yz s ev rec l Ms Fr Gap site f args Stack Here).
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(Yh guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_divmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfSm input ctxt s0 k divide_words _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yiu YNl Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Pl&L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(YfKF x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YH8 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YH8 x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+rewrite(YH8 x z ev Fr K 88 ltac:(lia));exact L88.
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_mulmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfSm input ctxt s0 k multiply_mod _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yiu YNl Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Pl&L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(YfKF x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YH8 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YH8 x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+rewrite(YH8 x z ev Fr K 88 ltac:(lia));exact L88.
Qed.
Theorem YfSq input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec l ws op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YfI4 op=true ->eval s Yar=Some(ValWord op) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)Yiu=Some(ValWord ws) ->placeP s ev rec l ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Check Fetch Fr Gap Ws Live Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>placeP x ev rec l).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(placeP_data x y ev rec l Eq)).
set(en:=Ya2 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->P z).
{ intros z r Body Good.
unfold YfI4,Yyl in Check;destruct(Ygr op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(Yjn Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(YH3 _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(Yl2 _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
refine(YvW Yz s P Transport _(Yqm _ _ P Transport division_boundary(fun site f args B H=>YfSp input ctxt s0 k s ev rec l ws site f args D Root Fr Gap Ws B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction. }
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t op kk(proj1 Ms)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Lxz);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(Ypr entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(YeG u t ev rec(f_equal(@Yx _)End)(YdzT entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yl;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Import QAx Qlh QaR Qey QdM QeY Qbu QMI.
  Theorem YfSr input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->YfI4 op=true ->Y1V op=true ->eval a Yar=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) -> (forall owns,Y7 a bs tx msg fence first owns ->Y7 out bs tx msg fence first owns) ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Ycx out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Check Priced Fetch M N Live Call Tables C.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
destruct(Y99 input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof C as(owns&Rt&_).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
rewrite Bs in B;injection B as<-.
change(w2n Yy)with scratchStart in Hi.
apply(YfLL a out root stack ev rec tail l bs tx msg fence first N Live Tables).
- exact(proj2(YWI input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call)).
- intros x Sa Cls Ne0 Hand Ba.
exact(YfSo input ctxt s0 k a out ev rec x ws op D Site Check Fetch Fe Gap Cls Hand W ltac:(lia)(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
Import QyX QBq QeI Qmf QQ QG QN QT Qah Qaw QJ Qae Qad.
Import Parameters.
Import QQ7 QMy Qgu Qfx QtD Qct Qa4 QrV Qgz QZ Qap Qaa QbK Qac QY Qab Qaj Qao Qak QU Qag ProtectedGlobal QaG QaF FrameIterationWork Qaf QaV Qbc Qat Qaq.
  Theorem YfSs input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec op ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YfI4 op=true ->eval s Yar=Some(ValWord op) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 s ev rec ->FLOOKUP(globals s)Yiu=Some(ValWord ws) ->evaluate(Yz,s)=(None,t) ->Ya9 t ev rec/\(forall k,List.In k Yjt ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n ws+640<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start Site Check Fetch Fr Rec Gap St Ws Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(Ye1x s t ev rec _(w2n ws+640)Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(Yjn Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as At.
set(P:=fun x=>Ye1v s x ev rec(w2n ws+640)).
intros z r Run Good.
refine(Yd94 Yz s P(fun x y D0 _ _=>Ye1w s x y ev rec(w2n ws+640)D0)division_boundary _ Ms 5 op(Ya2 s op)z r Check eq_refl At(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Run Good).
intros site f args B Here x p ls rt o u Visit(Sx&Kx&Wx)Enter Body Flow.
unfold division_boundary in B;repeat rewrite orb_true_iff in B;destruct B as[[Basic|Div]|Mul].
- destruct(YDF Yz s x ev rec Ms Fr site f args Basic Here x p ls rt o u Visit(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su&Ku&Wu).
exact(conj Su(conj(fun k0 I=>eq_trans(Ku k0 I)(Kx k0 I))(fun a A B0=>eq_trans(Wu a B0)(Wx a A B0)))).
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(Yh guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Inside:reached Yz s(Yh guestFn_u256_divmod)en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YfSm input ctxt s0 k divide_words en u o D(reached_trans _ _ _ _ _ _ Site Inside)Body Flow)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key Yiu YNl Yz=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
assert(Field:forall off,off<=232 ->Yl u ev off=Yl x ev off).
{ intros off H;unfold Yl;apply Keep;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B0&H&Cap&Rest).
split.
+split;[unfold YF in*;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Gx;exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Inside:reached Yz s(Yh guestFn_u256_mulmod)en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YfSm input ctxt s0 k multiply_mod en u o D(reached_trans _ _ _ _ _ _ Site Inside)Body Flow)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key Yiu YNl Yz=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
assert(Field:forall off,off<=232 ->Yl u ev off=Yl x ev off).
{ intros off H;unfold Yl;apply Keep;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B0&H&Cap&Rest).
split.
+split;[unfold YF in*;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Gx;exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
Qed.
Import QVS QBh QfB QV8 Qmi Qau Qgb.
  Theorem YfSt input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->YfI4 op=true ->Y1V op=true ->eval a Yar=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Site Check Priced Fetch M N Live C Call.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
destruct(Y99 input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
rewrite Bs in B;injection B as<-.
change(w2n Yy)with scratchStart in Hi.
destruct(YfSq input ctxt s0 k a out ev rec l ws op D Site Check Fetch Fe Gap W(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfSs input ctxt s0 k a out ev rec op ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_&Keys&Wint).
pose proof(proj2(YWI input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YvG a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
  assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->YeY a p b len ->forall x,YD b len x ->w2n ws+640<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YEa a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YfC a ev rec Act)|exact(YfC a p r(Tl p r I))]).
destruct(YJt a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
unfold YD in Cw;split;lia. }
apply(YV8 a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YAd a ev rec hp x(YfC a ev rec Act)Fe Hp A)as[X|X].
+destruct(YLi a ev rec hp x(YfC a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
+pose proof(YVg a ev rec base(w2n cap)hp(YfC a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]]; [rewrite Off in X by(cbn in I;intuition lia);lia| |];apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
assert(Cls:Yna ev rec x).
{ split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition. }
assert(Hd:Yfq ev rec x)by(split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]).
exact(YfSo input ctxt s0 k a out ev rec x ws op D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
Qed.
Import Q4X QkM Q9Y Qbh.
  Lemma YfSu {F}(s t:state 64 F)bs tx msg fence first owns P lo:Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first P ->P(n2w 88)(w2n bs+80-88) ->lo<=w2n bs ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall hp,Yn s hp ->forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros Ro Rp Pfx Low Kh BG TG Dom Be Keep.
pose proof(YrV s bs tx msg fence first owns P Ro Rp)as RU.
pose proof RU as(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Rest).
apply(Yen t bs tx msg fence first(fun b len=>owns b len \/P b len)owns(fun b len O=>or_introl O)).
apply(YexI s t bs tx msg fence first hp hp _ RU H); [unfold Yn in*;rewrite Kh;exact H|exact A|lia|exact BG|exact TG|exact Dom|exact Be|].
intros old fresh warm B T W Gr a[C|[C|[C|(r&b&len&I&S&Cell)]]];apply(Keep hp H);unfold YD in*;try lia.
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Stride&Live);destruct(YcE s hp _ _ _ _ Live Base Stride b len S)as(L&Size&End);try lia.
all:pose proof(proj2(proj1 Gr r I)(n2w 88)(w2n bs+80-88)b len(or_intror Pfx)S)as Away;unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
  Theorem YfSv input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->YfI4 op=true ->Y1V op=true ->eval a Yar=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) -> (exists P,Y7 a bs tx msg fence first P/\P(n2w 88)(w2n bs+80-88)) ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Ycx out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Check Priced Fetch M N Live Call(P&Rp&Pfx)C.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcS a ev rec Sx)as Low.
destruct(Y99 input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in B;injection B as<-.
destruct(YfSs input ctxt s0 k a out ev rec op ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
apply(YfSr input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first D Site Check Priced Fetch M N Live Call);[|exact C].
intros owns Ro.
pose proof Ro as(h&_&_&_&H&_&Hi&_).
change(w2n Yy)with scratchStart in Hi.
apply(YfSu a out bs tx msg fence first owns P(w2n ws+640)Ro Rp Pfx Fit); [apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be|].
intros hp Hp x X Y;unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-;exact(Wint x X ltac:(lia)).
Qed.
End QbEY.
Module QVr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QaF Qay Qao.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qct Qcm Qa7 QEx Qvj Qb1 QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QG QaP Qa3.
Import SourceSemantics.
Import QR7 QmM QbDQ QfQ Qge QOs QbDd.
Example tload_nullary_route: (exists cost,Ygr(n2w 92)dispatcher=Some(cost,Some(Ykv(strlit "op_tload")))) /\ FLOOKUP Yi(strlit "op_tload")=Some([],(Yh guestFn_op_tload,One)).
Proof. split;[vm_compute;eexists;reflexivity|vm_compute;reflexivity]. Qed.
Theorem YfSw input ctxt s0 k s t ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 92)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(Yz,s)=(None,t) ->YdX s t ev rec.
Proof.
intros D start;destruct tload_nullary_route as(R&Fn).
intros Site Fetch M Fr Gap;exact(YfLB input ctxt s0 k s t ev rec _ _ _ D R Fn(YfM0 input ctxt s0 k s ev rec D Fr Gap)Site Fetch M Fr Gap).
Qed.
Theorem YfSx input ctxt s0 k b price s t j ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YR s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some j ->~YbS s t j ->w2n b=92 ->YH ev ->Ya9 s ev rec ->Ytx s t(opcode_returned b price) ->spendable t ev+1<=spendable s ev.
Proof.
intros D start At Run Work Other Byte Fr;destruct tload_nullary_route as(Route&Fn).
assert(R:exists cost,Ygr(w2w b:word 64)dispatcher=Some(cost,Some(Ykv(strlit "op_tload")))).
{ change(w2w b:word 64)with(n2w(w2n b):word 64);rewrite Byte;exact Route. }
apply(YfL8 input ctxt s0 k b price s t j ev rec _ _ D At Run Work Other R Fn);[|exact Fr].
intros x u rv Reach M St E;pose proof(YfM1 input ctxt s0 k x u ev rec rv D Reach M Fr St E);lia.
Qed.
End QVr.
Module QbEZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QZ QaG QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ Qag ProtectedGlobal Qae Qad QY.
Import QZ Qaa Qfx Qgu Qak QbK Qaq Qba QaV Qac Qaf Qfa QgH QbQ QaF Qay Qao Qbo Qaj Qbe Qa7 QMy QtD Qct.
Import SourceSemantics.
Import Qzo.
Import FrameIterationWork.
Import Qdx Qfx Qgu QFX QdX Qct Qa7 QEx Qvj QwK Qkz Qa2 Qbu QPT Qgp Qj5 QeY Qbp QG Qaf QaP Qah Qa3 QR7 Qvr Qx8 Qgz Qvx QDZ QbK QOs QbDI Qfp Qkh.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.
Import QVS QbDd QVr QbDc QbDb Qzo.
  Lemma YfSy input ctxt s0 k ev rec a v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YH ev ->w2n rec+104<=w2n ev ->Yna ev rec a ->scratchStart<=w2n a ->Yez QG.entry_call start(fun x=>cellP x ev rec a v)(Yh guestFn_op_tload).
Proof.
intros D start Fr Gap Cls Sa;set(P:=fun x=>cellP x ev rec a v).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Same:forall x y,Yx y=Yx x ->P x ->P y)by(intros x y E;exact(cellP_data x y ev rec a v E)).
assert(Ord:forall p,Yeo(effect_function YcN 2)p=true ->Yez QG.entry_call start P p).
{ intros p Ch x r y At L E Fl;exact(Y56 p x y ev rec 2 r a v Ch(path_mapped _ _ _ _ M At)Fr Gap Cls L E Fl). }
assert(Scr:forall x y,globals y=globals x ->(forall b,scratchStart<=w2n b ->memory y b=memory x b) ->P x ->P y).
{ intros x y G K(W&Ba&Old).
split;[exact(proj1(YfKF x x y ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
- intros base cap Bb Cb;rewrite(YH8 x y ev Fr K 8 ltac:(lia))in Bb;rewrite(YH8 x y ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
- rewrite K by exact Sa;exact Old. }
apply YbNG;[exact Same| |].
- apply(YD9 _ start ev rec a v M Fr Gap Cls _(strlit "stack_pop")[]eq_refl);split;reflexivity.
- apply YbND.
+apply Ord;vm_compute;reflexivity.
+refine(YfLz input ctxt s0 k P D Same _ _).
*intros x y(G&H);exact(Scr x y G H).
*intros x Mx site f args Sel Here;apply existsb_exists in Sel as(key&Member&Id);apply bool_decide_spec in Id;subst key.
apply(YD9 YfLq x ev rec a v Mx Fr Gap Cls site f args);[destruct Member as[<-|[<-|[<-|[]]]];reflexivity|exact Here].
Qed.
Lemma YfSz input ctxt s0 k ev rec l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YH ev ->w2n rec+104<=w2n ev ->Yez QG.entry_call start(fun x=>placeP x ev rec l)(Yh guestFn_op_tload).
Proof.
intros D start Fr Gap;set(P:=fun x=>placeP x ev rec l).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Same:forall x y,Yx y=Yx x ->P x ->P y)by(intros x y E;exact(placeP_data x y ev rec l E)).
assert(Ord:forall p,Yeo(effect_function YcN 2)p=true ->Yez QG.entry_call start P p).
{ intros p Ch x r y At(W&Pl&L88)E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(Y3a p x y ev rec 2 r Ch Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Fl)|].
exact(Yf9X p x y ev rec l 2 r Ch Mx Fr Gap W Pl L88 E Fl). }
assert(Scr:forall x y,globals y=globals x ->(forall b,scratchStart<=w2n b ->memory y b=memory x b) ->P x ->P y).
{ intros x y G K(W&Pl&L88).
assert(Sl:forall i,i<=232 ->Yl y ev i=Yl x ev i)by exact(YH8 x y ev Fr K).
split;[exact(proj1(YfKF x x y ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
- intros base cap Bb Cb;rewrite Sl in Bb,Cb by lia;exact(Pl base cap Bb Cb).
- rewrite Sl by lia;exact L88. }
apply YbNG;[exact Same| |].
- apply(Y8o _ start ev rec l M Fr Gap _(strlit "stack_pop")[]eq_refl);split;reflexivity.
- apply YbND.
+apply Ord;vm_compute;reflexivity.
+refine(YfLz input ctxt s0 k P D Same _ _).
*intros x y(G&H);exact(Scr x y G H).
*intros x Mx site f args Sel Here;apply existsb_exists in Sel as(key&Member&Id);apply bool_decide_spec in Id;subst key.
apply(Y8o YfLq x ev rec l Mx Fr Gap site f args);[destruct Member as[<-|[<-|[<-|[]]]];reflexivity|exact Here].
Qed.
Theorem YfT0 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 92)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yna ev rec a ->Yfq ev rec a ->scratchStart<=w2n a ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Sa Live Call.
destruct tload_nullary_route as(R&Fn).
exact(YfLh input ctxt s0 k s t ev rec(n2w 92)_ _ a D R Fn(YfSy input ctxt s0 k ev rec a(memory s a)D Fr Gap Cls Sa)Root Fetch M Fr Gap Hand Live Call).
Qed.
Theorem YfT1 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 92)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Fetch M Fr Gap Live Call.
destruct tload_nullary_route as(R&Fn).
exact(YfLk input ctxt s0 k s t ev rec l(n2w 92)_ _ D R Fn(YfSz input ctxt s0 k ev rec l D Fr Gap)Root Fetch M Fr Gap Live Call).
Qed.
Import QT QN QU Qbc QaQ Qap Qaa QZ QaG QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ Qag ProtectedGlobal Qae Qad QY.
Import QZ Qaa Qfx Qgu Qak QbK Qaq Qba QaV Qac Qaf Qfa QgH QbQ QaF Qay Qao Qbo Qaj QFX Qct QtD.
Import Parameters.
Import SourceSemantics.
Import Qaf QY QG Qah QQ Qag Qdf Qad Qaq Qgz QrV QaV QazD QZl Qa6 Qaxc Qgr.
Import Qak Qqf SiteTracker QJf Qbo QbDb Qeu ProtectedGlobal Qaj Qgu Qfx QsI Qfz QbCY Qse.
Import QT QN QU Qbc QaQ Qap Qaa QZ QaG QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import QQ QG QaV Qaj Qarb Qct QtD Qyf Qzs QbDe QMy.
Local Opaque Yi guestAst evaluate dispatcher.
Import Base Classical.
Import list.
Import alist.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
  Definition YfT2 {F}(origin x:state 64 F)ev rec(K:word 64->Prop):=Ya9 x ev rec/\(forall k,List.In k YTQ ->FLOOKUP(globals x)k=FLOOKUP(globals origin)k) /\ forall a,K a ->w2n a+8<=scratchStart ->memory x a=memory origin a.
Lemma YfT3 {F}(origin x y:state 64 F)ev rec K:Yx y=Yx x ->YfT2 origin x ev rec K ->YfT2 origin y ev rec K.
Proof.
intros D(St&Kx&W);split;[exact(YiU x y ev rec D St)|split].
- intros k In;rewrite(f_equal snd D:globals y=globals x);exact(Kx k In).
- intros a A B;rewrite(f_equal fst D:memory y=memory x);exact(W a A B).
Qed.
Lemma YfT4 {F}(origin x y:state 64 F)ev rec K c len:YH ev ->c+len<=scratchStart ->(forall a,K a ->w2n a+8<=c \/c+len<=w2n a) ->globals y=globals x ->Yeh x y c len ->YfT2 origin x ev rec K ->YfT2 origin y ev rec K.
Proof.
intros Fr Fit Out G W((V&Cur&Empty&Stack) &Kx&Wx).
assert(Keeps:forall a,scratchStart<=w2n a ->memory y a=memory x a)by(intros a A;apply W;right;lia).
split;[|split;[intros k I;rewrite G;exact(Kx k I)|intros a A B;rewrite(W a(Out a A));exact(Wx a A B)]].
unfold Ya9,YF,empty_word in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !(YH8 x y ev Fr Keeps)by lia;now rewrite G.
Qed.
Lemma YfT5 {F} root(st origin:state 64 F)ev rec K:mapped st ->YH ev ->forall site f args,YcN f=true ->YJ site f args ->YcR root st(fun x=>YfT2 origin x ev rec K)site f args.
Proof.
intros M Fr site f args Ch Here x p ls rt o u Visit(Sx&Kx&Wx)Enter Body Flow.
destruct(YDF root st x ev rec M Fr site f args Ch Here x p ls rt o u Visit(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su&Ku&Wu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k I)(Kx k I))(fun a A B=>eq_trans(Wu a B)(Wx a A B)))).
Qed.
  Lemma YfT6 {F}(e x z:state 64 F)q args p ls rt r kb:code e=Yi ->FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->lreach YfLq e q x ->YJ q(strlit "u256_to_be32")args ->QJ.entry_call x(strlit "u256_to_be32")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->globals z=globals x/\Yeh x z(w2n kb)32.
Proof.
intros C Kb Fit R Here En Run Flow.
assert(Cu:code x=Yi)by exact(Ydb _ _ _ _ C R).
assert(Du:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs&A&L&_);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(YfLw e x q args kb Kb R Here v1 o A)as ->.
assert(Ce:code(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord kb]))(dec_clock x))=Yi)by exact Cu.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Out:Ya entry YR1 kb)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdNy entry z kb rv Ce Out ltac:(change(dimword 64)with 18446744073709551616;unfold scratchStart in Fit;lia)Run)as(Gl&W).
exact(conj Gl W).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Ylq _(YkU 6) (Yh guestFn_u256_to_be32)ltac:(vm_compute;reflexivity)_ z _ Ce Run).
Qed.
Lemma YfT7 {F} root(start:state 64 F)sk x p ls rt args o z:mapped start ->w2n sk+52<=scratchStart ->(forall q u,reached root start q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord sk)) ->forall site,reached root start site x ->QJ.entry_call x(strlit "get_transient_storage")args p ls rt ->YJ site(strlit "get_transient_storage")args ->evaluate(p,set_locals ls(dec_clock x))=(o,z) ->Yah o ->globals z=globals x/\Yeh x z(w2n sk)52.
Proof.
intros M Fit Key site Visit En Here Run Good;set(en:=set_locals ls(dec_clock x))in*.
pose proof(YN _ _(proj1 M)_ _ Visit)as C.
assert(D:FLOOKUP Yi(strlit "get_transient_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_get_transient_storage,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _ C D Look)as ->.
assert(At:reached root start(Yh guestFn_get_transient_storage)en).
{ eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact En]. }
set(P:=fun y:state 64 F=>globals y=globals x/\Yeh x y(w2n sk)52).
assert(T:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v E _ _(G&W);split;[rewrite(f_equal snd E:globals v=globals u);exact G|intros a A;rewrite(f_equal fst E:memory v=memory u);auto]. }
set(skcall:=fun f=>bool_decide(f=strlit "sk_make")).
assert(Ch:Yeo skcall(Yh guestFn_get_transient_storage)=true)by(vm_compute;reflexivity).
refine(YvW root start P T _ _ M _ Ch en o z At(conj eq_refl(fun _ _=>eq_refl))Run _).
- intros q f argv Selected Calls s b l sh r t Reach(G&W)Entry Body Flow;unfold skcall in Selected;apply bool_decide_spec in Selected;subst f.
pose proof(YN _ _(proj1 M)_ _ Reach)as Cs.
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Entry as(vv&_&Ll&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cs Fn Ll)as ->.
set(entry:=set_locals l(dec_clock s))in Body;destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
+destruct(YjU entry t sk ret Cs(Key q s Reach)ltac:(change(dimword 64)with 18446744073709551616;unfold scratchStart in Fit;lia)Body)as(Gl&Bytes).
split;[exact(eq_trans Gl G)|intros a A;rewrite Bytes by exact A;exact(W a A)].
+change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Ylq _(YkU 6) (Yh guestFn_sk_make)ltac:(vm_compute;reflexivity)entry t _ Cs Body).
- destruct o;exact Good||contradiction.
Qed.
Import Qaxc QZl Qbz.
  Lemma YfT8 input ctxt s0 k(P:state 64 HostMemory.HostMemory->Prop)kb sk:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall x y,Yx y=Yx x ->P x ->P y) -> (forall x y,globals y=globals x ->Yeh x y(w2n kb)32 ->P x ->P y) -> (forall x y,globals y=globals x ->Yeh x y(w2n sk)52 ->P x ->P y) -> (forall s,mapped s ->forall site f args,YAS f=true ->YJ site f args ->YcR YfLq s P site f args) ->forall s r z,reached QG.entry_call start YfLq s ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->FLOOKUP(globals s)sk_key=Some(ValWord sk) ->P s ->evaluate(YfLq,s)=(r,z) ->YaX r ->P z.
Proof.
intros D start Same AK AS Neutral s r z At Kb0 Sk0 Ps E Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YfLt input ctxt s0 k s D At)as(kb' &sk' &Kb&Fit&SkFit&Sk).
rewrite Kb0 in Kb;injection Kb as<-.
pose proof(Sk YfLq s(reached_root _ _))as S0;rewrite Sk0 in S0;injection S0 as<-.
refine(YfIB YfLq s P(fun x y H _ _=>Same x y H)YfLy _ Ms transient_tail_checked r z Ps E Flow).
intros site f args Ch Here;apply orb_true_iff in Ch as[Ch|Ch].
- apply orb_true_iff in Ch as[Ch|Ch].
+apply Ytz;exact(Neutral s Ms site f args Ch Here).
+apply bool_decide_spec in Ch;subst f;intros x p ls rt o y Reach Px En Run Good.
destruct(YfT6 s x y site args p ls rt o kb(proj1 Ms)Kb0 Fit Reach Here En Run Good)as(G&W);exact(AK x y G W Px).
- apply bool_decide_spec in Ch;subst f;intros x p ls rt o y Reach Px En Run Good.
destruct(YfT7 YfLq s sk x p ls rt args o y Ms SkFit Sk site(Y8 _ _ _ _ Reach)En Here Run Good)as(G&W);exact(AS x y G W Px).
Qed.
Definition YWy(kb sk a:word 64):=(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) /\(w2n a+8<=w2n sk \/w2n sk+52<=w2n a).
Lemma YfT9 input ctxt s0 k s origin ev rec kb sk:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YH ev ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->(forall q u,reached Yz s q u ->FLOOKUP(globals u)sk_key=Some(ValWord sk)) ->w2n kb+32<=scratchStart ->w2n sk+52<=scratchStart ->Yez Yz s(fun x=>YfT2 origin x ev rec(YWy kb sk))(Yh guestFn_op_tload).
Proof.
intros D start Root Fr Kb Sk KF SF;set(H:=fun x=>YfT2 origin x ev rec(YWy kb sk)).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Cs.
assert(T2:forall x y,Yx y=Yx x ->H x ->H y)by(intros x y E;exact(YfT3 origin x y ev rec _ E)).
assert(T4:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->H x ->H y)by(intros x y E _ _;exact(T2 x y E)).
assert(Ord:forall p,Yeo(effect_function YcN 2)p=true ->Yez Yz s H p)by(intros p Ch;exact(YvW Yz s H T4 _(Yqm _ _ H T4 YcN(YfT5 Yz s origin ev rec _ Ms Fr)Ms 2)Ms p Ch)).
apply YbNG;[exact T2| |].
- apply(YfT5 Yz s origin ev rec _ Ms Fr _(strlit "stack_pop")[]eq_refl);split;reflexivity.
- apply YbND.
+apply Ord;vm_compute;reflexivity.
+intros x r z At Hx E Flow.
assert(Kx:FLOOKUP(globals x)YeE=Some(ValWord kb)).
{ rewrite(proj2(Yaf _ _(proj1(proj2(proj2 evm_startup_checks)))_ _ _ _ Cs(eq_refl:keeps_key YeE YeJH Yz=true)At));exact Kb. }
refine(YfT8 input ctxt s0 k H kb sk D T2 _ _ _ x r z(reached_trans _ _ _ _ _ _ Root At)Kx(Sk _ _ At)Hx E Flow).
*intros u v G W;exact(YfT4 origin u v ev rec _(w2n kb)32 Fr KF(fun a A=>proj1 A)G W).
*intros u v G W;exact(YfT4 origin u v ev rec _(w2n sk)52 Fr SF(fun a A=>proj2 A)G W).
*intros y My site f args Sel Here;apply existsb_exists in Sel as(key&Member&Id);apply bool_decide_spec in Id;subst key.
apply(YfT5 YfLq y origin ev rec _ My Fr site f args);[destruct Member as[<-|[<-|[<-|[]]]];reflexivity|exact Here].
Qed.
Theorem YfTA {F}(s t:state 64 F)ev rec op K:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 s ev rec -> (forall z r,evaluate(dispatcher,Ya2 s op)=(r,z) ->Yah r ->YfT2 s z ev rec K) ->evaluate(Yz,s)=(None,t) ->Ya9 t ev rec/\(forall k,List.In k Yjt ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,K a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Transfer Call;set(en:=Ya2 s op)in*.
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K0&Words);split;[exact(YiU z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YYP entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Yvn entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YiU u t ev rec(f_equal(@Yx F)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+intros a Above Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Above Small)).
Qed.
  Theorem YfTB input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec kb sk:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 92)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 s ev rec ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->(forall q u,reached Yz s q u ->FLOOKUP(globals u)sk_key=Some(ValWord sk)) ->w2n kb+32<=scratchStart ->w2n sk+52<=scratchStart ->evaluate(Yz,s)=(None,t) ->Ya9 t ev rec/\(forall k,List.In k Yjt ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,YWy kb sk a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start Root Fetch Fr Low Gap St Kb Sk KF SF Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(YfTA s t ev rec _ _ Fetch Ms Fr Low Gap St);[|exact Call].
intros z r Run Good.
destruct tload_nullary_route as((cost&R) &Fn).
set(en:=Ya2 s(n2w 92))in*.
pose proof(Yjn Yz s s t _(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
assert(O:Ya en(strlit "op")(n2w 92))by reflexivity.
pose proof(YH3 _ _ _ _ _ _ _ R O Dispatch)as Leaf.
pose proof(Yx4 _ _ Fn)as Lookup.
destruct(Yl2 _ _ _ R en O)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
apply(YAT en z(n2w 92)_ _(fun x=>YfT2 s x ev rec(YWy kb sk))r(ex_intro _ cost R)Lookup O Ms(fun x y=>YfT3 s x y ev rec _));[|exact Run|exact Good].
intros y o Body Flow.
assert(Enter:QJ.entry_call en(strlit "op_tload")[](Yh guestFn_op_tload)FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(Ms:mapped en));exact Lookup|exact(YfLA en z _ r LeafRun Good)]]. }
assert(Inside:reached Yz s(Yh guestFn_op_tload)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
refine(YfT9 input ctxt s0 k s s ev rec kb sk D Root Fr Kb Sk KF SF _ o y Inside _ Body _).
- exact(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl))).
- destruct o;exact Flow||contradiction.
Qed.
Import QN QT QJ Qaf QaM Qdc ProtectedGlobal Qbz.
Import Qa6 QQ QY QaX Qae Qad Qaq Qah Qbm QaT QG QZ QU Qaa Qdf Qac Qak Qaj QhI QgP Qag QbY Qab Qat QfS Qa9 Qdq Qbe QkM Qau QbCh QaR Q9Y Qbh QbE Qa0 Qba Qaz.
  Lemma YfTC {F}(s t:state 64 F)bs tx msg fence first owns P:Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first P ->P(n2w 88)(w2n bs+80-88) ->P(YE bs)64 ->Yaj bs tx ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall row,List.In row(block_rows++[YaL]) ->Yl t bs(record_offset row)=Yl s bs(record_offset row)) -> (forall hp,Yn s hp ->forall addr,w2n bs+80<=w2n addr ->w2n addr+8<=w2n hp ->(w2n addr+8<=w2n(YE bs) \/w2n(YE bs)+64<=w2n addr) ->memory t addr=memory s addr) ->Y7 t bs tx msg fence first owns.
Proof.
intros Ro Rp Pfx Pk(Ok1&Ok2)Kh Kb Kt Dom Byte Fields W0.
pose proof(YrV s bs tx msg fence first owns P Ro Rp)as RU.
apply(Yen t bs tx msg fence first(fun b len=>owns b len \/P b len)owns(fun b len O=>or_introl O)).
destruct RU as(hp&old&fresh&warm&Ptr&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
pose proof(W0 hp Ptr)as W.
exists hp,old,fresh,warm;split;[unfold Yn in*;now rewrite Kh|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Kb;exact Bs|split;[rewrite Kt;exact Ts|]].
split.
- clear Tx Warm Gr Unique Bounds. revert Fields.
induction Block as[|row item more tail Entry Rest IH];intro Fields;constructor.
+destruct Entry as((D&V) &Width&Stride);split;[split;[rewrite Dom;exact D|rewrite(Fields _(or_introl eq_refl));exact V]|exact(conj Width Stride)].
+apply IH;intros row' In;exact(Fields row' (or_intror In)).
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|exact(conj Unique Bounds)].
apply(YlZ s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready&Away).
pose proof(Away _ _ b len(or_intror Pk)Seg)as Ak;unfold YU in Ak.
specialize(Away _ _ b len(or_intror Pfx)Seg).
pose proof(YfIX s hp r bs b len Ready Seg Away).
pose proof Ready as(Base&Width&Wide&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Wide b len Seg)as(Lo' &Pos&End').
apply W;unfold YD in*;lia.
Qed.
Import QazD Qdq QVS QBh QfB QV8 Qmi Qau Qgb Qey QdM QeY Qbu.
Local Example tload_keeps_bs:keeps_key(strlit "bs")YdE Yz=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem YfTD input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 92)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Site Fetch M N Live C Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
change(w2n Yy)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YM5 input ctxt s0 k a D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yy)with scratchStart;lia))as(Ok1&Ok2).
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ykt input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(YE bs)+52<=scratchStart)by lia.
destruct(YfT1 input ctxt s0 k a out ev rec l D Site Fetch M Fe Gap(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfTB input ctxt s0 k a out ev rec kb(YE bs)D Site Fetch Fe Low Gap(proj1 Sx)Kb Sk KF SF Call)as(_&Keys&Wint).
pose proof(proj2(YfSw input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YvG a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->YeY a p b len ->forall x,YD b len x ->YWy kb(YE bs)x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YEa a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YfC a ev rec Act)|exact(YfC a p r(Tl p r I))]).
destruct(YJt a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
unfold YD in Cw;split;[split;right;lia|lia]. }
apply(YV8 a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YAd a ev rec hp x(YfC a ev rec Act)Fe Hp A)as[X|X].
+destruct(YLi a ev rec hp x(YfC a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
+pose proof(YVg a ev rec base(w2n cap)hp(YfC a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfM9 ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
exact(YfT0 input ctxt s0 k a out ev rec x D Site Fetch M Fe Gap Cls Hd Sa(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
Qed.
  Theorem YfTE input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 92)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) -> (exists P,Y7 a bs tx msg fence first P/\P(n2w 88)(w2n bs+80-88) /\P(YE bs)64) ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Ycx out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Fetch M N Live Call(P&Rp&Pfx&Pk)C.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&Ts&_).
change(w2n Yy)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YM5 input ctxt s0 k a D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yy)with scratchStart;lia))as(Ok1&Ok2).
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ykt input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(YE bs)+52<=scratchStart)by lia.
destruct(YfTB input ctxt s0 k a out ev rec kb(YE bs)D Site Fetch Fe Low Gap(proj1 Sx)Kb Sk KF SF Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
apply(YfLL a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(YfTC a out bs tx msg fence first owns P Ro Rp Pfx Pk(conj Ok1 Ok2)); [apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+intros row In;unfold Yl.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(YjB 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yq;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(Kx:YWy kb(YE bs)x)by(split;[right|left];lia).
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x Kx X8).
+intros hp Hp addr A1 A2 A3.
pose proof Ro as(h&_&_&_&H&_&Hi&_);change(w2n Yy)with scratchStart in Hi.
unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-.
assert(Kx:YWy kb(YE bs)addr)by(split;[right|];lia).
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr Kx X8).
- exact(proj2(YfSw input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)).
- intros x Sa Cls Ne0 Hand Ba.
exact(YfT0 input ctxt s0 k a out ev rec x D Site Fetch M Fe Gap Cls Hand Sa(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End QbEZ.
Module QMC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QaF Qay Qao Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcm QbS Qa7 QEx Qvj Qb1 QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QG QaP Qa3.
Import SourceSemantics.
Import QmM QVr QOs QuZ QMI QAx QlP.
Definition YfTF:list N:=[92;53;4;5;6;7;8;9;74;64].
Definition YfTG {F}(s:state 64 F):=exists pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\In(w2n b)YfTF.
Definition YfTH {F}(s t:state 64 F)k:=YbS s t k \/(YfKD s t k/\~YfTG s).
Lemma YfTI input ctxt s0 k s t ev rec j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YR s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some j ->YfTG s ->YbS s t j \/YdX s t ev rec.
Proof.
intros D start At M Fr Gap L Run Work(pc&b&Pc&Fetch&Member).
destruct(classic(YbS s t j))as[Clean|NC];[auto|right].
pose proof(Yk6 _ start s t j pc(proj1 M)At Run Work NC Pc)as Caller.
destruct(Ym9 s t j(proj1 M)Run Work)as[Clean|(p&u&byte&h&P0&B0&Call&W&End&_)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
assert(Seen:YdX(Ybp(YaZ s)pc)u ev rec).
{ destruct Member as[B|[B|Arith]].
- change(eval(Ybp(YaZ s)pc)Yar=Some(ValWord(n2w(w2n b))))in Fetch;rewrite<-B in Fetch.
exact(YfSw input ctxt s0 k _ u ev rec D Caller Fetch M Fr Gap L Call).
- change(eval(Ybp(YaZ s)pc)Yar=Some(ValWord(n2w(w2n b))))in Fetch;rewrite<-B in Fetch.
exact(YfLC input ctxt s0 k _ u ev rec D Caller Fetch M Fr Gap L Call).
- assert(C:Y1V(w2w b)=true)by(exact(proj1(forallb_forall _ _)arithmetic_bank_bytes(w2n b)Arith)).
exact(YWI input ctxt s0 k _ u ev rec(w2w b)D Caller C Fetch M Fr Gap L Call). }
exact(YsT s u t ev rec(f_equal(@Yx _)End)Seen).
Qed.
End QMC.
Module QFC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QaG QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QaF Qay Qao Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcm QbS Qa7 QEx Qvj Qb1 QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qar Qa3.
Import SourceSemantics.
Import QmM.
Import QWY QbD.
Definition YfTJ {F}(s:state 64 F):=exists pc,eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(n2w 81)).
Definition YfTK {F}(s:state 64 F):=YfTJ s/\ forall ev,YF s ev ->Yad s ev.
Lemma YfTL {F}(s t:state 64 F)ev rec j:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some j -> ~YbS s t j ->YZ s ->YfTK s ->YdX s t ev rec.
Proof.
intros M Fr Gap L Run Work NC Arena((pc&Pc&Fetch) &Buf).
destruct(Ym9 s t j(proj1 M)Run Work)as[Clean|(p&u&byte&h&P0&B0&Call&W&End&_)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(YfM2(Ybp(YaZ s)pc)u ev rec Fetch M Fr Gap L(Buf ev(proj1(proj1 L)))Arena Call)as Seen.
exact(YsT s u t ev rec(f_equal(@Yx _)End)Seen).
Qed.
End QFC.
Module QbEa.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Open Scope N_scope.
Import QaN5 Qaw Qcy Qa3.
Import QaH QeG Qa2 QQ QG QT QN QJ Qah Qgr Qb6 Q6O QmN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Opaque YcAb baselineSubmission YYf.
Import Qj5 Qgp QPT QqR Qiu QaP FrameIterationWork.
Import words.
Import QkN Qkz Qbu QqR Qa3.
Theorem YfTM input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YPs start ->Yhl start ->forall s,reached QG.entry_call start Yce s ->Ym1 s ->clock s<>0 ->YWL start s.
Proof.
intros D start Prefix Sites s Hit(w&G&NZ)Tick.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Yfa start M(Yaa _ _ _ D)(Yfb _(proj1 M)Sites))as[U P].
destruct(YcDl QG.entry_call start 0 1 ltac:(lia)U P)as(U1&P1).
destruct(YPY start s(proj1 M)Hit)as(h&At&Past).
apply(Prefix 0 U1 P1 h s At Past);[|lia].
unfold Yam;rewrite G;cbn[ValWord];destruct(bool_decide(w=n2w 0))eqn:Z.
- apply bool_decide_spec in Z;contradiction.
- apply N.eqb_neq in Tick;now rewrite Tick.
Qed.
End QbEa.
Module QyA.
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
Import Qam QZ QN QT QbS QaF Qab Qbc Qao.
Import FrameIterationWork QeG.
Import Qww Qc9 Qa7 Qa2 Qa3 QJ.
Import Qa4 ProtectedGlobal QK5 Qge.
Import Qbr QQ QbQ QgH Qqe Qap QbP Qay QaG Qh6.
Local Opaque evaluate Yi.
Definition YfTN {F}(s:state 64 F)e:Prop:=match e with|opcode_failed b _ _=>exists pc z,let at_call:=Ybp(YaZ s)pc in eval s(Ybc(strlit "ev")0)=Some pc/\ evaluate(dispatcher,Ya2 at_call(w2w b))=(Some(Exception(strlit "EvmErr")(ValWord(n2w 1))),z) |_=>True end.
Import Qcm.
Theorem YfTO {F}(s t:state 64 F)e k ev rec:mapped s ->empty_word s ->YH ev ->w2n rec+104<=w2n ev ->YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->Ytx s t e ->~YbS s t k ->YfTN s e \/spendable t ev=0.
Proof.
intros M Em Fr Gap Et Rt Run Work Event Placed.
destruct e as[j|b j|b j h];try(left;exact I).
destruct Event as(pc&z&exn&Pc&Fetch&Grade&Fail&_).
destruct(Ym9 s t k(proj1 M)Run Work)as[Clean|(pc' &u&byte&n&Pc' &Fetch' &Call&W&End&Cost)].
{ contradiction. }
rewrite Pc in Pc';injection Pc' as<-.
set(at_call:=Ybp(YaZ s)pc)in*.
rewrite Fetch in Fetch';injection Fetch' as B.
destruct(YhL at_call u _ n(proj1 M)Fetch Call W)as(y&price&G& [(rv&Ret&_)|(ex&m&Raised&Handler&_)]).
- rewrite Fail in Ret;discriminate.
- rewrite Fail in Raised;injection Raised as<- <-.
set(en:=Ya2 at_call(w2w b))in Fail.
assert(Mz:mapped z)by exact(YI _ _ _ _ Fail(M:mapped en)).
assert(Ez:empty_word z)by exact(Yuv _ _ _ _(strlit "evm_empty") (Em:empty_word en)Fail).
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in Handler end.
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn)by(unfold caught;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yiv caught u exn(proj1 Mz)Err Handler)as(err&ls&fin&rv& -> &Slot&Body&Out).
destruct(bool_decide(err=n2w 1))eqn:Mode.
{ apply bool_decide_spec in Mode;subst err;left;exists pc,z;split;assumption. }
right;set(inner:=set_locals ls(dec_clock caught))in*.
assert(C:code inner=Yi)by exact(proj1 Mz).
pose proof(YbU _ _(YbM(strlit "ev")2)_(f_equal fst Yayc)inner fin _ C Body)as Ev.
pose proof(YbU _ _(YbM(strlit "cur_cont")2)_(f_equal snd Yayc)inner fin _ C Body)as Cur.
pose proof(f_equal(@globals 64 F)(eq_trans End Out))as Gf;change(globals t=globals fin)in Gf.
unfold YF in Et;rewrite<-Gf in Ev,Cur;rewrite Et in Ev;rewrite Rt in Cur;symmetry in Ev,Cur.
destruct Ez as(empty&Empty).
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs inner(ev+n2w i)%w).
{ intros i In;apply(Ycr _ _ _(Mz:mapped inner)Fr);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yl inner ev 64)as[reg]eqn:R;destruct(Yl inner ev 192)as[spill]eqn:S;destruct(Yl inner ev 184)as[spent]eqn:P.
pose proof(Yfl inner ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(Yfl inner ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
pose proof(Yahm inner fin ev rec empty err reg spill spent rv C Ev Cur Empty Gap Room Slot Left Debt P(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body)as Result.
pose proof(YayO inner fin ev rec empty err reg spill spent rv C Ev Cur Empty Gap Room Slot Left Debt P(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body)as Clear.
unfold Yahl in Result;rewrite Mode in Result;destruct Result as[Zero _].
change(spendable(Yj t)ev=0);rewrite End,Out;change(spendable fin ev=0).
unfold spendable,Qa2.Ybw;rewrite Zero,Clear;reflexivity.
Qed.
End QyA.
Module Q4q.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QJ Qav Ql1 Q8O Qow.
Import finite_map.
Import ffi.
Import Ast.
Import Qbc FrameIterationWork QaF QeG.
Open Scope N_scope.
Definition YfTP(f:funname):=negb(existsb(fun k=>bool_decide(f=k))(map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"execute_block";"main";"op_dispatch";"op_revert";"process_checked_system_transaction";
"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";
"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"])).
Example revert_callers_closed:forallb(YaD YbRK YfTP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YfTQ(i:nat):=let b:=N.of_nat i in(b=?253) ||match Ygr(n2w b)dispatcher with Some(_,Some p)=>excludes_site YbRK YfTP p|_=>false end.
Example hard_fault_routes:forallb YfTQ YBU=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi dispatcher evaluate.
Theorem YfTR {F}(s t:state 64 F)(b:word 8):code s=Yi ->evaluate(dispatcher,Ya2 s(w2w b))=(Some(Exception(strlit "EvmErr")(ValWord(n2w 1))),t) ->w2n b=253.
Proof.
intros C Run;pose proof(w2n_lt b)as B;change(w2n b<256)in B.
pose proof hard_fault_routes as All;apply forallb_forall with(x:=N.to_nat(w2n b))in All;[|apply List.in_seq;lia].
unfold YfTQ in All;rewrite N2Nat.id in All;apply orb_true_iff in All as[Eq|Leaf];[now apply N.eqb_eq|].
change(w2w b:word 64)with(n2w(w2n b):word 64)in Run.
destruct(Ygr(n2w(w2n b))dispatcher)as[[n[p|]]|]eqn:R in Leaf;try discriminate Leaf.
set(en:=Ya2 s(n2w(w2n b)))in*.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Route&_);rewrite Route in Run.
destruct(YcDn(strlit "EvmErr")(ValWord(n2w 1))(p,en)t Run)as(label&a&u&At& -> &Value).
pose proof(YaR YbRK YfTP revert_callers_closed p en(Raise(strlit "EvmErr")a)u C Leaf At)as Bad.
change((match a with Const w=>bool_decide(w=n2w 1)|_=>true end)=false)in Bad.
destruct a;try discriminate Bad;cbn[eval]in Value;injection Value as ->;discriminate Bad.
Qed.
End Q4q.
Module QbEb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QZ QaG QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QZ Qaa QaF Qes.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qes Qbe.
Import asm.
Import lemmas.
Import Qc9 Qbr.
Import asm.
Import lemmas.
Import QUv QadE.
Import QYF QMT Qa2 Qkr QCv QfQ Qge QeG FrameIterationWork QbS QdS.
Lemma YfTS {F}(s t:state 64 F)ev item rv:mapped s ->YH ev ->YF s ev ->Yhs s ev ->Ya s(strlit "item")item ->evaluate(Yh guestFn_op_swap,s)=(Some(panSem.Return rv),t) ->spendable t ev+3=spendable s ev.
Proof.
intros M Fr Ev(base&sp&cap&fp&top&Base&Height&_&Size&_&_&Fit&_)Item Run.
rewrite swap_shape in Run.
destruct(YaSq _ _ _ _ _ _ s t rv(proj1 M)(Y73(n2w 3))Run)as(v&x&Charge&Tail).
lazymatch type of Charge with evaluate(_,?st)=_=>set(en:=st)in Charge end.
pose proof(YfKI en x ev(n2w 3)v M Fr Ev eq_refl Charge)as Pay.
change(spendable x ev+3=spendable s ev)in Pay.
destruct(YKq en x ev v Ev Charge)as(G&W).
assert(Keep:forall off,off=8 \/off=16 ->Yl x ev off=Yl s ev off).
{ intros off[->| ->];apply W;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(paid:=set_locals(locals s)x)in Tail.
assert(Mx:mapped paid)by exact(YI _ _ _ _ Charge(M:mapped en)).
assert(V:YF paid ev)by(unfold YF,paid;cbn[set_locals globals];rewrite G;exact Ev).
assert(H:Yl paid ev 16=panSem.Word sp)by exact(eq_trans(Keep 16(or_intror eq_refl))Height).
assert(B:Yl paid ev 8=panSem.Word base)by exact(eq_trans(Keep 8(or_introl eq_refl))Base).
destruct(YPm _ _ _ _ _ _ _ Tail)as(Guard&Both).
assert(Sp:eval paid(Ybc(strlit "ev")16)=Some(ValWord sp))by(apply(Yfl paid ev _ _ V);[apply(Ycr _ _ _ Mx Fr);[lia|reflexivity]|exact H]).
assert(It:Ya paid(strlit "item")item)by exact Item.
change(match FLOOKUP(locals paid)(strlit "item")with Some(Val(panSem.Word a))=>match eval paid(Ybc(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(ValWord(n2w 0)))in Guard.
rewrite It,Sp in Guard;cbn[ValWord word_cmp]in Guard;rewrite word_lo_w2n in Guard.
destruct(w2n item<?w2n sp)eqn:Less;[apply N.ltb_lt in Less|discriminate Guard].
destruct(YrT _ _ _ _ _ _ Both)as(vs&body&ls&sh&w&y&Args&Look&Swap&End).
cbn[swap_args extra.OPT_MMAP eval]in Args;rewrite It in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Swap with evaluate(_,?st)=_=>set(pos:=st)in Swap end.
destruct(Ye0s pos y ev(n2w 0)item sp base cap w Mx Fr V eq_refl eq_refl H B Fit Size ltac:(change(0<w2n sp);lia)Less Swap)as(Gy&Words).
assert(Same:spendable y ev=spendable x ev).
{ assert(Slots:forall i,i<280 ->Yl y ev i=Yl x ev i).
{ intros i Hi;apply Words;right;rewrite Yq by(destruct Fr as(_&Max&_);change(w2n ev+280<=2965299200)in Max;change(dimword 64)with 18446744073709551616;lia);lia. }
unfold spendable,Qa2.Ybw;now rewrite !Slots by lia. }
assert(Cy:code y=Yi)by exact(proj1(YI _ _ _ _ Swap(Mx:mapped pos))).
destruct(YaSq _ _ _ _ _ _(set_locals(locals paid)y)t rv Cy(proj2 YaSs)End)as(p&z&Advance&Done).
lazymatch type of Advance with evaluate(_,?st)=_=>set(adv:=st)in Advance end.
assert(Vy:YF adv ev)by(change(FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev));rewrite Gy;exact V).
pose proof(YfKJ adv z ev p Vy Advance)as Eq.
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;destruct(_<=?_)in Done;[injection Done as _<-|discriminate Done].
change(spendable z ev+3=spendable s ev);change(spendable z ev=spendable y ev)in Eq;lia.
Qed.
Theorem YfTT {F}(s t:state 64 F)b price ev:144<=w2n b<=159 ->mapped s ->YH ev ->YF s ev ->Yhs s ev ->Ytx s t(opcode_returned b price) ->spendable t ev+3=spendable s ev.
Proof.
intros Range M Fr Ev Stack(pc&z&rv&Pc&Fetch&Work&Run&End).
set(en:=Ya2(Ybp(YaZ s)pc)(w2w b))in Run.
pose proof(YdBO _ Range)as Leaf;unfold QUv.routed_leaf in Leaf.
destruct(Ygr _ _)as[[cost[p|]]|]eqn:R;try discriminate Leaf;injection Leaf as ->.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Route&_);rewrite Route in Run.
destruct(YdBS _ en z rv Range(proj1 M)eq_refl Run)as(v&u&Body&Eq).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Item:Ya entry(strlit "item")(n2w(w2n b-143)))by(unfold entry,YdBQ,Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YfTS entry u ev _ v M Fr Ev Stack Item Body)as Pay.
change(spendable(Yj t)ev+3=spendable s ev);rewrite End;change(spendable z ev+3=spendable s ev).
unfold spendable,Qa2.Ybw,Yl;rewrite(f_equal fst Eq:memory z=memory u);exact Pay.
Qed.
End QbEb.
Module QTq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import QmM.
Definition YfTU:=List.map N.of_nat(List.filter(fun i=>negb(YrB(N.of_nat i)))YBU).
Example remaining_bank_bytes_checked:YfTU= [4;5;6;7;8;9;32;49;53;55;57;59;60;62;63;64;71;74;81;82;83;84;85;86;87;92;93;94;160;161;162;163;164;240;241;242;243;244;245;250;253;255].
Proof. vm_compute;reflexivity. Qed.
End QTq.
Module QbEc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import QTq.
  Lemma YfTV(f:N->bool)(l:list nat)i:In i l ->f(N.of_nat i)=negb(existsb(N.eqb(N.of_nat i)) (List.map N.of_nat(List.filter(fun j=>negb(f(N.of_nat j)))l))).
Proof.
intros Inside.
destruct(existsb _ _)eqn:E.
- apply existsb_exists in E as(x&X&Equal).
apply N.eqb_eq in Equal;subst x.
apply in_map_iff in X as(j&Same&J).
apply Nat2N.inj in Same;subst j.
apply filter_In in J as(_&No);now apply Bool.negb_true_iff in No.
- destruct(f _)eqn:B;[reflexivity|exfalso].
assert(Yes:existsb(N.eqb(N.of_nat i)) (List.map N.of_nat(List.filter(fun j=>negb(f(N.of_nat j)))l))=true).
{ apply existsb_exists;exists(N.of_nat i);split;[|apply N.eqb_refl].
apply in_map;apply filter_In;split;[exact Inside|now rewrite B]. }
rewrite Yes in E;discriminate E.
Qed.
Import QmM.
Import lemmas.
Import QKN QxL QxN QaFc QKq.
Definition YfTW i:=let b:word 8:=n2w(N.of_nat i)in negb(YayC b|| (N.of_nat i=?0) || (N.of_nat i=?91) ||YbuQ b||Ybth b||Ybu8 b) &&YrB(N.of_nat i).
Definition YfTX:=map N.of_nat(filter YfTW YBU).
Example local_return_bytes_exact:YfTX=[10;73;128;129;130;131;132;133;134;135;136;137;138;139;140;141;142;143;144;145;146;147;148;149;150;151;152;153;154;155;156;157;158;159;230;231;232].
Proof.
unfold YfTX.
rewrite(filter_ext_in YfTW(fun i=>let b:word 8:=n2w(N.of_nat i)in negb(YayC b|| (N.of_nat i=?0) || (N.of_nat i=?91) ||YbuQ b||Ybth b||Ybu8 b) &&negb(existsb(N.eqb(N.of_nat i))YfTU))YBU).
- rewrite remaining_bank_bytes_checked;vm_compute;reflexivity.
- intros i Hit;unfold YfTW;exact(f_equal(andb _) (YfTV YrB YBU i Hit)).
Qed.
Lemma YfTY(f:nat->bool)(x:N):x<256 ->f(N.to_nat x)=true ->In x(map N.of_nat(filter f YBU)).
Proof.
intros B H;apply in_map_iff;exists(N.to_nat x);split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;lia|exact H].
Qed.
Theorem YfTZ {F}(s t:state 64 F)b price k:Ytx s t(opcode_returned b price) ->YRX(opcode_returned b price) ->Ybu8 b=false ->YbuQ b=false ->~QKN.YfEW s t k ->In(w2n b)YfTX.
Proof.
intros(pc&z&v&Pc&Fetch&_) (NoPay&Direct&NotStop&NotJump)NoPush NoImm Placed.
assert(B:w2n b<256)by exact(w2n_lt b).
assert(Ext:YrB(w2n b)=true)by(destruct(YrB(w2n b))eqn:C;[reflexivity|exfalso;apply Placed;right;exists pc,b;auto]).
assert(Ne:forall n,w2n b=n ->b=n2w n)by(intros n<-;symmetry;apply n2w_w2n).
assert(Z:(w2n b=?0)=false)by(apply N.eqb_neq;intro Eq;exact(NotStop(Ne _ Eq))).
assert(J:(w2n b=?91)=false)by(apply N.eqb_neq;intro Eq;exact(NotJump(Ne _ Eq))).
refine(YfTY YfTW(w2n b)B _).
unfold YfTW;rewrite N2Nat.id,n2w_w2n,Direct,Z,J,NoImm,NoPay,NoPush,Ext;reflexivity.
Qed.
End QbEc.
Module QbEd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import QbEc.
Definition YfTa:=filter(fun b=>(b<?144)||(159<?b))YfTX.
Example unpaid_local_returns_checked:YfTa= [10;73;128;129;130;131;132;133;134;135;136;137;138;139;140;141;142;143;230;231;232].
Proof. unfold YfTa;rewrite local_return_bytes_exact;reflexivity. Qed.
Lemma YfTb b:In b YfTX ->~(144<=b<=159) ->In b YfTa.
Proof. intros Member Other;apply filter_In;split;[exact Member|];apply orb_true_iff;destruct(N.lt_ge_cases b 144);[left|right];apply N.ltb_lt;lia. Qed.
End QbEd.
Module QbEe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import QUJ QbEd.
Definition YfTc b:=match YfKR 2(n2w b)with Some w=>w2n w=?0|None=>true end.
Definition YfTd:=filter YfTc YfTa.
Example remaining_local_debits_checked:YfTd=[10;73;231;232].
Proof. unfold YfTd;rewrite unpaid_local_returns_checked;vm_compute;reflexivity. Qed.
End QbEe.
Module QbEf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa4 Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qfx Qgu QlK.
Local Opaque Yi guestAst evaluate dispatcher.
Import QtD ProtectedGlobal.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)Y5d)YTQ=true.
Proof. vm_compute;reflexivity. Qed.
Import QMy Qa2.
Import Qap Qa7 FrameIterationWork QeG.
Import Qax LinRel Qzo.
Import lemmas.
Definition YfTe:=match Yh guestFn_op_exp with DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Example exp_suffix_neutral:Yeo(effect_function YAS 6)YfTe=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfTf {F}(s t:state 64 F)rv:evaluate(Yh guestFn_u256_byte_length,s)=(Some(panSem.Return rv),t) ->exists nb,rv=ValWord nb/\w2n nb<2305843009213693952.
Proof.
intros Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&body&ls&sh&v&u&z&_&_&_&Tail&_).
lazymatch type of Tail with evaluate(panLang.Return ?a,?st)=_=>set(last:=st)in Tail end.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
lazymatch type of Tail with context[eval last ?expr]=>destruct(eval last expr)eqn:Read in Tail end;[destruct(_<=?_)in Tail|];try discriminate Tail;injection Tail as ->_.
destruct(YePm last _(n2w 3)_ ltac:(change(3<64);lia)Read)as(w&_& ->).
exists(word_lsr w 3);split;[reflexivity|rewrite w2n_lsr;change(w2n w/8<2305843009213693952);apply N.div_lt_upper_bound;[lia|exact(w2n_lt w)]].
Qed.
Lemma YfTg(nb:word 64):w2n nb<2305843009213693952 ->0<w2n(n2w(10+50*w2n nb):word 64).
Proof.
intros Bound;rewrite w2n_n2w;change(0<(10+50*w2n nb)mod 18446744073709551616).
pose proof(N.div_mod(10+50*w2n nb)18446744073709551616 ltac:(discriminate))as Split.
set(k:=(10+50*w2n nb)/18446744073709551616)in*.
destruct(N.eq_dec((10+50*w2n nb)mod 18446744073709551616)0)as[Zero|Pos];[|lia].
rewrite Zero in Split;assert(k<=6)by lia.
assert(k=0 \/k=1 \/k=2 \/k=3 \/k=4 \/k=5 \/k=6)by lia;destruct H0 as[->|[->|[->|[->|[->|[->| ->]]]]]];lia.
Qed.
End QbEf.
Module QbEg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa4 Qbc QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ Qak Qaj QlK.
Local Opaque Yi guestAst evaluate dispatcher.
Import QtD Qct ProtectedGlobal.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)Y5d)YTQ=true.
Proof. vm_compute;reflexivity. Qed.
Import QMy Qge Qa2.
Import Qzo Qap Qa7 QfQ FrameIterationWork QeG.
Import QUJ Qax QUv.
Import lemmas.
Import Qbf QbDL QbEf.
Import asm.
Import extra.
Definition YfTh:exp 64:=Op Add[panLang.Const(n2w 10);Panop Mul[panLang.Const(n2w 50);Var Local(strlit "nb")]].
Lemma YfTi {F}(s:state 64 F)nb:Ya s(strlit "nb")nb ->eval s YfTh=Some(ValWord(n2w(10+50*w2n nb))).
Proof.
intros Nb;cbn[YfTh eval extra.OPT_MMAP];rewrite Nb.
change(Some(ValWord(n2w 10+((n2w 50*nb)+n2w 0))%w)=Some(ValWord(n2w(10+50*w2n nb)))).
rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n nb)at 1;rewrite word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Lemma YfTj {F}(s:state 64 F)a fee tail:eval s a=Some(ValWord fee) ->evaluate(Seq(panLang.Call(Some(None,None))(strlit "charge_gas")[a])tail,s)=evaluate(YaT5(strlit "charge_gas")fee tail,s).
Proof.
intro A;unfold YaT5;rewrite !(evaluate_eqn(Seq _ _));cbn[evaluate_body].
rewrite !(evaluate_eqn(panLang.Call _ _ _));cbn[evaluate_body extra.OPT_MMAP eval];rewrite A;reflexivity.
Qed.
Theorem YfTk {F}(s t:state 64 F)ev rec rv:mapped s ->YH ev ->Ya9 s ev rec ->evaluate(Yh guestFn_op_exp,s)=(Some(panSem.Return rv),t) ->spendable t ev+1<=spendable s ev.
Proof.
intros M Fr Stack Run.
destruct(YfKY _ _ _ s t ev rec rv M Fr Stack Run)as(x&z&Mx&Sx&Before&After&Rest).
destruct(YfKY _ _ _ x z ev rec rv Mx Fr Sx Rest)as(y&u&My&Sy&By&Au&Code).
destruct(Ybd _ _ _ _ _ _ _ _ Code)as(vs&body&ls&sh&v&mid&last&Args&Look&Length&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "u256_byte_length")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_byte_length,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 My)Fn Look)as ->.
set(en:=set_locals ls(dec_clock y))in Length.
destruct(YfTf en mid v Length)as(nb& -> &Small).
rewrite(proj1 My)in Look.
pose proof(Yb3 5(strlit "u256_byte_length")eq_refl vs _ ls sh Look en mid _(proj1 My)Length)as Eq.
set(paid:=set_var(strlit "nb")(ValWord nb)(set_locals(locals y)mid))in Tail.
assert(Nb:Ya paid(strlit "nb")nb)by apply Qbg.YaS.
assert(EqP:Yx paid=Yx y)by exact Eq.
assert(Sp:Ya9 paid ev rec)by exact(YiU y paid ev rec EqP Sy).
assert(Mp:mapped paid)by exact(YI _ en _ _ Length My).
change(evaluate(Seq(panLang.Call(Some(None,None))(strlit "charge_gas")[YfTh])YfTe,paid)=(Some(panSem.Return rv),last))in Tail.
rewrite(YfTj paid YfTh _ YfTe(YfTi paid nb Nb))in Tail.
pose proof(YfKV 6 _ YfTe paid last ev rec rv exp_suffix_neutral Mp Fr Sp Tail)as Pay.
assert(Same:spendable paid ev=spendable y ev)by(unfold spendable,Qa2.Ybw,Yl;rewrite(f_equal fst EqP:memory paid=memory y);reflexivity).
change(spendable last ev=spendable z ev)in Au.
pose proof(YfTg nb Small);lia.
Qed.
Example exp_route:routed_leaf 10=Some(Ykv(strlit "op_exp")) /\ lookup_code Yi(strlit "op_exp")(@nil(panSem.v 64))=Some(Yh guestFn_op_exp,(FEMPTY,One)).
Proof. split;[vm_compute;reflexivity|]. unfold lookup_code.
assert(Fn:FLOOKUP Yi(strlit "op_exp")=Some([],(Yh guestFn_op_exp,One)))by(vm_compute;reflexivity).
rewrite Fn;match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem YfTl {F}(s t:state 64 F)b price ev rec:w2n b=10 ->mapped s ->YH ev ->Ya9 s ev rec ->Ytx s t(opcode_returned b price) ->spendable t ev+1<=spendable s ev.
Proof. intros Byte;apply(YfKb(strlit "op_exp")(Yh guestFn_op_exp)b price s t 1 ev rec); [rewrite Byte;exact(proj1 exp_route)|exact(proj2 exp_route)|intros;now apply(YfTk _ _ _ rec rv)]. Qed.
End QbEg.
Module QbEh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import asm.
Import Qct Qab QQ QT QN Qap QJ Qa3C QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qge Qa2 QbDL QeG QbDM QbEe QbEg.
Theorem YfTm {F}(s t:state 64 F)b price ev rec:In(w2n b)YfTd ->mapped s ->YH ev ->Ya9 s ev rec ->Ytx s t(opcode_returned b price) ->spendable t ev<spendable s ev.
Proof.
rewrite remaining_local_debits_checked;intros[A|[A|[A|[A|[]]]]]M Fr St E.
- pose proof(YfTl s t b price ev rec(eq_sym A)M Fr St E);lia.
- pose proof(YfKc s t b price ev rec(eq_sym A)M Fr St E);lia.
- pose proof(YfKh false s t b price ev rec(eq_sym A)M Fr St E);lia.
- pose proof(YfKh true s t b price ev rec(eq_sym A)M Fr St E);lia.
Qed.
End QbEh.
Module QbEi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QdT QZ Qaa Qfx Qgu QbK Qaq Qac QbQ Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QdT QmZ QkO Qbe.
Import asm.
Import lemmas.
Import Qada Qadc Qdx Qadd Qct QwK Qvj Qgp Q4o Qbf QUJ QbDL QbDM Qzo Qx8 QfQ QeG Qge Qa2.
Definition YfTn c:=match jump_body c with DecCall _ _ _ _ q=>if c then match q with DecCall _ _ _ _ z=>z|_=>panLang.Skip end else q|_=>panLang.Skip end.
Definition YfTo c:=match YfTn c with Seq _ q=>q|_=>panLang.Skip end.
Definition YfTp(c:bool):word 64:=if c then n2w 10 else n2w 8.
Example jump_after_checked c:Yfm(fun q=>jump_dest_write q||Yeo(effect_function YAS 2)q) (arithmetic_reader 5)(YfTo c)=true.
Proof. destruct c;vm_compute;reflexivity. Qed.
Lemma YfTq {F} c(origin x u:state 64 F)ev rec v:mapped origin ->reached(jump_body c)origin(YfTo c)x ->YH ev ->Ya9 x ev rec ->evaluate(YfTo c,x)=(Some(panSem.Return v),u) ->spendable u ev=spendable x ev.
Proof.
intros M At Fr St Run.
set(P:=@YfKd F ev rec(spendable x ev)).
assert(T:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t)by(intros s t Eq _ _;exact(YfKe s t _ _ _ Eq)).
assert(L:forall q,jump_dest_write(q)||Yeo(effect_function YAS 2)q=true ->Yez(jump_body c)origin P q).
{ intros q Check s r t Visit Live E Flow;apply orb_true_iff in Check as[Ch|Neutral].
- pose proof(jump_mark_shape q Ch)as ->;destruct Live as((V&Cur&Empty&Stack) &Bal).
pose proof(YdCH jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body c)FEMPTY(jump_scoped_dest c)origin s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)Visit Ch)as Width.
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(YMV _ _ s t r(ev+n2w 0)%w 8(YdQ s _ ev 0 V)ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros y Read;destruct(Width y Read)as(w& ->);cbn;lia)E)as(G&Keep).
assert(W:forall i,8<=i<=232 ->Yl t ev i=Yl s ev i)by(intros i H;apply Keep;right;rewrite !Off by lia;lia).
split;[unfold Ya9,YF,empty_word in*;rewrite G|unfold spendable,Qa2.Ybw;rewrite !W by lia;exact Bal].
split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !W by lia;now rewrite G.
- destruct Live as(S&B);destruct(YfKL q s t ev rec 2 r Neutral(path_mapped _ _ _ _ M Visit)Fr S E Flow)as(A&C);split;[exact A|congruence]. }
assert(R:forall site f args,arithmetic_reader 5 f=true ->YJ site f args ->YcR(jump_body c)origin P site f args).
{ intros site f args Read Here s body ls rt r z Visit Live Enter E Flow.
destruct Enter as(vs&A&Look&_);pose proof(path_mapped _ _ _ _ M Visit)as Ms;rewrite(proj1 Ms)in Look.
exact(YfKe s z _ _ _(Yb3 5 f Read vs body ls rt Look(set_locals ls(dec_clock s))z r(proj1 Ms)E)Live). }
exact(proj2(YdCJ _ origin P T _ L _ R M _(jump_after_checked c)x _ u At(conj St eq_refl)Run I)).
Qed.
Lemma YfTr {F} c(s t:state 64 F)ev rec rv:mapped s ->YH ev ->Ya9 s ev rec ->evaluate(jump_body c,s)=(Some(panSem.Return rv),t) ->spendable t ev+w2n(YfTp c)=spendable s ev.
Proof.
intros M Fr St E;destruct c.
- set(fee:=YaT5(strlit "charge_gas")(YfTp true)(YfTo true)).
set(cond:=DecCall(strlit "cond")(Comb[One;One;One;One])(strlit "stack_pop")[]fee).
change(evaluate(DecCall(strlit "dest")(Comb[One;One;One;One])(strlit "stack_pop")[]cond,s)=(Some(panSem.Return rv),t))in E.
destruct(YfKX(jump_body true)s _ _ cond s t ev rec rv(reached_root _ _)M Fr St E)as(x&z&Mx&Sx&Bs&Bt&At&Body).
destruct(YfKX _ s _ _ fee x z ev rec rv At Mx Fr Sx Body)as(y&u&My&Sy&By&Bu&Ay&Run).
rewrite<-Bs,<-Bt,<-By,<-Bu;refine(YfKT(jump_body true)s(YfTp true) (YfTo true)y u ev rec rv _ Ay My Fr Sy Run).
intros before after v Reach _ Fm Stack End;exact(YfTq true s before after ev rec v M Reach Fm Stack End).
- set(fee:=YaT5(strlit "charge_gas")(YfTp false)(YfTo false)).
change(evaluate(DecCall(strlit "dest")(Comb[One;One;One;One])(strlit "stack_pop")[]fee,s)=(Some(panSem.Return rv),t))in E.
destruct(YfKX(jump_body false)s _ _ fee s t ev rec rv(reached_root _ _)M Fr St E)as(x&z&Mx&Sx&Bs&Bt&At&Body).
rewrite<-Bs,<-Bt;refine(YfKT(jump_body false)s(YfTp false) (YfTo false)x z ev rec rv _ At Mx Fr Sx Body).
intros before after v Reach _ Fm Stack End;exact(YfTq false s before after ev rec v M Reach Fm Stack End).
Qed.
Theorem YfTs {F} c(s t:state 64 F)(b:word 8)price ev rec:w2n b=YHN c ->mapped s ->YH ev ->Ya9 s ev rec ->Ytx s t(opcode_returned b price) ->spendable t ev+1<=spendable s ev.
Proof.
intros Byte;destruct(Ye24 c)as((cost&Route) &Fn).
apply(YfKb(Ye23 c)(jump_body c)b price s t 1 ev rec);[rewrite Byte;destruct c;vm_compute;reflexivity|exact Fn|].
intros x u rv M Fr S E;pose proof(YfTr c x u ev rec rv M Fr S E)as Pay;destruct c;[change(w2n(YfTp true))with 10 in Pay|change(w2n(YfTp false))with 8 in Pay];lia.
Qed.
End QbEi.
Module Q2q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QZ Qaa QbQ Qay Qao.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbP Qcm QbS Qa7 QEx Qhh Qvj QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qcc Qbp QG Qaw QaP Qah Qa3.
Import SourceSemantics.
Import Qkz Qa3 QkN Qcc QbJ QeG Qxo QxL QBl Qgm QWw QcO Qge Qiu Qb6 Qcy QxN QbEa QjK Qo2 QKN Qih QyA Q4q QlE QbP QbEb QbEc QbEd QUJ QbEe QbEh.
Definition YfTt {F}(s t:state 64 F)ev rec:=YcCT(memory t)(ev,rec) <? YcCT(memory s)(ev,rec).
Lemma YfTu {F}(s:state 64 F)ev rec:YcCT(memory s)(ev,rec)=YJa s(ev,rec).
Proof. unfold YcCT,YJa,YgL;now rewrite !YcCV. Qed.
Theorem YfTv {F}(s t:state 64 F)ev rec tail origin stack d n:nested_frames origin stack((ev,rec)::tail) ->YaC s ev rec tail ->YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yeu s t ev rec ->YfTt s t ev rec=true ->YBo d s=Some n ->exists depth,YcCk depth t n=true.
Proof.
intros Nest(Es&Rs&Spill)Et Rt Obs Drop Input.
destruct(YaK _ _ _ Nest)as((_&Gap&_) &_).
assert(High:YYy tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _=>destruct(YaK _ _ _ Old)as(G&_);exact(YbUa parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(Same:Yhk t tail=Yhk s tail).
{ apply(Y83 s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yq in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(YqU s t ev rec _ _ Spill(proj1(Yra _ _ _ _ _ Nest))Obs)as End.
assert(N:n=Yhk s((ev,rec)::tail)).
{ apply(YHY s);[apply Y2b;exists d;exact Input|exists ev,rec,((ev,rec)::tail);auto 8]. }
assert(P:Yfx t(Yhk t((ev,rec)::tail)))by(exists ev,rec,((ev,rec)::tail);auto 8).
destruct(proj1(Y2b _ _)P)as(depth&Value).
exists depth;unfold YcCk;rewrite Value,N;apply N.ltb_lt.
change(YJa t(ev,rec)+Yhk t tail<YJa s(ev,rec)+Yhk s tail).
unfold YfTt in Drop;rewrite !YfTu in Drop;apply N.ltb_lt in Drop;lia.
Qed.
Definition Y5n {F}(s t:state 64 F)ev rec e:= (spendable t ev<? spendable s ev) || ((spendable t ev<=? spendable s ev) &&match e with opcode_failed _ _ _=>true|_=>YgL t ev rec=? 0 end).
Lemma YfTw {F}(t:state 64 F)ev rec:FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->YVK t ->YgL t ev rec=0.
Proof.
intros R D;unfold YVK,Ybc in D;cbn[eval]in D;rewrite(YdQ t _ _ 32 R)in D.
cbn[ValWord mem_load mem_load_f is_wf_shape]in D;destruct(classical_dec _)in D;[|discriminate D].
destruct(memory t(rec+n2w 32)%w)as[w]eqn:W;injection D as ->;unfold YgL,Ybw,Yl;rewrite W;reflexivity.
Qed.
Lemma YfTx {F}(s t:state 64 F)ev rec e:YgL s ev rec=1 ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Ytx s t e ->Y5n s t ev rec e=true ->YfTt s t ev rec=true.
Proof.
intros On Cur Step Price.
assert(Bit:YgL t ev rec<=1)by(unfold YgL;destruct(_&&_)%bool;lia).
unfold YfTt;rewrite !YfTu;apply N.ltb_lt.
change(spendable t ev+1+YgL t ev rec<spendable s ev+1+YgL s ev rec);rewrite On.
apply orb_true_iff in Price as[Less|H];[apply N.ltb_lt in Less;lia|].
apply andb_true_iff in H as(Le&Flag);apply N.leb_le in Le;destruct e as[k|b j|b j h].
- apply N.eqb_eq in Flag;lia.
- apply N.eqb_eq in Flag;lia.
- destruct Step as(pc&z&ex&_&_&_&_&Stop&_);rewrite(YfTw t ev rec Cur Stop);lia.
Qed.
Import QVr QOs QbDQ QMC QmM QuZ QbEi.
Lemma YfTy {F}(s t:state 64 F)b q k:Ytx s t(opcode_returned b q) ->YfEW s t k ->~YfKD s t k ->w2n b=86 \/w2n b=87.
Proof.
intros(pc&z&rv&P&B&_) [C|(p&byte&P2&B2&X)]Outside;[exfalso;apply Outside;now left|].
destruct(N.eq_dec(w2n b)86);auto;destruct(N.eq_dec(w2n b)87);auto.
exfalso;apply Outside;right;exists pc,b;rewrite<-(YiD s p pc byte b P2 P B2 B)in*;auto.
Qed.
Theorem YfTz input ctxt s0 k s t e d n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YPs start ->Yhl start ->reached QG.entry_call start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ytx(dec_clock s)t e ->YRX e ->YSa e=false ->YRJ e=false ->YBo d s=Some n ->source_work YA YR(dec_clock s)=Some j -> ~YfTH(dec_clock s)t j ->exists depth,YcCk depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Need Push Immediate Input Work Outside.
assert(NC:~YbS(dec_clock s)t j)by(intro C;apply Outside;now left).
destruct(YfEg _ _(YfTM input ctxt s0 k D Banks Sites s At On Tick))as(ev&rec&tail&origin&stack&Live&Nest&Spill&_).
pose proof Live as((Es&Rs&_) &_).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(Yfa start M0 Base(Yfb _(proj1 M0)Sites))as(U&P).
pose proof(Yme start s Yce 0 M0 Base U P eq_refl At(N.le_0_l _))as Arena.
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
End Q2q.
Module QbEj.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QJ Qav QiZ Qf7 QT.
Open Scope N_scope.
Definition YfU0(p:prog 64):=match p with|panLang.Call _ f _=>bool_decide(f=strlit "op_dispatch") |_=>false end.
Example dispatch_external:forallb(YaD YfU0 Ynx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example dispatch_after_init:forallb(YaD YfU0 Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QbEj.
Module QVn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QaG QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qfh Qmy Qak QfR QbQ QaF Qbo Qm7.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qct ProtectedGlobal QbQ.
Import Qa2 Qmy.
Import Qap Qa7 QfQ FrameIterationWork QeG.
Import QJU.
Import Qar Q9t Qfh.
Import QbDY QbDF QRJ Qgp Qdx Qs6 QdU QIo QJA Qx8 Qvx QbDZ.
Lemma YfU1 {F}(s t:state 64 F)ev rec r:mapped s ->YH ev ->YjK s ev rec ->YZ s ->evaluate(Yh guestFn_op_mload,s)=(r,t) ->YaX r ->YjK t ev rec.
Proof.
intros M Fr Live Arena.
change(evaluate(DecCall(strlit "start")YhN(strlit "stack_pop")[]YfLb,s)=(r,t) ->YaX r ->YjK t ev rec).
apply(YfK5(fun y=>YjK y ev rec)(fun a b=>Yt5 a b ev rec)).
intros b ls rt Enter;destruct Enter as(vs&Args&Look&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)YHu Look)as ->.
set(en:=set_locals ls(dec_clock s)).
split.
- intros v u z o Pop End Flow.
destruct Live as((V&Cur&Empty&St) &Buf).
destruct(YEV en ev 16 M Fr V ltac:(lia)eq_refl)as(sp&Read).
destruct(YGT en u ev sp v V Read Pop)as(G&_&Cells).
pose proof(Yd9P en u ev(Some(panSem.Return v))M Fr V St Pop Logic.I)as Prev.
lazymatch type of End with evaluate(_,?x)=_=>set(mid:=x)in End end.
assert(Gm:globals mid=globals s)by exact G.
assert(Bm:YjK mid ev rec).
{ split;[unfold Ya9,YF,empty_word in*;rewrite Gm;auto|].
exact(YdcK en u ev _ M Fr V Pop Logic.I Buf). }
pose proof(YbK5 s mid(eq_sym Gm)Arena)as Am.
assert(Mm:mapped mid)by exact(YI _ en u _ Pop M).
change(evaluate(Seq QbDZ.YfLm YfLc,mid)=(o,z))in End.
rewrite(evaluate_eqn(Seq _ _))in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate in End.
assert(Charge:forall r1 y,evaluate(QbDZ.YfLm,mid)=(r1,y) ->YaX r1 ->YjK y ev rec).
{ intros r1 y;apply(YfK4(fun x=>YjK x ev rec)(fun a b=>Yt5 a b ev rec)).
intros p locals2 sh result y2 Enter Body Good;exact(YfLa mid y2 ev rec _ p locals2 sh result Mm Fr Bm Am Enter Body Good). }
destruct(evaluate(QbDZ.YfLm,mid))as[[res|]y]eqn:C in End.
+injection End as<- <-;exact(Charge _ y C Flow).
+exact(Ytd YfLc y z ev rec 8 o ltac:(vm_compute;reflexivity) (YI _ mid y _ C Mm)Fr(Charge _ y C I)End Flow).
- intros ex u Pop;exact(Yt5 s u ev rec(YR8 en u _ ex(proj1 M)Pop)Live).
Qed.
Theorem YfU2 {F}(s t:state 64 F):mapped s ->YZ s ->eval s Yar=Some(ValWord(n2w 81)) ->evaluate(Yz,s)=(None,t) ->YIh s ->YIh t.
Proof.
intros M Arena Fetch Call(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(Ydct s t ev rec(n2w 81)Fetch M Fr Gap L);[|exact Call].
set(en:=Ya2 s(n2w 81));intros z r Run Good.
assert(Route:exists c,Ygr(n2w 81)dispatcher=Some(c,Some(Ykv(strlit "op_mload"))))by(vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(strlit "op_mload")=Some([],(Yh guestFn_op_mload,One)))by(vm_compute;reflexivity).
apply(YAT en z _ _ _(fun x=>YjK x ev rec)r Route(Yx4 _ _ Fn)eq_refl M(fun x y=>Yt5 x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfU1(set_locals FEMPTY(dec_clock en))y ev rec o M Fr L Arena Body);destruct o;exact Flow||contradiction.
Qed.
End QVn.
Module QZj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaG QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp QJA.
Import Qj5 Qbu Qgp QFC QbF.
Import SourceSemantics.
Lemma YfU3 {F}(s:state 64 F):YIh s ->YfTJ s ->YfTK s.
Proof.
intros(ev&rec&_&_& (V&_) &Buf)Fetch;split;[exact Fetch|].
intros child E;unfold YF in V,E;rewrite V in E;injection E as<-;exact Buf.
Qed.
End QZj.
Module QY0.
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
Import Qcm Qa7 QEx Qvj QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qa3.
Import SourceSemantics.
Import Qkz Qa3 QeG QMC QFC.
Definition after_mload_cases {F}(s t:state 64 F)k:=YfTH s t k/\ (YbS s t k \/ ~YfTJ s).
End QY0.
Module QGp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QZ QaG QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QZ QaF Qay Qao Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qct Qcm QbS Qa7 QEx Qvj Qb1 QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qar Qa3.
Import SourceSemantics.
Import QmM.
Import QbD QY0 Qku QHV.
Definition YfU4 {F} wide(s:state 64 F):=exists pc,eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(n2w(YfN5 wide))).
Definition YfU5 {F} wide(s:state 64 F):=YfU4 wide s/\ forall ev,YF s ev ->Yad s ev/\YMF(memory s)ev=true.
Import QTM Qee Qbv Qco.
Definition YfU6 {F} wide(s:state 64 F):=YfU4 wide s/\ forall ev,YF s ev ->Yad s ev/\ YdU s ev/\ YfMc wide s(load_table(memory s)ev 32)(load_table(memory s)ev 64).
Lemma YfU7 {F} wide(s:state 64 F):YfU5 wide s ->YfU6 wide s.
Proof.
intros(Fetch&Fields);split;[exact Fetch|];intros ev Active.
destruct(Fields ev Active)as(Buf&Check);apply andb_true_iff in Check as(Al&Low).
split;[exact Buf|split;[|left;now apply N.ltb_lt]].
exists(load_table(memory s)ev 32);split;[apply Ybx|now apply N.eqb_eq].
Qed.
Lemma YfU8 {F} wide(s:state 64 F)ev rec:YH ev ->Ya9 s ev rec ->Yad s ev ->YdU s ev ->YfMc wide s(load_table(memory s)ev 32)(load_table(memory s)ev 64) ->exists cur gas,Yl s ev 32=Word cur/\Yl s ev 64=Word gas/\YfMc wide s cur gas/\ w2n cur mod 32=0/\w2n cur<=Parameters.scratchEnd.
Proof.
intros Fr(_&_&_&b&h&c&f&top&_&_&_&_&_&_&_&_&Fp&_&Ord&Below) (fp&Fp' &Floor&Count&Fit) (cur&Len&Align)Safe.
rewrite Fp in Fp';injection Fp' as<-.
assert(Eq:load_table(memory s)ev 32=cur)by(unfold load_table;unfold Yl in Len;now rewrite Len).
rewrite Eq in Safe,Count;exists cur,(load_table(memory s)ev 64).
split;[exact Len|split;[apply Ybx|split;[exact Safe|split;[exact Align|]]]].
pose proof(proj1(proj2 Fr))as Bound;change(w2n ev+280<=2965299200)in Bound;change(w2n cur<=2965299200).
lia.
Qed.
Lemma YfU9 {F} wide(s t:state 64 F)ev rec j:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some j -> ~YbS s t j ->YZ s ->YfU6 wide s ->YdX s t ev rec.
Proof.
intros M Fr Gap L Run Work NC Arena((pc&Pc&Fetch) &Prepare).
destruct(Ym9 s t j(proj1 M)Run Work)as[Clean|(p&u&byte&h&P0&B0&Call&W&End&_)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(Prepare ev(proj1(proj1 L)))as(Buf&Al&Check).
destruct(YfU8 wide s ev rec Fr(proj1 L)Buf Al Check)as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct(YfN9 wide(Ybp(YaZ s)pc)u ev rec cur gas Fetch M Fr Gap L Buf Arena Len Gas Cap Align Roof Call)as(Seen&_).
exact(YsT s u t ev rec(f_equal(@Yx _)End)Seen).
Qed.
Lemma YfUA {F} wide(s t:state 64 F)ev rec j:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some j -> ~YbS s t j ->YZ s ->YfU5 wide s ->YdX s t ev rec.
Proof.
intros M Fr Gap L Run Work NC Arena Mem.
exact(YfU9 wide s t ev rec j M Fr Gap L Run Work NC Arena(YfU7 wide s Mem)).
Qed.
Definition YfUB {F}:=@YfU5 F false.
Definition YfUC {F}(s t:state 64 F)j:=after_mload_cases s t j/\ (YbS s t j \/ ~YfUB s).
Definition YfUD {F}(s t:state 64 F)j:=YfUC s t j/\ (YbS s t j \/ ~YfU5 true s).
End QGp.
Module QbEk.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QT QN QJ Qgr QmN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qfx Qap FrameIterationWork.
Import Parameters.
Import Qbp Qaq QaX Qcs Qef.
Import SourceSemantics.
Local Opaque guestAst.
Import Q1E QQ QbCl QbCq QbCu QbCt QfW.
Import HostMemory.
Import Qaq QbD0 QBV Qs6.
Import lemmas.
Import Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import QbDD QbD9 QbDC Qa3 Qvq Qr7 QbDE QaQ.
Example temporary_heap_effects:Yjk YfJy(effect_function YfJt 5)YS5=true.
Proof. vm_compute;reflexivity. Qed.
Section Scope.
Context {F:Type} (s:state 64 F) (ev rec hp:word 64).
Hypothesis M:mapped s.
Hypothesis Fr:YH ev.
Definition YfUE(a:word 64):=w2n a+8<=w2n hp \/w2n ev<=w2n a.
Hypothesis Avoid:forall q args x,reached YS5 s q x ->YfJy q=true ->YJ q(strlit "memcpy")args ->YjK x ev rec ->forall a,YfUE a ->YdN8 x args a.
End Scope.
End QbEk.
Module QbEl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa4 Qbc QaQ Qap QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ.
Import RunInvCont.
Import Qq3 SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qrv CoreSites3 Qbe Qc0 SiteTracker QwZ Qtc Qss Qam Qbf Qjy QvR QkO QfR Qwf QpM Qa7 Qe0 QaeQ Qpy QaB QeM QrZ Qa1 Qaef Qxj QaO Qa4 Qax.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma eq_guard {F}(s:state 64 F)k c w(f d:word 64):eval s(Cmp asm.Equal(RField 0(Var Local k))(panLang.Const c))=Some(ValWord w) ->FLOOKUP(locals s)k=Some(panSem.RStruct[ValWord f;ValWord d]) ->(w=n2w 0 ->f<>c) /\(w<>n2w 0 ->f=c).
Proof.
intros G L;cbn[eval]in G;rewrite L in G;cbn in G.
destruct(bool_decide(f=c))eqn:B;injection G as<-.
- apply bool_decide_spec in B;split;[intro W;apply(f_equal(@w2n 64))in W;vm_compute in W;discriminate W|intros _;exact B].
- split;[intros _ E;rewrite(proj2(bool_decide_spec _)E)in B;discriminate B|intro N;contradiction N;reflexivity].
Qed.
Lemma wadd40(x y:word 64):w2n x<1099511627776 ->w2n y<274877906944 ->w2n(x+y)%w=w2n x+w2n y.
Proof. intros;apply wadd;change(dimword 64)with 18446744073709551616;lia. Qed.
  Theorem YfUF {F}(e t:state 64 F)(ev cur a1 b1 c1 d1 h1 i1 j1 k1 a2 b2 c2 d2 h2 i2 j2 k2 fee dl:word 64):mapped e ->YH ev ->YF e ev ->Yl e ev 32=panSem.Word cur ->w2n cur mod 32=0 ->w2n cur<1099511627776 ->FLOOKUP(locals e)(strlit "s1")=Some(YjS a1 b1 c1 d1) ->FLOOKUP(locals e)(strlit "n1")=Some(YjS h1 i1 j1 k1) ->FLOOKUP(locals e)(strlit "s2")=Some(YjS a2 b2 c2 d2) ->FLOOKUP(locals e)(strlit "n2")=Some(YjS h2 i2 j2 k2) ->evaluate(Yh guestFn_extend_memory_cost2,e)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord dl])),t) ->fee<>Ykj -> (YhX h1 i1 j1 k1=n2w 0 \/w2n(YhX a1 b1 c1 d1)+w2n(YhX h1 i1 j1 k1)<=w2n cur+w2n dl) /\ (YhX h2 i2 j2 k2=n2w 0 \/w2n(YhX a2 b2 c2 d2)+w2n(YhX h2 i2 j2 k2)<=w2n cur+w2n dl).
Proof.
intros M Fr Ev C32 Al Bc L1 L2 L3 L4 Run Fin.
assert(Dc1:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",YhN);(strlit "size",YhN)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold Yh in Run;cbn[guestFn_extend_memory_cost2 body]in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite L1,L2 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Dc1 in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(en1:=en)in Body end.
assert(Ce1:code en1=Yi)by exact(proj1 M).
pose proof Body as Q1;apply YdFz in Q1;[|exact Ce1];destruct Q1 as(fa&da& -> &Bda).
destruct(YdGr en1 z _ Ce1 Body)as(f' &d' &Eq&Ala);injection Eq as<- <-.
assert(Cov1:fa<>Ykj ->YhX h1 i1 j1 k1=n2w 0 \/w2n(YhX a1 b1 c1 d1)+w2n(YhX h1 i1 j1 k1)<=w2n cur+w2n da).
{ apply(YdHl en1 z ev cur a1 b1 c1 d1 h1 i1 j1 k1 fa da(M:mapped en1)Fr Ev C32 Al); [unfold en1;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|unfold en1;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Body]. }
pose proof(YdJ _(Yb3 5)_ single_quote_read_only en1 z _ Ce1 Body)as MG1.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m1:=st)in Tail end.
assert(La:FLOOKUP(locals m1)(strlit "a")=Some(panSem.RStruct[ValWord fa;ValWord da]))by(unfold m1;exact(Yrf _ _ _ _)).
lazymatch type of Tail with evaluate(Seq(If ?g ?ea panLang.Skip)?lb,?st)=(_,?tt)=>destruct(Y95 st tt g ea lb _ eq_refl Tail)as(gw&G&B)end.
destruct(eq_guard m1 _ _ gw fa da G La)as(G0&G1).
destruct(bool_decide(gw=n2w 0))eqn:Wz in B.
2:{ exfalso;apply Yvs in B;cbn[eval]in B;rewrite La in B;injection B as -> ->.
apply Fin,G1;intro E0;rewrite(proj2(bool_decide_spec _)E0)in Wz;discriminate Wz. }
apply bool_decide_spec in Wz;specialize(Cov1(G0 Wz)).
assert(Mm1:memory m1=memory e)by(unfold m1;cbn[memory set_var set_locals];exact(f_equal fst MG1)).
assert(Gm1:globals m1=globals e)by(unfold m1;cbn[globals set_var set_locals];exact(f_equal snd MG1)).
assert(Cm1:code m1=Yi)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Body);exact Ce1).
destruct(returned_decl _ _ _ _ _ _ _ B)as(sv&u2&Read&B2&_).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite Gm1;exact Ev).
pose proof(ev_load m1 ev 32 sv cur Ev1 Read ltac:(unfold Yl;rewrite Mm1;exact C32))as ->.
lazymatch type of B2 with evaluate(_,?st)=_=>set(en:=st)in B2 end.
assert(Gen:globals en=globals e)by(unfold en;cbn[globals set_var set_locals];exact Gm1).
assert(Cen:code en=Yi)by exact Cm1.
assert(Ven:FLOOKUP(locals en)(strlit "saved")=Some(ValWord cur))by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Lan:FLOOKUP(locals en)(strlit "a")=Some(panSem.RStruct[ValWord fa;ValWord da]))by(unfold en;rewrite Yhx by discriminate;exact La).
lazymatch type of B2 with evaluate(Seq ?st _,_)=_=>destruct(YaG st _ _ _ _ eq_refl B2)as(v1&First&After)end.
lazymatch type of First with evaluate(panLang.Store _ ?ve,_)=_=>destruct(YdIV _ _ _ _ _ First(YdQ en(strlit "ev")ev 32 ltac:(rewrite Gen;exact Ev))(fun v H=>Yd9T en ve v eq_refl H))as(Gv1&Lv1&Cv1&w1&Vw1&At1&_)end.
destruct(YKX _ _ _ _ Vw1)as(x1&y1&X1&Y1&Ew);injection Ew as ->.
cbn[eval]in X1;rewrite Ven in X1;injection X1 as<-.
cbn[eval]in Y1;rewrite Lan in Y1;cbn in Y1;injection Y1 as<-.
assert(Cv1':code v1=Yi)by(rewrite Cv1;exact Cen).
destruct(Ybd _ _ _ _ _ _ _ _ After)as(vs2&pc2&ls2&rt2&val2&z2&u3&Args2&Look2&Body2&Tail2&_).
assert(Lv1s2:FLOOKUP(locals v1)(strlit "s2")=Some(YjS a2 b2 c2 d2)).
{ rewrite Lv1;unfold en;rewrite Yhx by discriminate;unfold m1;rewrite YkJ by discriminate;exact L3. }
assert(Lv1n2:FLOOKUP(locals v1)(strlit "n2")=Some(YjS h2 i2 j2 k2)).
{ rewrite Lv1;unfold en;rewrite Yhx by discriminate;unfold m1;rewrite YkJ by discriminate;exact L4. }
cbn[extra.OPT_MMAP eval]in Args2;rewrite Lv1s2,Lv1n2 in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite Cv1',Dc1 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Body2 with evaluate(_,?en)=_=>set(en2:=en)in Body2 end.
assert(Ce2:code en2=Yi)by exact Cv1'.
pose proof Body2 as Q2;apply YdFz in Q2;[|exact Ce2];destruct Q2 as(fb&db& -> &Bdb).
destruct(YdGr en2 z2 _ Ce2 Body2)as(f2' &d2' &Eq2&Alb);injection Eq2 as<- <-.
assert(Wcd:w2n(cur+da)%w=w2n cur+w2n da)by(apply wadd40;lia).
assert(Mv1:mapped v1)by(destruct M as(_&D);split;[exact Cv1'|destruct(evaluate_invariants _ _ _ _ First)as(Dm&_);destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_);rewrite Dm;change(memaddrs z=SourceSemantics.ordinaryDomain);rewrite Dz;exact D]).
assert(Cov2:fb<>Ykj ->YhX h2 i2 j2 k2=n2w 0 \/w2n(YhX a2 b2 c2 d2)+w2n(YhX h2 i2 j2 k2)<=w2n(cur+da)%w+w2n db).
{ apply(YdHl en2 z2 ev(cur+da)%w a2 b2 c2 d2 h2 i2 j2 k2 fb db(Mv1:mapped en2)Fr); [unfold YF;change(FLOOKUP(globals v1)(strlit "ev")=Some(ValWord ev));rewrite Gv1,Gen;exact Ev|exact At1|rewrite Wcd,N.Div0.add_mod,Al,Ala;reflexivity|unfold en2;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|unfold en2;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Body2]. }
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(m2:=st)in Tail2 end.
assert(Lb2:FLOOKUP(locals m2)(strlit "b")=Some(panSem.RStruct[ValWord fb;ValWord db]))by(unfold m2;exact(Yrf _ _ _ _)).
assert(La2:FLOOKUP(locals m2)(strlit "a")=Some(panSem.RStruct[ValWord fa;ValWord da])).
{ unfold m2;rewrite YkJ by discriminate;rewrite Lv1;exact Lan. }
lazymatch type of Tail2 with evaluate(Seq ?st _,_)=_=>destruct(YaG st _ _ _ _ eq_refl Tail2)as(v2&Second&Last)end.
destruct(Ybr _ _ _ _ Second)as(Lv2&_).
lazymatch type of Last with evaluate(Seq(If ?g ?ea panLang.Skip)?lb,?st)=(_,?tt)=>destruct(Y95 st tt g ea lb _ eq_refl Last)as(gw2&G2&B3)end.
destruct(eq_guard v2 _ _ gw2 fb db G2 ltac:(rewrite Lv2;exact Lb2))as(H0&H1).
destruct(bool_decide(gw2=n2w 0))eqn:Wz2 in B3.
2:{ exfalso;apply Yvs in B3;cbn[eval]in B3;rewrite Lv2,Lb2 in B3;injection B3 as -> ->.
apply Fin,H1;intro E0;rewrite(proj2(bool_decide_spec _)E0)in Wz2;discriminate Wz2. }
apply bool_decide_spec in Wz2;specialize(Cov2(H0 Wz2)).
apply Yvs in B3;cbn[eval extra.OPT_MMAP]in B3;rewrite Lv2,La2,Lb2 in B3;cbn in B3.
injection B3 as Ef Ed.
assert(Wdl:w2n dl=w2n da+w2n db).
{ rewrite<-Ed;change(w2n(da+(db+n2w 0))%w=w2n da+w2n db);rewrite(proj1 WORD_ADD_0);apply wadd;change(dimword 64)with 18446744073709551616;lia. }
split;[destruct Cov1 as[Z|Le];[left;exact Z|right;lia]|destruct Cov2 as[Z|Le];[left;exact Z|right;rewrite Wcd in Le;lia]].
Qed.
Lemma W_mg {F} ev mem cur cap g(s:state 64 F)b ls k v z r:Wst ev mem cur cap g s ->evaluate(b,set_locals ls(dec_clock s))=(r,z) ->memory z=memory s ->globals z=globals s ->Wst ev mem cur cap g(set_var k v(set_locals(locals s)z)).
Proof.
intros(C&M&G&C24&C32&C40)E Mz Gz.
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E);exact C|].
split;[exact(YI _ _ _ _ E(M:mapped(set_locals ls(dec_clock s))))|].
split;[cbn[globals set_var set_locals];rewrite Gz;exact G|].
unfold Yl;cbn[memory set_var set_locals];rewrite Mz;repeat split;assumption.
Qed.
Example mcopy_keys:preserves_key(strlit "heap_ptr")7(strlit "extend_memory")=true/\preserves_key(strlit "ev")7(strlit "memcpy")=true.
Proof. split;vm_compute;reflexivity. Qed.
End QbEl.
Module QbEm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa4 QbI Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ Qaa Qaq.
Import QbI RunInvCont Qi9.
Import Qq3 SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 CoreSites3 Qbe QwH SiteTracker Qtc Qss Qwx Qam Qkr Qir QwO Qjy QvR QkO QfR Qwf Qc9 Qbr QpM Qa7 Qe0 QaeQ QaeR Qpy QrZ Qa4 Qad Qax Qbt Qvq QbEl.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbD7 QRd Qbv.
Theorem YfUG {F}(e u:state 64 F)q args(ev mem cur cap gas sp0 hp:word 64):mapped e ->YH ev ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->Yl e ev 16=panSem.Word sp0 ->Yl e ev 24=panSem.Word mem ->Yl e ev 32=panSem.Word cur ->Yl e ev 40=panSem.Word cap ->Yl e ev 64=panSem.Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(globals e)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->lreach(Yh guestFn_op_mcopy)e q u ->YJ q(strlit "memcpy")args ->exists dv nv,(forall d' s' n',extra.OPT_MMAP(eval u)args=Some[ValWord d';ValWord s';ValWord n'] ->d'=dv/\n'=nv) /\ FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\ ((dv=hp/\ w2n dv+w2n nv<=scratchStart) \/exists buf off len,dv=(buf+off)%w/\Yl u ev 24=panSem.Word buf/\Yl u ev 32=panSem.Word len/\w2n off+w2n nv<=w2n len).
Proof.
intros M Fr Ev S16 M24 M32 M40 M64 Gb Al Small Hp Hhp R Here.
destruct(Yuu ev Fr)as(Hi&Lo0);change scratchEnd with 2965299200 in Hi.
change(w2n cur<=2965299200)in Small.
pose proof(off_ne ev Fr)as NO.
assert(W0:Wst ev mem cur cap(globals e)e)by(split;[exact(proj1 M)|split;[exact M|repeat split;assumption]]).
assert(Dsat:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",YhN)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
unfold Yh in R;cbn[guestFn_op_mcopy body]in R.
  destruct(YmD _ _ _ _ _ _ _ _ R)as[(-> &_)|(b1&ls1&rt1&v1&z1&En1&E1&Sh1&R1)];[notsite Here|].
destruct(W_pop ev mem cur cap _ e b1 ls1 rt1(strlit "dst")v1 z1 sp0 W0 Fr Ev S16 En1 E1)as(W1&S1&G1).
destruct(YGR v1 Sh1)as(a&b&c&d& ->).
set(s1:=set_var _ _ _)in R1,W1,S1.
destruct(YmD _ _ _ _ _ _ _ _ R1)as[(-> &_)|(b2&ls2&rt2&v2&z2&En2&E2&Sh2&R2)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s1 b2 ls2 rt2(strlit "src")v2 z2 _ W1 Fr Ev S1 En2 E2)as(W2&S2&G2).
destruct(YGR v2 Sh2)as(a' &b' &c' &d' & ->).
set(s2:=set_var _ _ _)in R2,W2,S2.
destruct(YmD _ _ _ _ _ _ _ _ R2)as[(-> &_)|(b3&ls3&rt3&v3&z3&En3&E3&Sh3&R3)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s2 b3 ls3 rt3(strlit "len")v3 z3 _ W2 Fr Ev S2 En3 E3)as(W3&S3&G3).
destruct(YGR v3 Sh3)as(h&i&j&k& ->).
set(s3:=set_var _ _ _)in R3,W3,S3.
assert(Ld3:FLOOKUP(locals s3)(strlit "dst")=Some(quad a b c d))by(unfold s3,s2;rewrite !YkJ by discriminate;unfold s1;exact(Yrf _ _ _ _)).
assert(Ls3:FLOOKUP(locals s3)(strlit "src")=Some(quad a' b' c' d'))by(unfold s3;rewrite YkJ by discriminate;unfold s2;exact(Yrf _ _ _ _)).
assert(Ll3:FLOOKUP(locals s3)(strlit "len")=Some(quad h i j k))by(unfold s3;exact(Yrf _ _ _ _)).
  destruct(YmD _ _ _ _ _ _ _ _ R3)as[(-> &_)|(b4&ls4&rt4&v4&z4&En4&E4&Sh4&R4)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s3(strlit "sat_word")_ b4 ls4 rt4(strlit "n")v4 z4 W3 ltac:(vm_compute;reflexivity)En4 E4)as(W4&Mz4).
destruct(Yo1 s3 _ _ b4 ls4 rt4 _ _ _[quad h i j k](proj1 W3)Dsat En4 ltac:(cbn[extra.OPT_MMAP eval];rewrite Ll3;reflexivity))as(-> & ->).
assert(FLv:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",YhN)],[quad h i j k]))(dec_clock s3)))(strlit "v")=Some(YjS h i j k))by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdHi _ z4 h i j k v4 FLv E4)as ->.
set(s4:=set_var _ _ _)in R4,W4.
destruct(YmD _ _ _ _ _ _ _ _ R4)as[(-> &_)|(b5&ls5&rt5&v5&z5&En5&E5&Sh5&R5)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s4(strlit "words_of")_ b5 ls5 rt5(strlit "w")v5 z5 W4 ltac:(vm_compute;reflexivity)En5 E5)as(W5&Mz5).
destruct v5 as[[wv]|fs5|nm5 fs5];try discriminate Sh5.
set(s5:=set_var _ _ _)in R5,W5.
assert(Ld5:FLOOKUP(locals s5)(strlit "dst")=Some(quad a b c d))by(unfold s5,s4;rewrite !YkJ by discriminate;exact Ld3).
assert(Ls5:FLOOKUP(locals s5)(strlit "src")=Some(quad a' b' c' d'))by(unfold s5,s4;rewrite !YkJ by discriminate;exact Ls3).
assert(Ll5:FLOOKUP(locals s5)(strlit "len")=Some(quad h i j k))by(unfold s5,s4;rewrite !YkJ by discriminate;exact Ll3).
  destruct(YmD _ _ _ _ _ _ _ _ R5)as[(-> &_)|(b6&ls6&rt6&v6&z6&En6&E6&Sh6&R6)];[notsite Here|].
assert(Dc2:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
destruct(Yo1 s5 _ _ b6 ls6 rt6 _ _ _[quad a' b' c' d';quad h i j k;quad a b c d;quad h i j k](proj1 W5)Dc2 En6 ltac:(cbn[extra.OPT_MMAP eval];rewrite Ls5,Ll5,Ld5;reflexivity))as(-> & ->).
lazymatch type of E6 with evaluate(_,?en)=_=>set(en6:=en)in E6 end.
destruct W5 as(C5&M5&G5&C24_5&C32_5&C40_5).
assert(Ev6:FLOOKUP(globals en6)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals s5)(strlit "ev")=Some(ValWord ev));rewrite G5;exact Ev).
destruct(YdGu en6 z6 v6 C5 E6)as(fee&dl& -> &Bdl&Aldl).
destruct(YTU en6 z6 ev cur _ C5 Ev6 C32_5 E6)as(Mz6&Gz6).
assert(Cov:fee<>Ykj ->YhX h i j k=n2w 0 \/w2n(YhX a b c d)+w2n(YhX h i j k)<=w2n cur+w2n dl).
{ intro Fn;refine(proj2(YfUF en6 z6 ev cur a' b' c' d' h i j k a b c d h i j k fee dl(M5:mapped en6)Fr Ev6 C32_5 Al ltac:(lia)_ _ _ _ E6 Fn));unfold en6;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(W6:Wst ev mem cur cap(globals e)(set_var(strlit "x")(panSem.RStruct[ValWord fee;ValWord dl])(set_locals(locals s5)z6)))by exact(W_mg ev mem cur cap _ s5 _ _ _ _ z6 _(conj C5(conj M5(conj G5(conj C24_5(conj C32_5 C40_5)))))E6 Mz6 Gz6).
set(s6:=set_var _ _ _)in R6,W6.
assert(Gas6:Yl s6 ev 64=panSem.Word gas).
{ unfold Yl,s6;cbn[memory set_var set_locals];rewrite Mz6;change(memory s5(ev+n2w 64)%w=Word gas);unfold s5;cbn[memory set_var set_locals];rewrite Mz5;unfold s4;cbn[memory set_var set_locals];rewrite Mz4;unfold s3;cbn[memory set_var set_locals];rewrite G3;unfold s2;cbn[memory set_var set_locals];rewrite G2;unfold s1;cbn[memory set_var set_locals];rewrite G1;exact M64. }
assert(Lw6:FLOOKUP(locals s6)(strlit "w")=Some(ValWord wv))by(unfold s6;rewrite YkJ by discriminate;unfold s5;exact(Yrf _ _ _ _)).
assert(Lx6:FLOOKUP(locals s6)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s6;exact(Yrf _ _ _ _)).
  destruct(YmD _ _ _ _ _ _ _ _ R6)as[(-> &_)|(b7&ls7&rt7&v7&z7&En7&E7&Sh7&R7)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s6(strlit "add_sat")_ b7 ls7 rt7(strlit "cost")v7 z7 W6 ltac:(vm_compute;reflexivity)En7 E7)as(W7&Mz7).
assert(Dadd:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
pose proof En7 as(vs7&A7&_&_).
cbn[extra.OPT_MMAP eval]in A7;rewrite Lw6,Lx6 in A7;cbn in A7.
destruct(Yo1 s6 _ _ b7 ls7 rt7 _ _ _ vs7(proj1 W6)Dadd En7 A7)as(-> & ->).
injection A7 as<-.
lazymatch type of E7 with evaluate(_,?en)=_=>set(aen:=en)in E7 end.
assert(Hb:Ya aen(strlit "b")fee)by(unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ha:exists xa,Ya aen(strlit "a")xa)by(eexists;unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Ha as(xa&Ha).
destruct v7 as[[tot]|fs7|nm7 fs7];try discriminate Sh7.
set(s7:=set_var _ _ _)in R7,W7.
assert(Gas7:Yl s7 ev 64=panSem.Word gas)by(unfold Yl,s7;cbn[memory set_var set_locals];rewrite Mz7;exact Gas6).
  destruct(lreach_seq _ _ _ _ _ R7)as[(-> &_)|[Rl|(w8&E8&R8)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E8)as(b8&ls8&rt8&v8&z8&En8&Eb8& ->).
assert(Dcg:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct(Yo1 s7 _ _ b8 ls8 rt8 _ _ _[ValWord tot](proj1 W7)Dcg En8 ltac:(cbn[extra.OPT_MMAP eval];unfold s7;rewrite Yrf;reflexivity))as(-> & ->).
lazymatch type of Eb8 with evaluate(_,?en)=_=>set(gen:=en)in Eb8 end.
destruct W7 as(C7&M7&G7&C24_7&C32_7&C40_7).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(unfold gen;cbn[globals set_locals dec_clock set_clock];rewrite G7;exact Ev).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ld:eval gen(Ybc(strlit "ev")64)=Some(ValWord gas)).
{ apply(Yfl gen ev 64 gas EvG);[exact(Ycr gen ev 64(M7:mapped gen)Fr ltac:(lia)eq_refl)|exact Gas7]. }
destruct(YWQ gen z8 ev gas tot v8 EvG Amt Ld Eb8)as(after&_&Debit).
assert(Fin:fee<>Ykj).
{ intro Ff;subst fee;destruct(decide(ValWord tot=ValWord Ykj))as[Eq|NE].
- injection Eq as ->;change(w2n Ykj)with 18446744073709551615 in Debit;lia.
- destruct(YdGo aen z7 xa Ykj(ValWord tot)Ha Hb E7 NE)as(sum&Es&Ex);injection Es as<-.
change(w2n Ykj)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YKq gen z8 ev v8 EvG Eb8)as(Gz8&Mz8).
set(s8:=set_locals(locals s7)z8)in R8.
assert(W8:Wst ev mem cur cap(globals e)s8).
{ split;[unfold s8;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb8);exact C7|].
split;[exact(YI _ _ _ _ Eb8(M7:mapped gen))|].
split;[unfold s8;cbn[globals set_locals];rewrite Gz8;exact G7|].
unfold Yl,s8;cbn[memory set_locals];rewrite !Mz8 by(apply NO;clear;lia);repeat split;assumption. }
assert(Lx8:FLOOKUP(locals s8)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s8,s7;cbn[set_locals locals];rewrite YkJ by discriminate;exact Lx6).
  destruct(lreach_seq _ _ _ _ _ R8)as[(-> &_)|[Rl|(w12&E12&R12)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E12)as(b12&ls12&rt12&v12&z12&En12&Eb12& ->).
assert(Dem:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
pose proof En12 as(vs12&_&Lk12&_).
destruct(Yo1 s8 _ _ b12 ls12 rt12 _ _ _[ValWord dl](proj1 W8)Dem En12 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lx8;reflexivity))as(-> & ->).
lazymatch type of Eb12 with evaluate(_,?en)=_=>set(een:=en)in Eb12 end.
assert(HPz:FLOOKUP(globals z12)(strlit "heap_ptr")=Some(ValWord hp)).
{ rewrite(proj1 W8)in Lk12;rewrite(YbM(strlit "heap_ptr")7(strlit "extend_memory")(proj1 mcopy_keys)vs12 _ _ _ Lk12 een z12 _(proj1 W8)Eb12).
change(FLOOKUP(globals s8)(strlit "heap_ptr")=Some(ValWord hp));rewrite(proj1(proj2(proj2 W8)));exact Hp. }
change(evaluate(Ydm,een)=(Some(panSem.Return v12),z12))in Eb12;rewrite expand_is in Eb12.
destruct W8 as(C10&M10&G10&C24_10&C32_10&C40_10).
assert(Ge:globals een=globals e)by exact G10.
assert(Act:YF een ev)by(unfold YF;rewrite Ge;exact Ev).
assert(L:Yl een ev 32=Word(n2w(w2n cur)))by(rewrite n2w_w2n;exact C32_10).
assert(Sz:Ya een(strlit "expand_by")(n2w(w2n dl)))by(rewrite n2w_w2n;unfold een,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(E12':evaluate(Ydm,een)=(Some(panSem.Return v12),z12))by(rewrite expand_is;exact Eb12).
pose proof(expansion_result_length een z12 ev(w2n cur)(w2n dl)v12(M10:mapped een)Fr Act L Sz E12')as T32.
rewrite<-word_add_n2w,!n2w_w2n in T32.
set(buf:=load_table(memory z12)ev 24).
assert(T24:Yl z12 ev 24=Word buf)by(unfold Yl,buf,load_table;apply loaded_word).
assert(Te:FLOOKUP(globals z12)(strlit "ev")=Some(ValWord ev)).
{ rewrite(YdFp een z12(strlit "ev")v12 ltac:(cbn;tauto)C10 E12');exact Act. }
set(s12:=set_locals(locals s8)z12)in R12.
assert(C12:code s12=Yi)by(unfold s12;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb12);exact C10).
assert(M12:mapped s12)by exact(YI _ _ _ _ Eb12(M10:mapped een)).
assert(Ln12:FLOOKUP(locals s12)(strlit "n")=Some(ValWord(YhX h i j k))).
{ unfold s12;cbn[set_locals locals];unfold s8,s7;cbn[set_locals locals];rewrite !YkJ by discriminate;unfold s6,s5;rewrite !YkJ by discriminate;unfold s4;exact(Yrf _ _ _ _). }
assert(Ld12:FLOOKUP(locals s12)(strlit "dst")=Some(quad a b c d)).
{ unfold s12;cbn[set_locals locals];unfold s8,s7;cbn[set_locals locals];rewrite !YkJ by discriminate;unfold s6;rewrite YkJ by discriminate;exact Ld5. }
assert(Ls12:FLOOKUP(locals s12)(strlit "src")=Some(quad a' b' c' d')).
{ unfold s12;cbn[set_locals locals];unfold s8,s7;cbn[set_locals locals];rewrite !YkJ by discriminate;unfold s6;rewrite YkJ by discriminate;exact Ls5. }
assert(Ev12:FLOOKUP(globals s12)(strlit "ev")=Some(ValWord ev))by exact Te.
  destruct(lreach_seq _ _ _ _ _ R12)as[(-> &_)|[Rl|(w13&E13&R13)]];[notsite Here| |].
2:{ destruct(lreach_seq _ _ _ _ _ R13)as[(-> &_)|[Rl|(w14&_&Rr)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
apply YJf in Rr;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(YdNE _ _ _ _ _ _ Rl)as[(-> &_)|(gw&Gw&Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply YJf in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
assert(NZ:YhX h i j k<>n2w 0).
{ intro Z;cbn[eval]in Gw;rewrite Ln12,Z in Gw;vm_compute in Gw;injection Gw as<-;vm_compute in Nz;discriminate Nz. }
destruct(Cov Fin)as[Z|Win];[contradiction|].
  destruct(YmD _ _ _ _ _ _ _ _ Rb)as[(-> &_)|(b14&ls14&rt14&v14&z14&En14&E14&Sh14&R14)];[notsite Here|].
destruct(Yo1 s12 _ _ b14 ls14 rt14 _ _ _[quad a b c d]C12 Dsat En14 ltac:(cbn[extra.OPT_MMAP eval];rewrite Ld12;reflexivity))as(-> & ->).
assert(FLd:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",YhN)],[quad a b c d]))(dec_clock s12)))(strlit "v")=Some(YjS a b c d))by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdHi _ z14 a b c d v14 FLd E14)as ->.
destruct(YAW s12 z14(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C12 En14 E14)as(Mz14&Gz14).
set(s14:=set_var _ _ _)in R14.
  destruct(YmD _ _ _ _ _ _ _ _ R14)as[(-> &_)|(b15&ls15&rt15&v15&z15&En15&E15&Sh15&R15)];[notsite Here|].
assert(C14:code s14=Yi)by(unfold s14;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E14);exact C12).
destruct(YAW s14 z15(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C14 En15 E15)as(Mz15&Gz15).
set(s15:=set_var _ _ _)in R15.
  destruct(YmD _ _ _ _ _ _ _ _ R15)as[(-> &_)|(b16&ls16&rt16&v16&z16&En16&E16&Sh16&R16)];[notsite Here|].
assert(C15:code s15=Yi)by(unfold s15;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E15);exact C14).
destruct(YAW s15 z16(strlit "heap_mark")_ _ _ _ _ ltac:(vm_compute;reflexivity)C15 En16 E16)as(Mz16&Gz16).
set(s16:=set_var _ _ _)in R16.
assert(C16:code s16=Yi)by(unfold s16;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E16);exact C15).
assert(Mem16:memory s16=memory s12)by(unfold s16;cbn[memory set_var set_locals];rewrite Mz16;unfold s15;cbn[memory set_var set_locals];rewrite Mz15;unfold s14;cbn[memory set_var set_locals];exact Mz14).
assert(Glb16:globals s16=globals s12)by(unfold s16;cbn[globals set_var set_locals];rewrite Gz16;unfold s15;cbn[globals set_var set_locals];rewrite Gz15;unfold s14;cbn[globals set_var set_locals];exact Gz14).
assert(Ln16:FLOOKUP(locals s16)(strlit "n")=Some(ValWord(YhX h i j k)))by(unfold s16,s15,s14;rewrite !YkJ by discriminate;exact Ln12).
  destruct(YmD _ _ _ _ _ _ _ _ R16)as[(-> &_)|(b17&ls17&rt17&v17&z17&En17&E17&Sh17&R17)];[notsite Here|].
pose proof En17 as(vs17&A17&Lk17&_);rewrite C16 in Lk17.
destruct(Yed _ _ _ _ _ _ _ _ Yey Lk17)as(m& -> &Arg& ->).
cbn[extra.OPT_MMAP eval]in A17;rewrite Ln16 in A17;injection A17 as<-.
destruct(Yd8(set_locals ls17(dec_clock s16))z17(YhX h i j k)v17 C16 Arg E17)as(pp&Hp' &Room&Upper& -> &Mz17&Gz17).
assert(Epp:pp=hp).
{ change(FLOOKUP(globals s16)(strlit "heap_ptr")=Some(ValWord pp))in Hp';rewrite Glb16 in Hp';unfold s12 in Hp';cbn[globals set_locals]in Hp';rewrite HPz in Hp';injection Hp' as<-;reflexivity. }
subst pp.
assert(Bpp:w2n hp+w2n(YhX h i j k)<=scratchStart).
{ change(w2n Yy)with 2952790016 in*;change scratchStart with 2952790016 in*;specialize(Room Hhp);lia. }
set(s17:=set_var _ _ _)in R17.
assert(C17:code s17=Yi)by(unfold s17;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E17);exact C16).
assert(Mem17:memory s17=memory s12)by(unfold s17;cbn[memory set_var set_locals];rewrite Mz17;exact Mem16).
assert(Ev17:FLOOKUP(globals s17)(strlit "ev")=Some(ValWord ev)).
{ unfold s17;cbn[globals set_var set_locals];rewrite Gz17;cbn[globals set_locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|rewrite Glb16;exact Ev12]. }
assert(Lt17:FLOOKUP(locals s17)(strlit "tmp")=Some(ValWord hp))by(unfold s17;exact(Yrf _ _ _ _)).
assert(Ln17:FLOOKUP(locals s17)(strlit "n")=Some(ValWord(YhX h i j k)))by(unfold s17;rewrite YkJ by discriminate;exact Ln16).
assert(Ld17:FLOOKUP(locals s17)(strlit "d")=Some(ValWord(YhX a b c d)))by(unfold s17,s16,s15;rewrite !YkJ by discriminate;unfold s14;exact(Yrf _ _ _ _)).
  destruct(lreach_seq _ _ _ _ _ R17)as[(-> &_)|[RM1|(w18&E18&R18)]];[notsite Here| |].
{ apply YGb in RM1;destruct RM1 as(-> & ->).
exists hp,(YhX h i j k);split;[|split;[exact Ev17|left;exact(conj eq_refl Bpp)]].
cbn[YJ]in Here;destruct Here as[_ Ea];subst args.
intros dd ss nn A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1&_&A3).
cbn[eval]in A1,A3;rewrite Lt17 in A1;rewrite Ln17 in A3;injection A1 as ->;injection A3 as ->;split;reflexivity. }
destruct(call_none _ _ _ _ E18)as(b18&ls18&rt18&v18&z18&En18&Eb18& ->).
assert(Keep18:forall o,o=24 \/o=32 ->memory z18(ev+n2w o)%w=memory s17(ev+n2w o)%w).
{ intros o Ho.
assert(Av:YdN8 s17[Var Local(strlit "tmp");Op asm.Add[panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 24)]);Var Local(strlit "s")];Var Local(strlit "n")](ev+n2w o)%w).
{ intros dd ss nn A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1&_&A3).
cbn[eval]in A1,A3;rewrite Lt17 in A1;rewrite Ln17 in A3;injection A1 as<-;injection A3 as<-.
rewrite Yq by(change(dimword 64)with 18446744073709551616;clear -Hi Ho;destruct Ho as[-> | ->];lia).
clear -Bpp Lo0 Hi Ho;change scratchStart with 2952790016 in*;split;[change(dimword 64)with 18446744073709551616;lia|split;[change(dimword 64)with 18446744073709551616;lia|right;destruct Ho as[-> | ->];lia]]. }
exact(Yh0 b18(set_locals ls18(dec_clock s17))_ C17(YdN9 s17 _ b18 ls18 rt18 _ C17 En18 Av)(b18,set_locals ls18(dec_clock s17))(reached_root _ _)(QbI.checked_callee _ _ _ _ _ _ C17 En18)_ z18 Eb18). }
assert(Ev18:FLOOKUP(globals z18)(strlit "ev")=Some(ValWord ev)).
{ pose proof En18 as(vs18&_&Lk18&_);rewrite C17 in Lk18.
rewrite(YbM(strlit "ev")7(strlit "memcpy")(proj2 mcopy_keys)vs18 _ _ _ Lk18(set_locals ls18(dec_clock s17))z18 _ C17 Eb18);exact Ev17. }
destruct(lreach_seq _ _ _ _ _ R18)as[(-> &_)|[RM2|(w19&_&R19)]];[notsite Here| |].
2:{ apply lreach_plain in R19;subst q;notsite Here. }
apply YGb in RM2;destruct RM2 as(-> & ->).
assert(G24:Yl(set_locals(locals s17)z18)ev 24=panSem.Word buf).
{ unfold Yl;cbn[memory set_locals];rewrite(Keep18 24(or_introl eq_refl));rewrite Mem17;unfold s12;cbn[memory set_locals];exact T24. }
assert(G32:Yl(set_locals(locals s17)z18)ev 32=panSem.Word(cur+dl)%w).
{ unfold Yl;cbn[memory set_locals];rewrite(Keep18 32(or_intror eq_refl));rewrite Mem17;unfold s12;cbn[memory set_locals];exact T32. }
exists(buf+YhX a b c d)%w,(YhX h i j k);split;[|split;[exact Ev18|right]].
- cbn[YJ]in Here;destruct Here as[_ Ea];subst args.
intros dd ss nn A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1&_&A3).
destruct(YKX _ _ _ _ A1)as(aa1&bb1&L1&B1&Ed);injection Ed as ->.
pose proof(ev_load _ ev 24 _ buf Ev18 L1 G24)as Ha1;injection Ha1 as ->.
cbn[eval locals set_locals]in B1;rewrite Ld17 in B1;injection B1 as ->.
cbn[eval locals set_locals]in A3;rewrite Ln17 in A3;injection A3 as ->.
split;reflexivity.
- exists buf,(YhX a b c d),(cur+dl)%w;split;[reflexivity|split;[exact G24|split;[exact G32|]]].
rewrite wadd by(change(dimword 64)with 18446744073709551616;clear -Small Bdl;lia);exact Win.
Qed.
End QbEm.
Module QbEn.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QT QN QJ Qgr QmN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab QaA Qak QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp QaX Qcs Qef.
Import SourceSemantics.
Local Opaque guestAst.
Import Q1E QbCl QbCq QbCu QbCt QfW.
Import HostMemory.
Import QrV QbD0.
Import lemmas.
Import Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qa3 QbDC.
Import QbDE QYh Qgh QaY QeS Qex QpL Qae Qad Qbt Qax Qeu.
Theorem YfUH {F}(s t:state 64 F)mark:code s=Yi ->Yn s mark ->evaluate(YS5,s)=(None,t) ->Yn t mark/\ forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Hp E;unfold YS5 in E.
destruct(YbUv _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&z&_&Look&Run&Tail& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C YPK Look)as ->.
destruct(YmR(set_locals ls(dec_clock s))u(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YbUv _ _ _ _ _ _ _ Tail)as(av&body&ps&sh&tmp&fin&last&_&Lalloc&Alloc&Copies& ->).
lazymatch type of Copies with evaluate(_,?st)=_=>set(head:=st)in*end.
assert(Mk:Ya head(strlit "mark")mark)by(unfold head,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(seq_none _ _ _ _ Copies)as(mid&First&Rest).
destruct(seq_none _ _ _ _ Rest)as(after&Second&Release).
assert(Ma:Ya after(strlit "mark")mark)by(unfold Ya;rewrite(Yil _ _ _ _ Second),(Yil _ _ _ _ First);exact Mk).
assert(Ca:code after=Yi).
{ rewrite(evaluate_code_invariant _ _ _ _ Second),(evaluate_code_invariant _ _ _ _ First).
change(code fin=Yi);rewrite(evaluate_code_invariant _ _ _ _ Alloc);exact C. }
assert(Ce:code en=Yi)by exact C.
rewrite Ce in Lalloc.
destruct(Yed _ _ _ _ _ _ _ _ Yey Lalloc)as(bytes&_&Arg& ->).
destruct(Yd8(set_locals ps(dec_clock en))fin bytes tmp Ce Arg Alloc)as(h&Orig&Room&Limit&Tmp&Mem&G).
assert(CopyGlobals:forall(x y:state 64 F)args,code x=Yi ->evaluate(Call(Some(None,None))(strlit "memcpy")args,x)=(None,y) ->globals y=globals x).
{ intros x y args Cx Ecopy;destruct(YbP _ _ _ _ _ Ecopy Logic.I)as(vals&pc2&ls2&rt2&rv2&z2&_&Look2&Run2&_& ->).
assert(Sig:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Sig Look2)as ->;exact(YOW(set_locals ls2(dec_clock x))z2 _ Cx Run2). }
assert(Chead:code head=Yi)by(change(code fin=Yi);rewrite(evaluate_code_invariant _ _ _ _ Alloc);exact Ce).
pose proof(CopyGlobals _ _ _ Chead First)as Ga.
pose proof(CopyGlobals _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ First)Chead)Second)as Gb.
destruct(YbVx after last mark Ca Ma Release)as(_&_&Gr).
split.
- change(Yn last mark);unfold Yn;rewrite Gr,FLOOKUP_UPDATE;reflexivity.
- intros key Ne;change(FLOOKUP(globals last)key=FLOOKUP(globals s)key).
rewrite Gr,Gb,Ga;change(FLOOKUP(globals fin|+ (strlit "heap_ptr",ValWord mark))key=FLOOKUP(globals s)key).
rewrite G,!FLOOKUP_UPDATE;destruct(decide(strlit "heap_ptr"=key));congruence||reflexivity.
Qed.
Import Qd0 QrV Qbo.
Lemma YfUI {F}(s t:state 64 F)r:code s=Yi ->evaluate(YS5,s)=(r,t) ->YaX r ->r=None.
Proof.
intros C Run Flow;pose proof(YfU YS5 eq_refl s t r Run)as Ordinary.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try reflexivity.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Ylq _(YkU 6)YS5 ltac:(vm_compute;reflexivity)s t ex C Run).
Qed.
End QbEn.
Module QbEo.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qgr Qb6 QmN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qap FrameIterationWork Qaj.
Import Parameters.
Import Qbp QaX Qcs Qef.
Import SourceSemantics.
Import Qb6.
Local Opaque guestAst.
Import Q1E QQ QbCl QbCq QbCu QbCt Qbv QfW.
Import HostMemory.
Import QbD0 Qs6.
Import lemmas.
Import Qqf QbD6 Qjy Qarr Qbv Qee.
Import Qe0 SiteTracker.
Import QbDC Qa3 Qr7.
Section Dispatch.
Context {input:InputBlob} {ctxt:list(stcname*struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:Yhl start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start Yz s.
Variables ev rec:word 64.
Hypothesis Fr:YH ev.
Let P:=fun x:state 64 HostMemory.HostMemory=>YjK x ev rec.
Let transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y:=fun x y Eq _ _=>Yt5 x y ev rec Eq.
Hypothesis Funds:w2n(load_table(memory s)ev 64)<=200000000.
Hypothesis Aligned:YdU s ev.
End Dispatch.
End QbEo.
Module QbEp.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qgr Qb6 QmN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qap FrameIterationWork Qaj.
Import Parameters.
Import QdE Qbp Qaq QaX Qcs Qef.
Import SourceSemantics.
Import Qb6.
Local Opaque guestAst.
Import Q1E QQ QbCl QbCq QbCu QbD QbCt Qbv QfW.
Import HostMemory.
Import QbK Qaq QbD0.
Import lemmas.
Import Qqf QbD6 Qjy Qarr Qbv Qee.
Import Qe0 SiteTracker.
Import QbDC Qa3 Qr7.
Section Dispatch.
Context {input:InputBlob} {ctxt:list(stcname*struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:Yhl start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start Yz s.
Variables ev rec bs pl rows n bo arr tx log msg fence first:word 64.
Variable builder:Qas.builder_region.
Variables a b:Qat.table_instance.
Hypothesis Fr:YH ev.
Let P:=fun(x:state 64 HostMemory.HostMemory)=>Ygl x ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yad x ev.
Let transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y:=YfJL ev rec bs pl rows n bo arr tx log msg fence first builder a b.
Let calls:forall st g argv,YfJK g=true ->YJ st g argv ->YcR Yz s P st g argv:= @YfJN input ctxt s0 k D M Pairs s At ev rec bs pl rows n bo arr tx log msg fence first builder a b Fr.
Hypothesis Funds:w2n(load_table(memory s)ev 64)<=200000000.
Hypothesis Aligned:YdU s ev.
End Dispatch.
End QbEp.
Module Qnf.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qgr QmN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qot.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap Qaa QZ Qgk QaG QaH QJ Qaf QY Qa3 FrameIterationWork Qao Qay QaP Qab QaA Qak QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qfx Qap Qaa Qac FrameIterationWork Qaj Qbc Qfa.
Import Parameters.
Import Qct Qbp Qaq QaX Qcs Qef.
Import SourceSemantics.
Local Opaque guestAst.
Import Q1E QQ QbCl QbCq QAb QbCu Qi9 QbD QbCt Qar Qbv QfW.
Import HostMemory.
Import QrV QaV QbK Qaq Qgz QbD0 QBV Qs6 QdU.
Import lemmas.
Import Qqf QbD6 Qjy QaZ Qvx Qco QfQ QJU QDZ Qarr Qbv Qee.
Import QTR Qe0 SiteTracker.
Import QbDD QbDC Qa3 Qae QrZ Qeu Qf2 Qvq Qr7 Qad Qaf QbDE Qbo Qes QbI QaQ QU8.
Import QbEk QbEm QbD9 Qa4.
  Theorem mcopy_record_word {F}(en u:state 64 F)q args(ev rec mem cur cap gas height hp addr tp:word 64):mapped en ->YH ev ->YF en ev ->Yl en ev 16=Word height ->Yl en ev 24=Word mem ->Yl en ev 32=Word cur ->Yl en ev 40=Word cap ->Yl en ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->Yn en hp ->w2n hp<=scratchStart ->lreach(Yh guestFn_op_mcopy)en q u ->YJ q(strlit "memcpy")args ->Yad u ev ->Yhs u ev ->FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord tp) ->w2n tp<=w2n rec ->scratchStart<=w2n rec -> (w2n addr+8<=w2n hp \/w2n rec<=w2n addr) ->YdN8 u args addr.
Proof.
intros M Fr Ev H B L C G Gas Al Lim Hp High At Site(fp&Fp&Lo&Size&End) (base&sp&capacity&f&top&_&_&_&_&_&_&_&T&Fp' &_&Order&Upper)Tp Tr Rlo Side.
rewrite Tp in T;injection T as<-.
rewrite Fp in Fp';injection Fp' as<-.
destruct(YfUG en u q args ev mem cur cap gas height hp M Fr Ev H B L C G Gas Al Lim Hp High At Site)as(dst&sz&A&_& [ (-> &Ext) |(buf&off&len& -> &Pb&Pl&Paid)]).
- intros d src n Args;destruct(A _ _ _ Args)as(-> & ->).
destruct Fr as(Floor&Room&_);change scratchStart with 2952790016 in*;change scratchEnd with 2965299200 in*.
change(dimword 64)with 18446744073709551616;split;[lia|split;[lia|lia]].
- unfold load_table in Lo,Size,End;unfold Yl in Pb,Pl;rewrite Pb in Lo,End;rewrite Pl in Size.
cbn[theWord]in Lo,End,Size;intros d src n Args;destruct(A _ _ _ Args)as(-> & ->).
destruct Fr as(Floor&Room&_);change scratchEnd with 2965299200 in Room.
assert(Add:w2n(buf+off)%w=w2n buf+w2n off).
{ rewrite<-(n2w_w2n off)at 1;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
rewrite Add.
change(dimword 64)with 18446744073709551616;split;[lia|split;[lia|lia]].
Qed.
  Section RecordScope.
Context {F:Type} (s:state 64 F) (ev rec hp tp:word 64).
Hypothesis M:mapped s.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Tp:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord tp).
Definition mcopy_record_addr(a:word 64):=w2n a+8<=w2n hp \/w2n rec<=w2n a.
Hypothesis Avoid:forall q args x,reached YS5 s q x ->YfJy q=true ->YJ q(strlit "memcpy")args ->YjK x ev rec ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord tp) ->forall a,mcopy_record_addr a ->YdN8 x args a.
Theorem temporary_record_cell t r addr:evaluate(YS5,s)=(r,t) ->YaX r ->YjK s ev rec ->mcopy_record_addr addr ->memory t addr=memory s addr.
Proof.
intros Run Flow Live Protect.
set(P:=fun x:state 64 F=>YjK x ev rec/\(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord tp) /\memory x addr=memory s addr)).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _(Bx&Sx&Ax);split;[exact(Yt5 x y ev rec Eq Bx)|split;[rewrite(f_equal snd Eq:globals y=globals x);exact Sx|rewrite(f_equal fst Eq:memory y=memory x);exact Ax]]. }
assert(C:forall st g argv,YfJt g=true ->YJ st g argv ->YcR YS5 s P st g argv).
{ intros st g argv Built Here x b ls rt o y At(Bx&Sx&Ax)En Body Good.
pose proof(YN _ _(proj1 M)_ _ At)as Cx;destruct En as(vs&_&Found&_);rewrite Cx in Found.
split;[exact(YfJv(set_locals ls(dec_clock x))y g vs b ls rt o ev rec Built Cx Found Body Good(Yt5 x _ ev rec eq_refl Bx))|].
destruct(YfJu _ Built)as(Read&Noerr&Keys).
split;[rewrite(YbM(strlit "scratch_ptr")7 g((proj1(forallb_forall _ _))Keys(strlit "scratch_ptr")ltac:(cbn;tauto))vs b ls rt Found(set_locals ls(dec_clock x))y o Cx Body);exact Sx|].
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
- transitivity(memory x addr);[|exact Ax];exact(YdWK b(set_locals ls(dec_clock x)) (Yjx addr(memory x addr))6 Cx g vs b ls rt Read Found _ y rv(reached_root _ _)Body eq_refl).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(YkU 6 g Noerr vs b ls rt Found(set_locals ls(dec_clock x))y ex Cx Body). }
assert(Special:forall q,YfJy q=true ->Yez YS5 s P q).
{ intros q Check x o y At(Bx&Sx&Ax)Body Good;destruct(YfJz q Check)as(args&Eq);subst q.
pose proof(YN _ _(proj1 M)_ _ At)as Cx.
assert(Normal:normal_or_return o).
{ destruct o as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(Ylq _(YkU 6) (panLang.Call(Some(None,None))(strlit "memcpy")args)ltac:(vm_compute;reflexivity)x y _ Cx Body). }
destruct(YbP _ _ _ _ _ Body Normal)as(_&_&_&_&_&_&_&_&_& -> &_).
destruct(call_none _ _ _ _ Body)as(b&ls&rt&rv&out&En&Copy& ->).
assert(Keep:forall a,mcopy_record_addr a ->memory out a=memory x a).
{ intros a Region;exact(QbI.Yh0 b(set_locals ls(dec_clock x))a Cx(YdN9 x args b ls rt a Cx En(Avoid _ args x At Check(conj eq_refl eq_refl)Bx Sx a Region)) (_,set_locals ls(dec_clock x))(reached_root _ _)(QbI.checked_callee _ _ _ _ _ _ Cx En)_ out Copy). }
assert(Gm:globals out=globals x).
{ destruct En as(vs&_&Found&_).
assert(Sig:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Sig Found)as ->;exact(YOW(set_locals ls(dec_clock x))out _ Cx Copy). }
split;[|split;[change(FLOOKUP(globals out)(strlit "scratch_ptr")=Some(ValWord tp));rewrite Gm;exact Sx|exact(eq_trans(Keep addr Protect)Ax)]].
apply(YfJs x _ ev rec);[| |exact Bx].
- intros key _;destruct En as(vs&_&Found&_).
assert(Sig:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Sig Found)as ->;change(FLOOKUP(globals out)key=FLOOKUP(globals x)key);rewrite(YOW(set_locals ls(dec_clock x))out _ Cx Copy);reflexivity.
- intros off Fit;apply Keep;right;rewrite Yq by(pose proof(proj1(proj2 Fr));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia. }
exact(proj2(proj2(YCA YS5 s P T _(Yqm _ _ P T YfJt C M 5)M YfJy Special YS5 temporary_heap_effects s r t(reached_root _ _) (conj Live(conj Tp eq_refl))Run Flow))).
Qed.
End RecordScope.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN Qot.
Import QG QT QN QQ QZ Qgk QaG QaH QJ Qaf QY Qa3 Qao Qay QaP Qab QaA Qak QU.
Import QaF Qfx Qap Qaa Qac FrameIterationWork Qaj Qbc Qfa.
Import Parameters.
Import Qct Qbp Qaq QaX Qcs Qef.
Import SourceSemantics.
Import Q1E QQ QbCl QbCq QbCu Qi9 QbD QbCt Qar QfW QrV QaV QbK Qaq Qgz QbD0 QBV Qs6 QdU Qqf QbD6 Qjy QaZ Qvx Qco QfQ QJU QDZ Qarr Qbv Qee.
Import QTR Qe0 SiteTracker.
Import QbDD QbD9 QbDC Qa3 Qae Qeu Qf2 Qvq Qr7 Qad Qaf QbEk Ql5 Qhq Qmb QbEn QbDE QbEo QbEp QAb Q3J QHv Qqb Qb1 QmM Qgp Qfp QVS QrZ.
Import QT QN QU Qa4 QbI Qbc QaQ Qap Qaa QZ QaG QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal Qae Qad QY.
Import QdT QZ Qaa Qfx Qak QbK Qaq QaV Qac Qaf Qfa QgH QaF Qay Qao Qbo Qaj Qes Qbe Qa7 QMy QtD Qct.
Import SourceSemantics.
Import QaZ Qdx Qfx QFX QdX Qct Qa7 QEx Qvj Qb1 QwK Qkz Qa2 Qbu QPT Qgp Qj5 QeY Qbp QG Qaf QaP Qar Qa3 QR7 Qvr QmM Qx8 Qgz QAx QfQ Qvx QDZ QbK QO8 QOs Qfp Qkh.
Import QT QN QU Qa4 QbI Qbc QaQ Qap Qaa QZ QaG QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby Qae Qad QY QdT Qfx Qak QbK Qaq QaV Qfa QgH QaF Qay Qao Qbo Qaj.
Import QbI ProtectedGlobal.
Import QfQ FrameIterationWork QeG.
Import QJU QO8 Qdx QVS Qkh Qfp QwK QMy QtD Qx8 QFX Qmb QHv QBV QN QT QU Qaa QZ Qap QQ QbD Qes Qbv Qar Qct Qa7 QaG QmM Qgp Qvj Qb1 QdU Qbe Qa2 Qarr QJ Qaf Qac Qco QrV.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN Qot.
Import QG QT QN QQ QZ Qgk QaG QaH QJ Qaf QY Qa3 Qao Qay QaP Qab QaA Qak QU.
Import QaF Qfx Qap Qaa Qac FrameIterationWork Qaj Qbc Qfa.
Import Parameters.
Import Qct Qbp Qaq QaX Qcs Qef.
Import SourceSemantics.
Import Q1E QQ QbCq QAb QbCu Qi9 QbD QbCt Qar Qbv QfW QrV QaV QbK Qaq QbCW QBV Qqb QbCl QdU.
Import QbD0 Qs6 Qes Qa4 ProtectedGlobal.
Import Parameters.
Import QT QN QJ Qap Qaa QU Qeu Qr7 QbD QaG QQ Qbv Qco.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN Qot.
Import QG QT QN QQ QZ Qgk QaG QaH QJ Qaf QY Qa3 Qao Qay QaP Qab QaA Qak QU.
Import QaF Qfx Qap Qaa Qac FrameIterationWork Qaj Qbc Qfa.
Import Parameters.
Import Qct Qbp Qaq QaX Qcs Qef.
Import SourceSemantics.
Import Q1E QbCl QbCq QbCu Qi9 QbD QbCt QfW QrV QaV QbK Qgz QbD0 QBV Qs6 QdU Qqf QbD6 Qjy QaZ Qvx Qco QfQ QJU QDZ Qarr Qbv Qee.
Import Qe0 SiteTracker.
Import Qhq Qr7 Qeu QbDl QTR QAb Q3J QHv Qqb QAx QVS QBh QfB QV8 Qmi Qgb Qey QdM QeY Qbu.
Import QN QT QJ Qaf QaM Qdc ProtectedGlobal.
Import QQ QY QaX Qae Qad Qaq Qbm QaT QG QZ QU Qaa Qac Qak Qaj QhI QaA Qar QbY Qab Qat QfS Qa9 Qbe Qau Qdq Qmb QbDe.
Import SourceSemantics.
Import Qhq QbDp QXc.
Import list.
Import alist.
Import extra.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YfUJ f:=YZR f||bool_decide(f=strlit "extend_memory_cost2").
Example mcopy_rule_checked:Yjk YfK2(effect_function YfUJ 5)Yxo=true.
Proof. vm_compute;destruct excluded_middle_informative;[reflexivity|exfalso;apply n;reflexivity]. Qed.
  Lemma YfUK {F}(start e y:state 64 F)(ev rec hp0 cur gas:word 64)(P:state 64 F->Prop)o:panSem.code start=Yi ->reached QG.entry_call start Yxo e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,YcN f=true ->YJ site f args ->YcR Yxo e P site f args) -> (forall u z amount rv,mapped u ->P u ->YaE u ev rec ->Yad u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydm,u)=(Some(panSem.Return rv),z) ->P z) -> (forall x z,globals z=globals x ->(forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a) ->YaE x ev rec ->YaE z ev rec ->P x ->P z) ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->Yn e hp0 ->w2n hp0<=scratchStart ->P e ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(Yxo,e)=(o,y) ->YaX o ->P y.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT L G G2 Al Lim He High Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Ykx e x ev rec/\Yn x hp0).
assert(T2:forall x z,Yx z=Yx x ->Q x ->Q z).
{ intros x z D(Px&Bx&Hx);split;[exact(Same x z D Px)|split;[exact(YFs e x z ev rec D Bx)|unfold Yn in*;rewrite(f_equal snd D:globals z=globals x);exact Hx]]. }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine(proj1(YCA Yxo e Q T _(Yqm _ _ Q T YfUJ _ M 5)M YfK2 _ Yxo mcopy_rule_checked e o y(reached_root _ _) (conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))He))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfUJ,YZR in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Cost].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yli Yxo e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YHu Look)as ->.
exact(Y8q(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
*unfold Yn in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yli Yxo e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YIR x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
*unfold Yn in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yli Yxo e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YjP x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YIR x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
*unfold Yn in*;rewrite K by(cbn;tauto);exact Hx.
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
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yn in*;rewrite Kz by(vm_compute;tauto);exact Hx.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Vx(Ybx _ _ _)Body)as(Mf&Gf).
apply(T2 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact(conj Px(conj(conj Bk(conj Bf Ba))Hx))].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
- intros q Check x r z At(Px&Bx&Hx)Body Fl;apply YfK3 in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
pose proof(YfUI x z r Cx Body Fl)as ->.
destruct(YfUH x z hp0 Cx Hx Body)as(Hz&Ko).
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
pose proof(YMt _ _ _ _ _ _ Outside Closed RootS(proj1 M)(reached_trans _ _ _ _ _ _ At AtQ)Mark)as Lex.
exact(mcopy_record_word e x' q args ev rec _ cur _ gas _ hp0 a' tp M Fr(proj1(proj1 Se))(Ybx _ _ _)(Ybx _ _ _)L(Ybx _ _ _)G G2 Al Lim He High Lex Here'(proj2 Stack)(proj2(proj2(proj2(proj1 Stack))))Spx Tr Rlo Prot'). }
assert(Bz:Ykx e z ev rec)by(apply(Y96 e x z ev rec Fr Gap Gz);[intros a A;apply Keep;right;exact A|exact Bx]).
split;[exact(HT x z Gz Keep(proj1 Bk)(proj1(proj1 Bz))Px)|split;[exact Bz|exact Hz]].
Qed.
  Definition YfUL {F}(origin x:state 64 F)ev rec(hp0:word 64):=Ya9 x ev rec/\(forall k,List.In k YfMJ ->FLOOKUP(globals x)k=FLOOKUP(globals origin)k) /\ forall a,w2n a+8<=w2n hp0 ->memory x a=memory origin a.
Lemma YfUM {F}(origin x y:state 64 F)ev rec hp0:Yx y=Yx x ->YfUL origin x ev rec hp0 ->YfUL origin y ev rec hp0.
Proof.
intros D(St&Kx&W);split;[exact(YiU x y ev rec D St)|split].
- intros k In;rewrite(f_equal snd D:globals y=globals x);exact(Kx k In).
- intros a A;rewrite(f_equal fst D:memory y=memory x);exact(W a A).
Qed.
Lemma YfUN {F} root(st origin:state 64 F)ev rec hp0:mapped st ->YH ev ->w2n hp0<=scratchStart ->forall site f args,YcN f=true ->YJ site f args ->YcR root st(fun x=>YfUL origin x ev rec hp0)site f args.
Proof.
intros M Fr High site f args Ch Here x p ls rt o u Visit(Sx&Kx&Wx)Enter Body Flow.
destruct(YDF root st x ev rec M Fr site f args Ch Here x p ls rt o u Visit(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su&Ku&Wu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k(YfML k I))(Kx k I))(fun a A=>eq_trans(Wu a(N.le_trans _ _ _ A High))(Wx a A)))).
Qed.
Lemma YfUO {F}(start e y:state 64 F)ev rec a v cur gas o:panSem.code start=Yi ->reached QG.entry_call start Yxo e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yna ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yad e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->cellP e ev rec a v ->evaluate(Yxo,e)=(o,y) ->YaX o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Rlo Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(YfUK start e y ev rec hp0 cur gas _ o Cs Root M Fr Gap Rlo(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Lc Gc Gc2 Alc Rfc Ptr High Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YD9 _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W&Ba&Old)Su Bu Au Arg Small Body.
destruct(YqL u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 ->Yl z ev q=Yl u ev q).
{ intros q Q;unfold Yl;apply Hz;[rewrite Off by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Ba b0 c0 B0 C0)|rewrite(Hz a Ra N32 N40);exact Old]].
- intros x z Gz Keep Sx Sz(W&Ba&Old).
assert(Fk:forall q,q<=232 ->Yl z ev q=Yl x ev q)by(intros q Q;unfold Yl;apply Keep;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by lia;exact(Ba b0 c0 B0 C0)|rewrite Keep by(right;exact Ra);exact Old]].
Qed.
Lemma YfUP {F}(start e y:state 64 F)ev rec l cur gas o:panSem.code start=Yi ->reached QG.entry_call start Yxo e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yad e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->placeP e ev rec l ->evaluate(Yxo,e)=(o,y) ->YaX o ->placeP y ev rec l.
Proof.
intros Cs Root M Fr Gap Rlo Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(YfUK start e y ev rec hp0 cur gas _ o Cs Root M Fr Gap Rlo(fun x z E=>placeP_data x z ev rec l E)_ _ _ Lc Gc Gc2 Alc Rfc Ptr High Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Y8o _ e ev rec l M Fr Gap site f args Se Here).
- intros u z amount rv Mu(W&Pl&L88)Su Bu Au Arg Small Body.
destruct(YqL u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 \/q=88 ->Yl z ev q=Yl u ev q).
{ intros q Q;unfold Yl;apply Hz;[rewrite Off by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Pl b0 c0 B0 C0)|rewrite Fk by auto;exact L88]].
- intros x z Gz Keep Sx Sz(W&Pl&L88).
assert(Fk:forall q,q<=232 ->Yl z ev q=Yl x ev q)by(intros q Q;unfold Yl;apply Keep;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by lia;exact(Pl b0 c0 B0 C0)|rewrite Fk by lia;exact L88]].
Qed.
Lemma YfUQ {F}(start origin e y:state 64 F)ev rec hp0 cur gas o:panSem.code start=Yi ->reached QG.entry_call start Yxo e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YaE e ev rec ->Yad e ev ->YZ e ->Yn e hp0 ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->YfUL origin e ev rec hp0 ->evaluate(Yxo,e)=(o,y) ->YaX o ->YfUL origin y ev rec hp0.
Proof.
intros Cs Root M Fr Gap Rlo Se Buf Arena Ptr Lc Gc Gc2 Alc Rfc Live Run Flow.
pose proof Arena as(hp1&fp0&sp0& (Ptr1&_&_) & (_&High&_)).
unfold Yn in Ptr;rewrite Ptr in Ptr1;injection Ptr1 as<-.
refine(YfUK start e y ev rec hp0 cur gas _ o Cs Root M Fr Gap Rlo(fun x z E=>YfUM origin x z ev rec hp0 E)_ _ _ Lc Gc Gc2 Alc Rfc Ptr High Live Se Buf Arena Run Flow).
- intros site f args Sf Here;exact(YfUN _ e origin ev rec hp0 M Fr High site f args Sf Here).
- intros u z amount rv Mu(Su0&Ku0&Wu0)Su Bu Au Arg Small Body.
destruct(YqL u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&Kz&_&Lz).
exact(conj(proj1 Sz)(conj(fun k I=>eq_trans(Kz k(YfMM k I))(Ku0 k I))(fun a A=>eq_trans(Lz a(N.le_trans _ _ _ A High))(Wu0 a A)))).
- intros x z Gz Keep Sx Sz(S0&K0&W0).
split;[exact(proj1 Sz)|split;[intros k I;rewrite Gz;exact(K0 k I)|intros a A;rewrite Keep by(left;exact A);exact(W0 a A)]].
Qed.
Lemma YfUR {F}(start origin e y:state 64 F)ev rec cur gas o:panSem.code start=Yi ->reached QG.entry_call start Yxo e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yad e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->YdX origin e ev rec ->evaluate(Yxo,e)=(o,y) ->YaX o ->YdX origin y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(YfUK start e y ev rec hp0 cur gas _ o Cs Root M Fr Gap Rlo(fun x z E=>YsT origin x z ev rec E)_ _ _ Lc Gc Gc2 Alc Rfc Ptr High Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Yli _ e origin ev rec site f args M Fr Gap Se Here).
- intros u z amount rv Mu(Su0&Ob)Su Bu Au Arg Small Body.
destruct(YqL u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
split;[exact Sz|intros a A;rewrite(Hz a);[exact(Ob a A)|..]].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros x z Gz Keep Sx Sz(S0&Ob).
split;[exact Sz|intros a A;rewrite Keep;[exact(Ob a A)|right]].
destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
Example mcopy_nullary:exists c,Ygr(n2w 94)dispatcher=Some(c,Some(Ykv(strlit "op_mcopy"))).
Proof. vm_compute;eexists;reflexivity. Qed.
Theorem YfUS input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec a cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 94)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yna ev rec a ->Yfq ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yad s ev ->YZ s ->cellP s ev rec a(memory s a) ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Rlo Cls Hand Ra N32 N40 Buf Arena Live Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfNr input ctxt s0 k s t ev rec(n2w 94)(strlit "op_mcopy")Yxo a D mcopy_nullary mcopy_lookup); [|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(YfUO start _ y ev rec a(memory s a)cur gas o Cs Inside M Fr Gap Rlo Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Body Flow).
Qed.
Theorem YfUT input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec l cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 94)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yad s ev ->YZ s ->placeP s ev rec l ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Fetch M Fr Gap Rlo Buf Arena Live Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfNs input ctxt s0 k s t ev rec l(n2w 94)(strlit "op_mcopy")Yxo D mcopy_nullary mcopy_lookup); [|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Inside Body Flow;exact(YfUP start _ y ev rec l cur gas o Cs Inside M Fr Gap Rlo Buf Arena Lc Gc Gc2 Alc Rfc Live Body Flow).
Qed.
Theorem YfUU input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec hp0 cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 94)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s ->Yn s hp0 ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->Ya9 t ev rec/\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=w2n hp0 ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Low Gap Sx Buf Arena Ptr Lc Gc Gc2 Alc Rfc Call;pose proof(proj1 Sx)as St;set(en:=Ya2 s(n2w 94))in*.
pose proof(Yjn _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YfUL s z ev rec hp0).
{ intros z r Run Good;destruct mcopy_nullary as(cost&R);pose proof mcopy_lookup as Fn.
pose proof(YH3 _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yx4 _ _ Fn)as Lookup.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_mcopy")[]Yxo FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfLA en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start Yxo(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YAT en z _ _ _(fun x=>YfUL s x ev rec hp0)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YfUM s x y ev rec hp0));[|exact Run|exact Good].
intros y o Body Flow;apply(YfUQ start s(set_locals FEMPTY(dec_clock en))y ev rec hp0 cur gas o Cs Inside M Fr Gap Low Sx Buf Arena Ptr Lc Gc Gc2 Alc Rfc(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YfMJ)by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yjt)by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K0&Words);split;[exact(YiU z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YYP entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Yvn entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YiU u t ev rec(f_equal(@Yx HostMemory.HostMemory)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
pose proof Arena as(hp1&fp1&sp1& (Ptr1&_&_) & (_&High&_));unfold Yn in Ptr;rewrite Ptr in Ptr1;injection Ptr1 as<-.
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.
Theorem YfUV input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 94)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YaE s ev rec ->Yad s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->YdX s t ev rec.
Proof.
intros D start Root Fetch M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Call;set(en:=Ya2 s(n2w 94)).
pose proof(Yjn _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(Y7D s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct mcopy_nullary as(cost&R);pose proof mcopy_lookup as Fn.
pose proof(YH3 _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yx4 _ _ Fn)as Lookup.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_mcopy")[]Yxo FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfLA en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start Yxo(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YAT en z _ _ _(fun x=>YdX s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YsT s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfUR start s(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Rlo Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(fun _ _=>eq_refl))Body);destruct o;exact Flow||contradiction.
Qed.
Import QAx QVS QBh QfB QV8 Qmi Qgb Qey QdM QeY Qbu.
Import QN QT QJ Qaf QaM Qdc ProtectedGlobal.
Import QQ QY QaX Qae Qad Qaq Qbm QaT QG QZ QU Qaa Qac Qak Qaj QhI QaA Qar QbY Qab Qat QfS Qa9 Qbe Qau Qdq Qmb QbDe.
Import SourceSemantics.
Import Qhq.
  Theorem YfUW input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 94)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yad a ev ->YZ a ->Yl a ev 32=Word cur ->Yl a ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Root Fetch M N Live C Buf Arena Lc Gc Gc2 Alc Rfc Call.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfUT input ctxt s0 k a out ev rec l cur gas D Root Fetch M Fe Gap Low Buf Arena(conj Sx(conj Pl L88))Lc Gc Gc2 Alc Rfc Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfUU input ctxt s0 k a out ev rec hp cur gas D Root Fetch M Fe Low Gap Sx Buf Arena Hp Lc Gc Gc2 Alc Rfc Call)as(_&Keys&Wint).
pose proof(proj2(YfUV input ctxt s0 k a out ev rec cur gas D Root Fetch M Fe Gap Low Sx Buf Arena Lc Gc Gc2 Alc Rfc Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YvG a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->YeY a p b len ->forall x,YD b len x ->w2n bs+72<=w2n x/\w2n x+8<=w2n hp).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YEa a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YfC a ev rec Act)|exact(YfC a p r(Tl p r I))]).
destruct(YJt a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
unfold YD in Cw;split;lia. }
apply(YV8 a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YAd a ev rec hp x(YfC a ev rec Act)Fe Hp A)as[X|X].
+destruct(YLi a ev rec hp x(YfC a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S2).
+pose proof(YVg a ev rec base(w2n cap)hp(YfC a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfM9 ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YT7 ->Ymy(w2n ev+i)8 x).
{ intros i I;unfold Ymy;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(YfUS input ctxt s0 k a out ev rec x cur gas D Root Fetch M Fe Gap Low Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj(Ba x Bm)eq_refl))Lc Gc Gc2 Alc Rfc Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S2).
Qed.
Theorem YfUX input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 94)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yad a ev ->YZ a ->Yl a ev 32=Word cur ->Yl a ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,a)=(None,out) ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Ycx out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Root Fetch M N Live Buf Arena Lc Gc Gc2 Alc Rfc Call C.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfUU input ctxt s0 k a out ev rec hp0 cur gas D Root Fetch M Fe Low Gap Sx Buf Arena Hp0 Lc Gc Gc2 Alc Rfc Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
apply(YfMT a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(YfMU a out bs tx msg fence first owns Ro); [apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+intros row In;unfold Yl.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(YjB 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yq;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(X8:w2n x+8<=w2n hp0)by lia.
exact(Wint x X8).
+intros hp Hp addr A2.
pose proof Ro as(h&_&_&_&H&_&Hi&_);change(w2n Yy)with scratchStart in Hi.
unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-.
assert(X8:w2n addr+8<=w2n hp0)by(unfold Yn in Hp0;rewrite H in Hp0;injection Hp0 as E;rewrite<-E;lia).
exact(Wint addr X8).
- exact(proj2(YfUV input ctxt s0 k a out ev rec cur gas D Root Fetch M Fe Gap Low Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
assert(Out:forall i,List.In i YT7 ->Ymy(w2n ev+i)8 x).
{ intros i I;unfold Ymy;cbn in I;destruct Wx as[Wx|Wx];repeat destruct I as[<-|I];try contradiction;lia. }
exact(YfUS input ctxt s0 k a out ev rec x cur gas D Root Fetch M Fe Gap Low Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj Ba eq_refl))Lc Gc Gc2 Alc Rfc Call).
- exact C.
Qed.
End Qnf.
Module QbEq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qcf Qbc QaQ Qap Qaa QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaa.
Import Qcf RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy Qak QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QcI Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QFE QG0 Qcf QEg Qk2.
Open Scope N_scope.
  Definition YfUY(f:funname):bool:=bool_decide(f=strlit "charge_gas") ||YeRG f.
Local Example scratch_room:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Example charge_decl:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YfUZ {F}(s:state 64 F)args bd ls rt ev c:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->QJ.entry_call s(strlit "charge_gas")args bd ls rt ->YH ev ->(w2n c<w2n ev \/w2n ev+280<=w2n c) ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C Ev En Fr Out;pose proof En as(vs&_&L&_).
pose proof(Yal _ _ _ _ _ _ _ _ _ C charge_decl L)as ->.
apply(YDT(Yh guestFn_charge_gas)(set_locals ls(dec_clock s))ev(Ydz[])[64;184]c C Ev(YA1[]0 eq_refl)(Yx9[]_ eq_refl)eq_refl).
intros i I E;destruct(Yuu ev Fr)as(Hi&_).
assert(Ii:i<280)by(destruct I as[<-|[<-|[]]];lia).
pose proof(Yq ev i ltac:(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia))as O.
subst c;rewrite O in Out;lia.
Qed.
  Fixpoint hc_callees(p:prog 64):list funname:=match p with|Dec _ _ _ b|While _ b=>hc_callees b|Seq a b|If _ a b=>hc_callees a++hc_callees b|DecCall _ _ g _ b=>g::hc_callees b|panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>hc_callees h|_=>[]end|_=>[]end.
Definition YfUa(f:funname)(l:list funname):=existsb(fun g=>bool_decide(g=f))l.
Definition YfUb:=map(fun it=>(fst it,hc_callees(fst(snd(snd it)))))(functions guestAst).
Fixpoint hc_grow(n:nat)(bad:list funname):=match n with O=>bad|S n=>hc_grow n(bad++map fst(filter(fun it=>negb(YfUa(fst it)bad) &&existsb(fun g=>YfUa g bad)(snd it))YfUb))end.
  End QbEq.
Module QbEr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ Qav Qeh PlacedSites HandlerFam3 Qvw CoreSites2 Qrv Qs1 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qhm Qbe Qq3 CoreSites3 QcI Qs9 Qk2 QBx.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QBx Qf9 QFE Qk2 Q2J Qayq Q9l Qs1 Qav QEg Qrv QbEq Qr8 QEr.
Open Scope N_scope.
  Definition sbW(f:funname):bool:=false.
Definition sbreq(f:funname)(args:list(exp 64)):option(list(exp 64*N)):=None.
Definition sbspec(f:funname):list(nat*N):=if bool_decide(f=strlit "st_be32")then[(0%nat,4)]else if bool_decide(f=strlit "st_be64")then[(0%nat,8)]else[].
Definition sbL:=callees(bodyof(strlit "st_be64")).
Definition sbS(f:funname):bool:=existsb(fun g=>bool_decide(g=f))sbL.
Definition sb_mark(p:prog 64):bool:=match p with|panLang.Store de _=>match Ykr de with Some _=>true|None=>false end|DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=strlit "alloc") |_=>false end.
Local Example sb_ok:chk sbW sbreq sbspec sbS[] [] [(strlit "p",8)] [] (bodyof(strlit "st_be64"))=true/\ forallb(fcheck sbW sbreq sbspec sbS[])sbL=true/\ forallb(YaD sb_mark sbS)(functions guestAst)=true/\excludes_site sb_mark sbS(bodyof(strlit "st_be64"))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example helper_decls:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(bodyof(strlit "st_be64"),One)) /\ FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)) /\ FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example scratch_room2:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Definition sbL32:=callees(bodyof(strlit "st_be32")).
Definition sbS32(f:funname):bool:=existsb(fun g=>bool_decide(g=f))sbL32.
Local Example sb32_ok:chk sbW sbreq sbspec sbS32[] [] [(strlit "p",4)] [] (bodyof(strlit "st_be32"))=true/\ forallb(fcheck sbW sbreq sbspec sbS32[])sbL32=true/\ forallb(YaD sb_mark sbS32)(functions guestAst)=true/\excludes_site sb_mark sbS32(bodyof(strlit "st_be32"))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example sb32_decl:FLOOKUP Yi(strlit "st_be32")=Some([(strlit "p",One);(strlit "v",One)],(bodyof(strlit "st_be32"),One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem st_be64_writes {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "st_be64")args bd ls rt ->forall d e0,nth_error args 0=Some d ->eval s d=Some(ValWord e0) ->w2n e0+8<=scratchStart ->scratchStart<=w2n c ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct sb_ok as(Root&Fl&Cl&X);destruct helper_decls as(Ds&_).
destruct(YdG s _ args bd ls rt _ _ _ 0%nat(strlit "p")d C En Ds eq_refl Nd)as(p& -> &Ep&Hp).
rewrite Ed in Ep;injection Ep as<-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ce:code en=Yi)by exact C.
pose proof scratch_room2 as Hd0.
assert(Hd:scratchStart<dimword 64)by lia.
assert(HAall:forall y sh args' tl(u:state 64 F),reached(bodyof(strlit "st_be64"))en(DecCall y sh(strlit "alloc")args' tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args' tl u R;exfalso;pose proof(YaR sb_mark sbS Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached(bodyof(strlit "st_be64"))en q u ->okG scratchStart[]u)by(intros q u _ g c0 p0[]).
assert(Ro:okH scratchStart[(strlit "p",8)]en).
{ intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Room. }
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
assert(Fall:forall f,sbS f=true ->fcheck sbW sbreq sbspec sbS[]f=true).
{ intros f M;apply existsb_exists in M as(g&I&E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I). }
apply(YfJl sbW(bodyof(strlit "st_be64"))en c).
- intros b0 e1 de dv u dst v A D V.
destruct(Ykr de)as[k|]eqn:K.
+exfalso;pose proof(YaR sb_mark sbS Cl _ _ _ _ Ce X(Yk1 _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+pose proof(Ydi1 sbW sbreq sbspec sbS[]scratchStart _ en[] [(strlit "p",8)]Ce Hd(N.le_refl _)HAall Root HG Ro Rs Fall b0 e1 de dv u dst v A K D V)as Le.
rewrite LENGTH_length in Le.
apply YdI9;[unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia|lia].
- intros b0 e1 de dv u dst A D E.
pose proof(Ydi2 sbW sbreq sbspec sbS[]scratchStart _ en[] [(strlit "p",8)]Ce Hd(N.le_refl _)HAall Root HG Ro Rs Fall b0 e1 de dv u dst A D)as Le.
pose proof(YeOk dst)as Al;subst c;lia.
- intros b0 e1 p s0 f args' bd' ls' rt' _ _ Wf;discriminate Wf.
Qed.
Theorem st_be32_writes {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "st_be32")args bd ls rt ->forall d e0,nth_error args 0=Some d ->eval s d=Some(ValWord e0) ->w2n e0+4<=scratchStart ->scratchStart<=w2n c ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct sb32_ok as(Root&Fl&Cl&X);pose proof sb32_decl as Ds.
destruct(YdG s _ args bd ls rt _ _ _ 0%nat(strlit "p")d C En Ds eq_refl Nd)as(p& -> &Ep&Hp).
rewrite Ed in Ep;injection Ep as<-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ce:code en=Yi)by exact C.
pose proof scratch_room2 as Hd0.
assert(Hd:scratchStart<dimword 64)by lia.
assert(HAall:forall y sh args' tl(u:state 64 F),reached(bodyof(strlit "st_be32"))en(DecCall y sh(strlit "alloc")args' tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args' tl u R;exfalso;pose proof(YaR sb_mark sbS32 Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached(bodyof(strlit "st_be32"))en q u ->okG scratchStart[]u)by(intros q u _ g c0 p0[]).
assert(Ro:okH scratchStart[(strlit "p",4)]en).
{ intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Room. }
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
assert(Fall:forall f,sbS32 f=true ->fcheck sbW sbreq sbspec sbS32[]f=true).
{ intros f M;apply existsb_exists in M as(g&I&E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I). }
apply(YfJl sbW(bodyof(strlit "st_be32"))en c).
- intros b0 e1 de dv u dst v A D V.
destruct(Ykr de)as[k|]eqn:K.
+exfalso;pose proof(YaR sb_mark sbS32 Cl _ _ _ _ Ce X(Yk1 _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+pose proof(Ydi1 sbW sbreq sbspec sbS32[]scratchStart _ en[] [(strlit "p",4)]Ce Hd(N.le_refl _)HAall Root HG Ro Rs Fall b0 e1 de dv u dst v A K D V)as Le.
rewrite LENGTH_length in Le.
apply YdI9;[unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia|lia].
- intros b0 e1 de dv u dst A D E.
pose proof(Ydi2 sbW sbreq sbspec sbS32[]scratchStart _ en[] [(strlit "p",4)]Ce Hd(N.le_refl _)HAall Root HG Ro Rs Fall b0 e1 de dv u dst A D)as Le.
pose proof(YeOk dst)as Al;subst c;lia.
- intros b0 e1 p s0 f args' bd' ls' rt' _ _ Wf;discriminate Wf.
Qed.
Lemma YfUc args rs:wreq1(strlit "memzero")args=Some rs ->exists d n w,args=[d;n] /\cval n=Some w/\rs=[(d,w2n w)].
Proof.
unfold wreq1;rewrite(proj2(bool_decide_spec _)eq_refl);destruct args as[|d[|n[|x l]]];try discriminate.
unfold cn;destruct(cval n)as[w|]eqn:Cv;cbn;[intros[= <-];exists d,n,w;auto|discriminate].
Qed.
Lemma YfUd args rs:wreq1(strlit "memcpy")args=Some rs ->exists d sr n w,args=[d;sr;n] /\cval n=Some w/\rs=[(d,w2n w)].
Proof.
assert(B1:bool_decide(strlit "memcpy"=strlit "memzero")=false)by(vm_compute;reflexivity).
unfold wreq1;rewrite B1,(proj2(bool_decide_spec _)eq_refl);destruct args as[|d[|sr[|n[|x l]]]];try discriminate.
unfold cn;destruct(cval n)as[w|]eqn:Cv;cbn;[intros[= <-];exists d,sr,n,w;auto|discriminate].
Qed.
Lemma YfUe args rs:wreq1(strlit "st_be64")args=Some rs ->exists d v,args=[d;v] /\rs=[(d,8)].
Proof.
assert(B1:bool_decide(strlit "st_be64"=strlit "memzero")=false)by(vm_compute;reflexivity).
assert(B2:bool_decide(strlit "st_be64"=strlit "memcpy")=false)by(vm_compute;reflexivity).
unfold wreq1;rewrite B1,B2,(proj2(bool_decide_spec _)eq_refl);destruct args as[|d[|v[|x l]]];try discriminate.
intros[= <-];exists d,v;auto.
Qed.
Lemma YfUf args rs:wreq1(strlit "st_be32")args=Some rs ->exists d v,args=[d;v] /\rs=[(d,4)].
Proof.
assert(B1:bool_decide(strlit "st_be32"=strlit "memzero")=false)by(vm_compute;reflexivity).
assert(B2:bool_decide(strlit "st_be32"=strlit "memcpy")=false)by(vm_compute;reflexivity).
assert(B3:bool_decide(strlit "st_be32"=strlit "st_be64")=false)by(vm_compute;reflexivity).
unfold wreq1;rewrite B1,B2,B3,(proj2(bool_decide_spec _)eq_refl);destruct args as[|d[|v[|x l]]];try discriminate.
intros[= <-];exists d,v;auto.
Qed.
  Definition YfUg(f:funname):bool:=YfUY f||bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "st_be64") ||bool_decide(f=strlit "st_be32").
Definition YfUh(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>isW1 f&&negb(YfUg f) |_=>false end.
Definition YfUi:=filter(fun it=>negb(YfUg(fst it)))YfUb.
Fixpoint hc_grow2(n:nat)(bad:list funname):=match n with O=>bad|S n=>hc_grow2 n(bad++map fst(filter(fun it=>negb(YfUa(fst it)bad) &&existsb(fun g=>YfUa g bad)(snd it))YfUi))end.
Definition YfUj:=Eval vm_compute in hc_grow2 40(filter(fun f=>isW1 f&&negb(YfUg f))(map fst(functions guestAst))).
Definition YfUk f:=negb(YfUa f YfUj).
Local Example hard2_closed:forallb(YaD YfUh YfUk)(functions guestAst)=true/\ forallb(fun r=>excludes_site YfUh YfUk(bodyof r))closed=true.
Proof. vm_compute;split;reflexivity. Qed.
  End QbEr.
Module QbEs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites HandlerFam3 Qvw CoreSites2 Qrv Qs1 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qhm Qbe Qq3 CoreSites3 QcI Qs9 Qk2 QBx.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QBx Qf9 QFE Qk2 Q2J Qayq Q9l Qs1 Qav QEg Qrv Qr8 QEr QbEr.
Open Scope N_scope.
  Definition isWu f:=bool_decide(f=strlit "st_be64").
Definition SuL:=[strlit "bswap64"].
Definition inSu f:=existsb(fun g=>bool_decide(g=f))SuL.
Definition YfUl f:=existsb(fun g=>bool_decide(g=f))[strlit "bswap64";strlit "st_be64";strlit "st_be32"].
Local Example u_ok:chk isWu wreq1(fun _=>[])inSu[] [] [(strlit "out",32)] [] (bodyof(strlit "u256_to_be32"))=true/\ forallb(fcheck isWu wreq1(fun _=>[])inSu[])SuL=true/\ forallb(YaD sb_mark YfUl)(functions guestAst)=true/\excludes_site sb_mark YfUl(bodyof(strlit "u256_to_be32"))=true/\ FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(bodyof(strlit "u256_to_be32"),One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem YfUm {F} isW wreq spec inS(rb:prog 64)(en:state 64 F)en0 c:code en=Yi ->chk isW wreq spec inS[] []en0[]rb=true ->(forall f,inS f=true ->fcheck isW wreq spec inS[]f=true) ->okH scratchStart en0 en -> (forall y sh args tl(u:state 64 F),reached rb en(DecCall y sh(strlit "alloc")args tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) -> (forall de dv(u:state 64 F),reached rb en(panLang.Store de dv)u ->Ykr de=None) -> (forall b0 e0 p s f args bd ls rt,act isW rb en b0 e0 p s ->YJ p f args ->isW f=true ->QJ.entry_call s f args bd ls rt -> (exists rs,wreq f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=scratchStart) ->YfJ bd(set_locals ls(dec_clock s))c) ->scratchStart<=w2n c ->YfJ rb en c.
Proof.
intros Ce Root Fall Ro HAall NoEv Calls Hc.
pose proof QbEr.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall q(u:state 64 F),reached rb en q u ->okG scratchStart[]u)by(intros q u _ g c0 p0[]).
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
apply(YfJl isW rb en c).
- intros b0 e1 de dv u dst v A D V.
pose proof(NoEv de dv u(Yk1 _ _ _ _ _ _ _ A))as K.
pose proof(Ydi1 isW wreq spec inS[]scratchStart rb en[]en0 Ce Hd(N.le_refl _)HAall Root HG Ro Rs Fall b0 e1 de dv u dst v A K D V)as Le.
rewrite LENGTH_length in Le.
apply YdI9;[unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia|lia].
- intros b0 e1 de dv u dst A D E.
pose proof(Ydi2 isW wreq spec inS[]scratchStart rb en[]en0 Ce Hd(N.le_refl _)HAall Root HG Ro Rs Fall b0 e1 de dv u dst A D)as Le.
pose proof(YeOk dst)as Al;subst c;lia.
- intros b0 e1 p s f args bd ls rt A Here Wf En.
exact(Calls b0 e1 p s f args bd ls rt A Here Wf En(Ydi3 isW wreq spec inS[]scratchStart rb en[]en0 Ce Hd(N.le_refl _)HAall Root HG Ro Rs Fall b0 e1 p s f args A Here Wf)).
Qed.
Theorem YfUn {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "u256_to_be32")args bd ls rt ->forall d e0,nth_error args 1=Some d ->eval s d=Some(ValWord e0) ->w2n e0+32<=scratchStart ->scratchStart<=w2n c ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct u_ok as(Root&Fl&Cl&X&Du).
destruct(YdG s _ args bd ls rt _ _ _ 1%nat(strlit "out")d C En Du eq_refl Nd)as(p& -> &Ep&Hp).
rewrite Ed in Ep;injection Ep as<-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ce:code en=Yi)by exact C.
apply(YfUm isWu wreq1(fun _=>[])inSu _ en[(strlit "out",32)]c Ce Root).
- intros f M;apply existsb_exists in M as(g&I&E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I).
- intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Room.
- intros y sh args' tl u R;exfalso;pose proof(YaR sb_mark YfUl Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M.
- intros de dv u R;pose proof(YaR sb_mark YfUl Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;destruct(Ykr de);[discriminate M|reflexivity].
- intros b0 e1 p0 s0 f args' bd' ls' rt' A Here Wf En'(rs&Wq&Rg).
unfold isWu in Wf;apply bool_decide_spec in Wf;subst f.
pose proof(YN _ _ Ce _ _(Yk1 _ _ _ _ _ _ _ A))as Cs.
destruct(YfUe args' rs Wq)as(d' &v& -> & ->).
destruct(YdG s0 _[d';v]bd' ls' rt' _ _ _ 0%nat(strlit "p")d' Cs En'(proj1 QbEr.helper_decls)eq_refl eq_refl)as(w&_&Ew&_).
exact(st_be64_writes s0 _ bd' ls' rt' c Cs En' d' w eq_refl Ew(Rg d' 8 w(or_introl eq_refl)Ew)Hc).
- exact Hc.
Qed.
End QbEs.
Module QbEt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ QsR Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qmp HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI Qky QxC QaQ Qqf Qbe QwN Qq3 CoreSites3 QeS Qc0 Qs9 QsK Qk2 QsR.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qk2 Qy9 QEO QIq QJJ LinDom LinRel QwN QeS.
Local Opaque Yi guestAst evaluate.
  Import QIS.
Open Scope N_scope.
  Definition is_one(sh:shape):bool:=match sh with One=>true|_=>false end.
Definition WMAX:N:=18446744073709551615.
Definition iassignW(sh:shape)(ie:ienv)(R:list lin)(y:varname)(e:exp 64):ienv:=match iget(iassignR ie R y e)y with Some _=>iassignR ie R y e|None=>if is_one sh then iset ie y(0,WMAX)else iassignR ie R y e end.
Lemma one_word(v:panSem.v 64)sh:is_one sh=true ->sh=shape_of v ->exists w,v=ValWord w.
Proof. intros O S;destruct sh;try discriminate O;destruct v as[[w]|xs|nm xs];[exists w;reflexivity|discriminate S|discriminate S]. Qed.
Lemma YfUo(w:word 64):0<=w2n w<=WMAX.
Proof. pose proof(w2n_lt w)as L;change(dimword 64)with 18446744073709551616 in L;unfold WMAX;lia. Qed.
Section ProvRn.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Fixpoint chkRn(se:senv)(env:renv)(lr:lrE)(ix:renv)(ie:ienv)(p:prog 64):bool:=match p with|Seq a b=>chkRn se env lr ix ie a&&(exitsS ie a||chkRn se(ck(fun k=>keeps_local k a)env)(postR ie a lr)(ck(fun k=>keeps_local k a)ix)(postS ie a)b) |If g a b=>match gdec ie g with Some true=>chkRn se env(gaddR true ie g lr)ix(refT[]g ie)a|Some false=>chkRn se env(gaddR false ie g lr)ix(refFS g ie)b|None=>chkRn se env(gaddR true ie g lr)ix(refT[]g ie)a&&chkRn se env(gaddR false ie g lr)ix(refFS g ie)b end|While g b=>match ifix(fun J0=>post[]b(refT[]g J0))8 ie with|Some J=>chkRn se(ck(fun k=>keeps_local k b)env)(gaddR true J g(ckR(fun k=>keeps_local k b)lr))(ixadd g(ck(fun k=>keeps_local k b)ix))(refT[]g J)b|None=>false end|Dec y sh e b=>chkRn((y,sh)::se)(decI stat y e env ie)(decR y e env ie lr)(ck(neqv y)ix)(iassignW sh ie(snd lr)y e)b|DecCall y sh f args b=>cokR isW alts inS stat prel prr env lr ix ie f args&&chkRn((y,sh)::se)(cbdcA y f args env ie)(cbdcR rrel y f args env ie lr)(ck(neqv y)ix) (match rets f args ie with Some bd=>iset ie y bd|None=>if is_one sh then iset ie y(0,WMAX)else ikill y ie end)b|panLang.Call o f args=>cokR isW alts inS stat prel prr env lr ix ie f args&&match o with Some(_,Some(_,(key,h)))=>chkRn(srem key se)(ck(neqv key)env)(ckR(neqv key)lr)(ck(neqv key)ix)(ikill key ie)h|_=>true end|panLang.Store _ _=>true|StoreByte _ _=>true|_=>true end.
End ProvRn.
Section ProvRn2.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Lemma cokRn_of se env lr ix ie q f args:chkRn isW alts inS stat rets prel prr rrel se env lr ix ie q=true ->YJ q f args ->cokR isW alts inS stat prel prr env lr ix ie f args=true.
Proof. intros A Here;destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[chkRn]in A;apply andb_true_iff in A;tauto. Qed.
End ProvRn2.
Section ActRn.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HR:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w/\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F)f args vs body ls rt val u,code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->forall pb,In pb(rrel f) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Lemma chkRn_step se env lr ix ie p(s:state 64 F)q u:lreach b e p s ->chkRn isW alts inS stat rets prel prr rrel se env lr ix ie p=true ->okH H env s ->okR H lr s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->exists se' env' lr' ix' ie',chkRn isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true/\okH H env' u/\okR H lr' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros At A O OR Oi Ii So L;pose proof(Ydb b e p s C At)as Cs.
destruct L;cbn[chkRn]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(decR x e0 env ie lr),(ck(neqv x)ix),(iassignW sh ie(snd lr)x e0);split;[exact A|split;[|split;[|split;[|split]]]].
+exact(decI_ok isW(fun _ _=>None)(fun _=>[])inS stat H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+exact(decR_ok H env ie lr s x e0 val Hd O Ii OR H0).
+apply(okIx_keep ix _ s _ Oi);intros k K;apply Yhx;exact(YtA x k K).
+unfold iassignW;destruct(iget(iassignR ie(snd lr)x e0)x);[exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0)|].
destruct(is_one sh)eqn:O1;[|exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0)].
destruct(one_word val sh O1 H1)as(w& ->);exact(Ydi9 x(0,WMAX)ie s w Ii(YfUo w)).
+exact(YGS se s x sh val So(eq_sym H1)).
- exists se,env,lr,ix,ie;split;[tauto|split;[|split;[|split;[|split]]];assumption].
- destruct A as(_&A);apply orb_true_iff in A as[X|A];[exfalso;exact(exitsS_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(postR ie p lr),(ck(fun k=>keeps_local k p)ix),(postS ie p);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(okH_keep H env _ s u O);intros k K;exact(YeO k(p,s)K None u H0(or_introl eq_refl)).
+exact(postR_ok H ie lr p s u Ii OR H0).
+apply(okIx_keep ix _ s u Oi);intros k K;exact(YeO k(p,s)K None u H0(or_introl eq_refl)).
+exact(postS_sound ie p s u Ii H0).
+exact(sok_SP se s u So(YHo(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+pose proof(YePR ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- exact(refT_ok[]g ie s w Ii(Yui s)H0 Gs).
*exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+pose proof(YePR ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
*exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- subst w;exact(refFS_ok g ie s Ii H0).
+apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(Yui s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
*exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refFS_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(YdiE(F:=F)_ _ _ _ Fx)as(Cl&Mono).
assert(Pw:true=negb(bool_decide(w=n2w 0)))by(destruct(bool_decide(w=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
exists se,(ck(fun k=>keeps_local k p)env),(gaddR true J g(ckR(fun k=>keeps_local k p)lr)),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+exact(okR_same H _ s(dec_clock s)eq_refl(gaddR_ok H J _ s true g w(Mono s Ii)(okR_keep H lr _ s s OR(fun k _=>eq_refl))H0 Pw)).
+exact(Ydhj g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+exact(refT_ok[]g J s w(Mono s Ii)(Yui s)H0 H1:iok _(dec_clock s)).
+intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(YdiE(F:=F)_ _ _ _ Fx)as(Cl&Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>assert(NE:YcML r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);exists se,(ck(fun k=>keeps_local k p)env),(ckR(fun k=>keeps_local k p)lr),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkRn];rewrite(YdiF _ 7 J Cl),!YdO3,ckR_idem;exact A|split;[|split;[|split;[|split]]]]; [apply(okH_keep H env _ s u O);intros k K;exact(YeO k(p,dec_clock s)K r u Ev NE) |apply(okR_keep H lr _ s u OR);intros k K;exact(YeO k(p,dec_clock s)K r u Ev NE) |apply(okIx_keep ix _ s u Oi);intros k K;exact(YeO k(p,dec_clock s)K r u Ev NE) |refine(YdiC _ _ u Cl(YdiJ[](p,dec_clock s)(refT[]g J)r u eq_refl _(Yui _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(Yui s)G Nz:iok _(dec_clock s)) |exact(sok_SP se(dec_clock s)u So(YHo(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_&A);exists(srem key se),(ck(neqv key)env),(ckR(neqv key)lr),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(okH_keep H env _ s _ O);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
+apply(okR_keep H lr _ s _ OR);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
+apply(Y7W key ie s _ Ii);intros k Nk;rewrite Yhx by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+apply(Ydhl se s _ key So);intros x N;rewrite Yhx by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_&A);exists((key,sh)::se),(cbdcA key f args env ie),(cbdcR rrel key f args env ie lr),(ck(neqv key)ix),(match rets f args ie with Some bd=>iset ie key bd|None=>if is_one sh then iset ie key(0,WMAX)else ikill key ie end);split;[exact A|split;[|split;[|split;[|split]]]].
+assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _|- _=>destruct En as(vs0&Av0&_)end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(YePQ ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(YdNB s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as<- <-;rewrite Ypo;intro Q;injection Q as<-;lia.
+assert(Kk:forall k,k<>key ->FLOOKUP(locals(set_var key val(set_locals(locals s)u)))k=FLOOKUP(locals s)k)by(intros k Nk;rewrite Yhx by(intro Q;exact(Nk(eq_sym Q)));reflexivity).
destruct(okR_keep H lr(neqv key)s _ OR(fun k K=>Kk k(fun Q=>YtA key k K(eq_sym Q))))as(Om' &Rk').
destruct OR as(Om&Rk).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>pose proof En as En0;destruct En0 as(vs&Av&_);pose proof(HRR s f args vs body ls rt val u Cs Av En Ev)as Hr end.
unfold cbdcR;cbn[fst snd];split.
*apply okRm_app;[|exact Om'].
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|intros ? ? ? []].
apply bool_decide_spec in Fa;subst f.
destruct args as[|a0[|a1 rest]];try(intros ? ? ? []).
destruct(lb ie(snd lr)a0)as[[La Ua]|]eqn:Lb;[|intros ? ? ? []];destruct(memv key La)eqn:M;[intros ? ? ? []|].
cbn in Av;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av];injection Av as<-.
destruct(YePu ie(snd lr)s Ii Rk a0 _ _ Lb Ev0)as(nv& -> &l0&h0&El&_&Bl);cbn[fst]in El.
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return _),u)|- _=>destruct(YdNB s u _ body ls rt nv val Cs En ltac:(cbn;rewrite Ev0;reflexivity)(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x L px[Eq|[]];injection Eq as<- <-;rewrite Ypo;intro Q;injection Q as<-.
exists l0;split;[rewrite(YeQ0 s _ La(fun k I=>Kk k(fun Q=>YeQ1 key La k M I(eq_sym Q))));exact El|lia].
*apply YeQH;[|exact Rk'].
refine(YeQG ie(snd lr)s args vs key(rrel f)_ Ii Rk Av _ Kk).
intros pb I;destruct(Hr pb I)as(w&pv& -> &Pv&B);exists w,pv;split;[apply Ypo|split;assumption].
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
+destruct(rets f args ie)as[[lo hi]|]eqn:Rt.
*lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(HR s f args body ls rt val u ie lo hi Cs Ii Rt En Ev)as(w& -> &Bw)end.
assert(Ii':iok ie(set_locals(locals s)u))by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(Ydi9 key(lo,hi)ie _ w Ii' Bw).
*destruct(is_one sh)eqn:O1;[|apply(Y7W key ie s _ Ii);intros k Nk;rewrite Yhx by(intro Q;exact(Nk(eq_sym Q)));reflexivity].
lazymatch goal with Hs:shape_of val=sh|- _=>destruct(one_word val sh O1(eq_sym Hs))as(w& ->)end.
assert(Ii':iok ie(set_locals(locals s)u))by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(Ydi9 key(0,WMAX)ie _ w Ii'(YfUo w)).
+assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh|- _=>exact(YGS se _ key sh val So' Hs)end.
Qed.
Theorem chkRn_sound se env lr ix ie q(u:state 64 F):chkRn isW alts inS stat rets prel prr rrel se env lr ix ie b=true ->okH H env e ->okR H lr e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->exists se' env' lr' ix' ie',chkRn isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true/\okH H env' u/\okR H lr' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros A O OR Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,lr,ix,ie;exact(conj A(conj O(conj OR(conj Oi(conj Ii So)))))|].
destruct IH as(se' &env' &lr' &ix' &ie' &A' &O' &OR' &Oi' &Ii' &S');exact(chkRn_step se' env' lr' ix' ie' p s q u R A' O' OR' Oi' Ii' S' L).
Qed.
End ActRn.
End QbEt.
Module QbEu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ QsR Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ QsR Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QbEr QZE QFE Qk2 Qf9.
Import QFt QIS QbEt LinRel Qy9 QEO LinDom.
Open Scope N_scope.
  Definition YfUp {F}(s:state 64 F)(f:funname)(args:list(exp 64)):= (f=strlit "memzero" ->forall d n,extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord n] ->w2n d+w2n n<=scratchStart) /\ (f=strlit "memcpy" ->forall d src n,extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord src;ValWord n] ->w2n d+w2n n<=scratchStart).
Definition prelB(f:funname):list(nat*plin):=if bool_decide(f=strlit "memzero")then[(0%nat,(0%Z,[(1%nat,1%Z)]))]else if bool_decide(f=strlit "memcpy")then[(0%nat,(0%Z,[(2%nat,1%Z)]))]else[].
Definition chkB(b:prog 64):bool:=chkRn(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelB(fun _=>[])(fun _=>[]) [] [] ([],[]) [] []b.
Local Example prelB_eq:prelB(strlit "memzero")=[(0%nat,(0%Z,[(1%nat,1%Z)]))] /\prelB(strlit "memcpy")=[(0%nat,(0%Z,[(2%nat,1%Z)]))].
Proof. vm_compute;split;reflexivity. Qed.
Theorem chkB_bulk {F}(e:state 64 F)b q s f args:chkB b=true ->code e=Yi -> (forall y sh a tl(u:state 64 F),lreach b e(DecCall y sh(strlit "alloc")a tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->lreach b e q s ->YJ q f args ->YfUp s f args.
Proof.
intros Ck Ce HA R Here.
pose proof QbEr.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall p(u:state 64 F),lreach b e p u ->okG scratchStart[]u)by(intros p u _ g c p0[]).
assert(HR:forall(u:state 64 F)g a body ls rt val z ie lo hi,code u=Yi ->iok ie u ->(fun _ _ _=>None)g a ie=Some(lo,hi) ->entry_call u g a body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return val),z) ->exists w,val=ValWord w/\lo<=w2n w<=hi)by(intros u g a body ls rt val z ie lo hi _ _ Q;discriminate Q).
assert(HRR:forall(u:state 64 F)g a vs body ls rt val z,code u=Yi ->extra.OPT_MMAP(eval u)a=Some vs ->entry_call u g a body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return val),z) ->forall pb,In pb((fun _=>[]:list(plin*Z))g) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z)by(intros u g a vs body ls rt val z _ _ _ _ pb[]).
destruct(chkRn_sound(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelB(fun _=>[])(fun _=>[])scratchStart b e Ce Hd(N.le_refl _)HA HG HR HRR[] [] ([],[]) [] []q s Ck(fun x c p I=>match I with end)(okR_nil _ e)(okIx_nil _)(YePM _)(fun x sh G=>ltac:(discriminate G))R)as(se&env&lr&ix&ie&A&O&OR&Oi&Ii&So).
pose proof(cokRn_of(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelB(fun _=>[])(fun _=>[])se env lr ix ie q f args A Here)as Cok.
assert(Og:okG scratchStart[]s)by(intros g c p0[]).
destruct prelB_eq as(Pz&Pc).
split.
- intros ->d n Av.
destruct(cokR_req(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelB(fun _=>[])scratchStart env lr ix ie s _ args _ Hd O OR Oi Ii Og Cok Av)as(Pr&_).
rewrite Pz in Pr;destruct(Pr _(or_introl eq_refl)d eq_refl)as(pv&Pv&Bp);cbn in Pv;injection Pv as<-;rewrite ?zm1 in Bp;lia.
- intros ->d src n Av.
destruct(cokR_req(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelB(fun _=>[])scratchStart env lr ix ie s _ args _ Hd O OR Oi Ii Og Cok Av)as(Pr&_).
rewrite Pc in Pr;destruct(Pr _(or_introl eq_refl)d eq_refl)as(pv&Pv&Bp);cbn in Pv;injection Pv as<-;rewrite ?zm1 in Bp;lia.
Qed.
Definition bulkF1:=map strlit["create_finish";"calculate_delegation_cost";"decode_witness_to_mpt";"emit_transfer_log";"prepare_dispatch";
"recover_authority";"set_delegation";"jset";"jdel"].
Local Example bf_ok:forallb(fun g=>chkB(bodyof g))bulkF1=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem YfUq {F} g(e:state 64 F)q s f args:In g bulkF1 ->code e=Yi -> (forall y sh a tl(u:state 64 F),lreach(bodyof g)e(DecCall y sh(strlit "alloc")a tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->lreach(bodyof g)e q s ->YJ q f args ->YfUp s f args.
Proof. intros Ig;exact(chkB_bulk e _ q s f args(proj1(forallb_forall _ _)bf_ok g Ig)). Qed.
End QbEu.
Module QbEv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ QsR Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ QsR Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QbEr QZE QFE Qk2.
Import QFt QIS QbEt LinRel Qy9 QEO LinDom.
Open Scope N_scope.
Import QbEu.
  Definition f5_req {F}(s:state 64 F)(f:funname)(args:list(exp 64)):= (f=strlit "keccak256" ->forall a n o,extra.OPT_MMAP(eval s)args=Some[ValWord a;ValWord n;ValWord o] ->w2n o+32<=scratchStart) /\ (f=strlit "buffer_read" ->forall b l off sz o,extra.OPT_MMAP(eval s)args=Some[ValWord b;ValWord l;ValWord off;ValWord sz;ValWord o] ->w2n o+w2n sz<=scratchStart) /\ (f=strlit "rlp_encode_bytes" ->forall d src n,extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord src;ValWord n] ->w2n d+9+w2n n<=scratchStart).
Definition prelK(f:funname):list(nat*plin):=if bool_decide(f=strlit "memzero")then[(0%nat,(0%Z,[(1%nat,1%Z)]))]else if bool_decide(f=strlit "memcpy")then[(0%nat,(0%Z,[(2%nat,1%Z)]))]else if bool_decide(f=strlit "keccak256")then[(2%nat,(32%Z,[]))]else if bool_decide(f=strlit "buffer_read")then[(4%nat,(0%Z,[(3%nat,1%Z)]))]else if bool_decide(f=strlit "rlp_encode_bytes")then[(0%nat,(9%Z,[(2%nat,1%Z)]))]else[].
Definition chkK(b:prog 64):bool:=chkRn(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelK(fun _=>[])(fun _=>[]) [] [] ([],[]) [] []b.
Local Example prelK_eq:prelK(strlit "memzero")=[(0%nat,(0%Z,[(1%nat,1%Z)]))] /\prelK(strlit "memcpy")=[(0%nat,(0%Z,[(2%nat,1%Z)]))] /\ prelK(strlit "keccak256")=[(2%nat,(32%Z,[]))] /\prelK(strlit "buffer_read")=[(4%nat,(0%Z,[(3%nat,1%Z)]))] /\ prelK(strlit "rlp_encode_bytes")=[(0%nat,(9%Z,[(2%nat,1%Z)]))].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem chkK_sites {F}(e:state 64 F)b q s f args:chkK b=true ->code e=Yi -> (forall y sh a tl(u:state 64 F),lreach b e(DecCall y sh(strlit "alloc")a tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->lreach b e q s ->YJ q f args ->YfUp s f args/\f5_req s f args.
Proof.
intros Ck Ce HA R Here.
pose proof QbEr.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall p(u:state 64 F),lreach b e p u ->okG scratchStart[]u)by(intros p u _ g c p0[]).
assert(HR:forall(u:state 64 F)g a body ls rt val z ie lo hi,code u=Yi ->iok ie u ->(fun _ _ _=>None)g a ie=Some(lo,hi) ->entry_call u g a body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return val),z) ->exists w,val=ValWord w/\lo<=w2n w<=hi)by(intros u g a body ls rt val z ie lo hi _ _ Q;discriminate Q).
assert(HRR:forall(u:state 64 F)g a vs body ls rt val z,code u=Yi ->extra.OPT_MMAP(eval u)a=Some vs ->entry_call u g a body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return val),z) ->forall pb,In pb((fun _=>[]:list(plin*Z))g) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z)by(intros u g a vs body ls rt val z _ _ _ _ pb[]).
destruct(chkRn_sound(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelK(fun _=>[])(fun _=>[])scratchStart b e Ce Hd(N.le_refl _)HA HG HR HRR[] [] ([],[]) [] []q s Ck(fun x c p I=>match I with end)(okR_nil _ e)(okIx_nil _)(YePM _)(fun x sh G=>ltac:(discriminate G))R)as(se&env&lr&ix&ie&A&O&OR&Oi&Ii&So).
pose proof(cokRn_of(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelK(fun _=>[])(fun _=>[])se env lr ix ie q f args A Here)as Cok.
assert(Og:okG scratchStart[]s)by(intros g c p0[]).
destruct prelK_eq as(Pz&Pc&Pk&Pb&Pr).
Ltac req_case Cok O OR Oi Ii Og Hd P k v Av:=let Q:=fresh in destruct(cokR_req(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelK(fun _=>[])scratchStart _ _ _ _ _ _ _ _ Hd O OR Oi Ii Og Cok Av)as(Q&_);rewrite P in Q;let pv:=fresh in let Pv:=fresh in let Bp:=fresh in destruct(Q _(or_introl eq_refl)v eq_refl)as(pv&Pv&Bp);cbn in Pv;injection Pv as<-;rewrite ?zm1 in Bp;lia.
split;[split|split;[|split]].
- intros ->d n Av;req_case Cok O OR Oi Ii Og Hd Pz 0%nat d Av.
- intros ->d src n Av;req_case Cok O OR Oi Ii Og Hd Pc 0%nat d Av.
- intros ->a n o Av;req_case Cok O OR Oi Ii Og Hd Pk 2%nat o Av.
- intros ->b0 l off sz o Av;req_case Cok O OR Oi Ii Og Hd Pb 4%nat o Av.
- intros ->d src n Av.
destruct(cokR_req(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelK(fun _=>[])scratchStart _ _ _ _ _ _ _ _ Hd O OR Oi Ii Og Cok Av)as(Q&_).
rewrite Pr in Q;destruct(Q _(or_introl eq_refl)d eq_refl)as(pv&Pv&Bp).
assert(E:pval(9%Z,[(2%nat,1%Z)])[ValWord d;ValWord src;ValWord n]=Some(9+(1*Z.of_N(w2n n)+0))%Z)by reflexivity.
pose proof(f_equal(fun o=>match o with Some z=>z|None=>0%Z end)(eq_trans(eq_sym Pv)E))as Pq;cbv beta iota in Pq;subst pv;lia.
Qed.
  End QbEv.
Module QbEw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ QsR Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ QsR Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QbEr QZE QFE Qk2.
Import QFt QIS QbEt LinRel Qy9 QEO QIq LinDom.
Open Scope N_scope.
Import QbEu QbEv.
  Definition YfUr {F}(s:state 64 F)(f:funname)(args:list(exp 64)):= (f=strlit "compute_contract_address" ->forall a n o,extra.OPT_MMAP(eval s)args=Some[ValWord a;ValWord n;ValWord o] ->w2n o+20<=scratchStart) /\ (f=strlit "compute_create2_contract_address" ->forall a sl c n o,extra.OPT_MMAP(eval s)args=Some[ValWord a;ValWord sl;ValWord c;ValWord n;ValWord o] ->w2n o+20<=scratchStart).
Definition prelA(f:funname):list(nat*plin):=if bool_decide(f=strlit "compute_contract_address")then[(2%nat,(20%Z,[]))]else if bool_decide(f=strlit "compute_create2_contract_address")then[(4%nat,(20%Z,[]))]else prelK f.
Definition chkA(se:senv)(env:renv)(b:prog 64):bool:=chkRn(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelA(fun _=>[])(fun _=>[])se env([],[]) [] []b.
Local Example prelA_eq:prelA(strlit "memzero")=[(0%nat,(0%Z,[(1%nat,1%Z)]))] /\prelA(strlit "memcpy")=[(0%nat,(0%Z,[(2%nat,1%Z)]))] /\ prelA(strlit "keccak256")=[(2%nat,(32%Z,[]))] /\prelA(strlit "buffer_read")=[(4%nat,(0%Z,[(3%nat,1%Z)]))] /\ prelA(strlit "rlp_encode_bytes")=[(0%nat,(9%Z,[(2%nat,1%Z)]))] /\prelA(strlit "compute_contract_address")=[(2%nat,(20%Z,[]))] /\ prelA(strlit "compute_create2_contract_address")=[(4%nat,(20%Z,[]))].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem chkA_sites {F}(e:state 64 F)se env b q s f args:chkA se env b=true ->code e=Yi ->okH scratchStart env e ->sok se e -> (forall y sh a tl(u:state 64 F),lreach b e(DecCall y sh(strlit "alloc")a tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->lreach b e q s ->YJ q f args ->YfUp s f args/\f5_req s f args/\YfUr s f args.
Proof.
intros Ck Ce Oh Os HA R Here.
pose proof QbEr.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall p(u:state 64 F),lreach b e p u ->okG scratchStart[]u)by(intros p u _ g c p0[]).
assert(HR:forall(u:state 64 F)g a body ls rt val z ie lo hi,code u=Yi ->iok ie u ->(fun _ _ _=>None)g a ie=Some(lo,hi) ->entry_call u g a body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return val),z) ->exists w,val=ValWord w/\lo<=w2n w<=hi)by(intros u g a body ls rt val z ie lo hi _ _ Q;discriminate Q).
assert(HRR:forall(u:state 64 F)g a vs body ls rt val z,code u=Yi ->extra.OPT_MMAP(eval u)a=Some vs ->entry_call u g a body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return val),z) ->forall pb,In pb((fun _=>[]:list(plin*Z))g) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z)by(intros u g a vs body ls rt val z _ _ _ _ pb[]).
destruct(chkRn_sound(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelA(fun _=>[])(fun _=>[])scratchStart b e Ce Hd(N.le_refl _)HA HG HR HRR se env([],[]) [] []q s Ck Oh(okR_nil _ e)(okIx_nil _)(YePM _)Os R)as(se' &env' &lr&ix&ie&A&O&OR&Oi&Ii&So).
pose proof(cokRn_of(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelA(fun _=>[])(fun _=>[])se' env' lr ix ie q f args A Here)as Cok.
assert(Og:okG scratchStart[]s)by(intros g c p0[]).
destruct prelA_eq as(Pz&Pc&Pk&Pb&Pr&Pa&Pa2).
Ltac reqA_case Cok O OR Oi Ii Og Hd P v Av:=let Q:=fresh in destruct(cokR_req(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelA(fun _=>[])scratchStart _ _ _ _ _ _ _ _ Hd O OR Oi Ii Og Cok Av)as(Q&_);rewrite P in Q;let pv:=fresh in let Pv:=fresh in let Bp:=fresh in destruct(Q _(or_introl eq_refl)v eq_refl)as(pv&Pv&Bp);cbn in Pv;injection Pv as<-;rewrite ?zm1 in Bp;lia.
split;[split|split;[split;[|split]|split]].
- intros ->d n Av;reqA_case Cok O OR Oi Ii Og Hd Pz d Av.
- intros ->d src n Av;reqA_case Cok O OR Oi Ii Og Hd Pc d Av.
- intros ->a n o Av;reqA_case Cok O OR Oi Ii Og Hd Pk o Av.
- intros ->b0 l off sz o Av;reqA_case Cok O OR Oi Ii Og Hd Pb o Av.
- intros ->d src n Av.
destruct(cokR_req(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelA(fun _=>[])scratchStart _ _ _ _ _ _ _ _ Hd O OR Oi Ii Og Cok Av)as(Q&_).
rewrite Pr in Q;destruct(Q _(or_introl eq_refl)d eq_refl)as(pv&Pv&Bp).
assert(E:pval(9%Z,[(2%nat,1%Z)])[ValWord d;ValWord src;ValWord n]=Some(9+(1*Z.of_N(w2n n)+0))%Z)by reflexivity.
pose proof(f_equal(fun o=>match o with Some z=>z|None=>0%Z end)(eq_trans(eq_sym Pv)E))as Pq;cbv beta iota in Pq;subst pv;lia.
- intros ->a n o Av.
destruct(cokR_req(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelA(fun _=>[])scratchStart _ _ _ _ _ _ _ _ Hd O OR Oi Ii Og Cok Av)as(Q&_).
rewrite Pa in Q;destruct(Q _(or_introl eq_refl)o eq_refl)as(pv&Pv&Bp).
assert(E:pval(20%Z,[])[ValWord a;ValWord n;ValWord o]=Some(20+0)%Z)by reflexivity.
pose proof(f_equal(fun o=>match o with Some z=>z|None=>0%Z end)(eq_trans(eq_sym Pv)E))as Pq;cbv beta iota in Pq;subst pv;lia.
- intros ->a sl c n o Av.
destruct(cokR_req(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelA(fun _=>[])scratchStart _ _ _ _ _ _ _ _ Hd O OR Oi Ii Og Cok Av)as(Q&_).
rewrite Pa2 in Q;destruct(Q _(or_introl eq_refl)o eq_refl)as(pv&Pv&Bp).
assert(E:pval(20%Z,[])[ValWord a;ValWord sl;ValWord c;ValWord n;ValWord o]=Some(20+0)%Z)by reflexivity.
pose proof(f_equal(fun o=>match o with Some z=>z|None=>0%Z end)(eq_trans(eq_sym Pv)E))as Pq;cbv beta iota in Pq;subst pv;lia.
Qed.
    End QbEw.
Module QbEx.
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
Import RunInvCont.
Import SiteEm QiZ Qeh PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QeS Qc0 Qs9 Qk2 QBx.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QBx Qf9 QFE Qk2 QEg QEr.
Import Qca QeS Qjy SiteTracker.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition brI2:prog 64:=If(Cmp asm.Lower(Var Local(strlit "size"))(Var Local(strlit "avail")))(Assign Local(strlit "avail")(Var Local(strlit "size")))panLang.Skip.
Definition brMc:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "out");Op asm.Add[Var Local(strlit "buf");Var Local(strlit "start")];Var Local(strlit "avail")].
Definition brA1:prog 64:=Assign Local(strlit "avail")(Op asm.Sub[Var Local(strlit "buf_len");Var Local(strlit "start")]).
Definition brI1:prog 64:=If(Cmp asm.Lower(Var Local(strlit "start"))(Var Local(strlit "buf_len")))(Seq brA1(Seq brI2 brMc))panLang.Skip.
Definition brMz:prog 64:=panLang.Call(Some(None,None))(strlit "memzero")[Op asm.Add[Var Local(strlit "out");Var Local(strlit "avail")];Op asm.Sub[Var Local(strlit "size");Var Local(strlit "avail")]].
Definition brB:prog 64:=Dec(strlit "avail")One(panLang.Const(n2w 0))(Seq brI1(Seq brMz(panLang.Return(panLang.Const(n2w 0))))).
Lemma brB_eq:Yh guestFn_buffer_read=brB.
Proof. reflexivity. Qed.
Definition brW(f:funname):bool:=bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "memzero").
Definition YfUs(q:prog 64):bool:=match q with panLang.Call _ _ _=>true|DecCall _ _ _ _ _=>true|Seq(panLang.Call _ _ _)_=>true|Seq(If _ _ _)(Seq _ _)=>true|_=>false end.
Definition YfUt {F}(u:state 64 F)(sz:word 64):=exists av,FLOOKUP(locals u)(strlit "avail")=Some(ValWord av) /\w2n av<=w2n sz.
Lemma cmp_words {F}(s:state 64 F)c x y g:eval s(Cmp c(Var Local x)(Var Local y))=Some(ValWord g) ->exists a b,FLOOKUP(locals s)x=Some(ValWord a) /\FLOOKUP(locals s)y=Some(ValWord b).
Proof.
cbn[eval];destruct(FLOOKUP(locals s)x)as[[[a]|?|? ?]|];destruct(FLOOKUP(locals s)y)as[[[b]|?|? ?]|];intro E;try discriminate E;exists a,b;split;reflexivity.
Qed.
Lemma br_step_I2 {F}(s u:state 64 F)sz:FLOOKUP(locals s)(strlit "size")=Some(ValWord sz) ->evaluate(brI2,s)=(None,u) ->YfUt u sz.
Proof.
intros Ls E;destruct(YdOK _ _ _ _ E)as(g&G& [(Nz&Eb)|(Z& ->)]);destruct(cmp_words _ _ _ _ _ G)as(a&b&La&Lb);rewrite Ls in La;injection La as<-;rewrite(cmp_eval _ _ _ _ sz b Ls Lb)in G;injection G as G.
- destruct(YF2 _ _ _ _ Eb)as(v&Ev& ->);cbn[eval]in Ev;rewrite Ls in Ev;injection Ev as<-.
exists sz;split;[exact(Ypo _ _ _)|lia].
- pose proof(YdOM asm.Lower sz b g G Z)as Fl;cbn[asm.word_cmp]in Fl.
exists b;split;[exact Lb|].
destruct(N.le_gt_cases(w2n b)(w2n sz))as[Le|Lt];[exact Le|apply(proj2(WORD_LO sz b))in Lt;rewrite Lt in Fl;discriminate Fl].
Qed.
Lemma br_step_I1 {F}(s u:state 64 F)sz:YfUt s sz ->FLOOKUP(locals s)(strlit "size")=Some(ValWord sz) ->evaluate(brI1,s)=(None,u) ->YfUt u sz.
Proof.
intros Av Ls E;destruct(YdOK _ _ _ _ E)as(g&_& [(_&Et)|(_& ->)]);[|exact Av].
destruct(seq_none _ _ _ _ Et)as(m1&Ea&Er).
destruct(YF2 _ _ _ _ Ea)as(v1&_& ->).
destruct(seq_none _ _ _ _ Er)as(m2&Ei&Em).
assert(Ls1:FLOOKUP(locals(set_var(strlit "avail")v1 s))(strlit "size")=Some(ValWord sz))by(rewrite YuO by discriminate;exact Ls).
destruct(br_step_I2 _ _ sz Ls1 Ei)as(av&La&Le).
destruct(call_none _ _ _ _ Em)as(bm&lsm&rtm&vm&zm&_&_& ->).
exists av;split;[exact La|exact Le].
Qed.
Lemma YfUu {F} k(en:state 64 F)q u:keeps_local k brB&&nobind k brB=true ->lreach brB en q u ->FLOOKUP(locals u)k=FLOOKUP(locals en)k.
Proof. intros A R;exact(YjI k brB en q u A R). Qed.
Lemma br_inv {F}(en:state 64 F)sz q u:FLOOKUP(locals en)(strlit "size")=Some(ValWord sz) ->lreach brB en q u ->YfUs q=true ->YfUt u sz.
Proof.
intros Ls R;induction R as[|p s q u R IH L];[intro N;discriminate N|intro N].
pose proof(YfUu(strlit "size")en p s ltac:(vm_compute;reflexivity)R)as Lss;rewrite Ls in Lss.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[brB brI1 brI2 brA1 brMc brMz Qca.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst;cbn[YfUs]in N;try discriminate N;try(destruct(negb _);cbn[YfUs]in N;discriminate N)|]);[..|destruct I].
all:first[ (match goal with Hx:eval _(panLang.Const _)=Some _|- _=>cbn[eval]in Hx;injection Hx as<- end;exists(n2w 0);split;[exact(Ypo _ _ _)|change(w2n(n2w 0:word 64))with 0;lia]) |exact(IH eq_refl) |(match goal with Hx:evaluate _=(None,_) |- _=>first[exact(br_step_I1 _ _ sz(IH eq_refl)Lss Hx)|exact(br_step_I2 _ _ sz Lss Hx)]end)].
Qed.
  Lemma YfUv:Qca.callees brB=[strlit "memcpy";strlit "memzero"].
Proof. reflexivity. Qed.
Lemma br_act {F}(en:state 64 F)b0 e0 q u:act brW brB en b0 e0 q u ->lreach brB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(YK4 _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic;rewrite YfUv in Ic.
destruct Ic as[<-|[<-|[]]];vm_compute in Wf;discriminate Wf.
Qed.
Example br_decl:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)], (Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
  Lemma YfUw args rs:wreq1(strlit "buffer_read")args=Some rs ->exists b l st n d w,args=[b;l;st;n;d] /\cval n=Some w/\rs=[(d,w2n w)].
Proof.
unfold wreq1;rewrite !(proj2(bool_decide_spec _)eq_refl).
assert(B:forall g,In g[strlit "memzero";strlit "memcpy";strlit "st_be64";strlit "st_be32";strlit "u256_to_be32"] ->bool_decide(strlit "buffer_read"=g)=false)by(intros g I;repeat(destruct I as[<-|I];[vm_compute;reflexivity|]);destruct I).
rewrite !B by(cbn;tauto).
destruct args as[|b[|l[|st[|n[|d[|x r]]]]]];try discriminate.
unfold cn;destruct(cval n)as[w|]eqn:Cv;cbn;[intros[= <-];exists b,l,st,n,d,w;auto|discriminate].
Qed.
End QbEx.
Module QbEy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ QsR Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiZ Qav Qeh PlacedSites HandlerFam3 Qvw CoreSites2 Qrv Qs1 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ QsR Qqf Qbe Qq3 CoreSites3 QeS QcI Qc0 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qs1 QEg Qrv Qr8 QEr QAe QbEr QZE QFE Qk2 Q2J Qayq Q9l Qav Qf9.
Import QFt QIS LinRel Qca QeS Qjy SiteTracker QsR QJ1.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem checked_helper_writesR {F} isW alts inS stat(rb:prog 64)(en:state 64 F)en0 c:code en=Yi ->chkR isW alts inS stat retsR prelR prrR rrelR[]en0([],[]) [] []rb=true -> (forall f,inS f=true ->fcheckR isW alts inS stat retsR prelR prrR rrelR f=true) ->okH scratchStart en0 en ->(forall q(u:state 64 F),reached rb en q u ->okG scratchStart stat u) -> (forall y sh args tl(u:state 64 F),reached rb en(DecCall y sh(strlit "alloc")args tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) -> (forall de dv(u:state 64 F),reached rb en(panLang.Store de dv)u ->Ykr de=None) -> (forall b0 e0 p s f args bd ls rt,act isW rb en b0 e0 p s ->YJ p f args ->isW f=true ->QJ.entry_call s f args bd ls rt ->YfJ bd(set_locals ls(dec_clock s))c) ->scratchStart<=w2n c ->YfJ rb en c.
Proof.
intros Ce Root Fall Ro HG HAall NoEv Calls Hc.
pose proof QbEr.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
apply(YfJl isW rb en c).
- intros b0 e1 de dv u dst v A D V.
pose proof(NoEv de dv u(Yk1 _ _ _ _ _ _ _ A))as K.
pose proof(actR_store isW alts inS stat retsR prelR prrR rrelR scratchStart rb en[]en0([],[])Ce Hd(N.le_refl _)HAall Root HG Ro(okR_nil _ en)Rs Fall(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e1 de dv u dst v A K D V)as Le.
rewrite LENGTH_length in Le.
apply YdI9;[unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia|lia].
- intros b0 e1 de dv u dst A D E.
pose proof(actR_byte isW alts inS stat retsR prelR prrR rrelR scratchStart rb en[]en0([],[])Ce Hd(N.le_refl _)HAall Root HG Ro(okR_nil _ en)Rs Fall(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e1 de dv u dst A D)as Le.
pose proof(YeOk dst)as Al;subst c;lia.
- exact Calls.
Qed.
Definition kS:=[strlit "keccak_f1600"].
Definition kal(f:funname):list(list(nat*N)*list(nat*(N*N))):=[([(0%nat,200)],[])].
Definition YfUx f:=existsb(fun g=>bool_decide(g=f))[strlit "keccak_absorb_block";strlit "keccak_f1600"].
Local Example kab_ok:chkR(fun _=>false)kal(fun g=>memb g kS)[]retsR prelR prrR rrelR[] [(strlit "stp",200)]([],[]) [] [] (bodyof(strlit "keccak_absorb_block"))=true/\ forallb(fcheckR(fun _=>false)kal(fun g=>memb g kS)[]retsR prelR prrR rrelR)kS=true/\ forallb(YaD sb_mark YfUx)(functions guestAst)=true/\excludes_site sb_mark YfUx(bodyof(strlit "keccak_absorb_block"))=true/\ FLOOKUP Yi(strlit "keccak_absorb_block")=Some([(strlit "stp",One);(strlit "blk",One)],(bodyof(strlit "keccak_absorb_block"),One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem YfUy {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "keccak_absorb_block")args bd ls rt ->forall d a,nth_error args 0=Some d ->eval s d=Some(ValWord a) ->w2n a+200<=scratchStart ->scratchStart<=w2n c ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d a Nd Ed Room Hc;destruct kab_ok as(Root&Fl&Cl&X&Du).
destruct(YdG s _ args bd ls rt _ _ _ 0%nat(strlit "stp")d C En Du eq_refl Nd)as(p& -> &Ep&Hp).
rewrite Ed in Ep;injection Ep as<-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ce:code en=Yi)by exact C.
apply(checked_helper_writesR(fun _=>false)kal(fun g=>memb g kS)[]_ en[(strlit "stp",200)]c Ce Root).
- intros f M;exact(proj1(forallb_forall _ _)Fl f(YsY f _ M)).
- intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Room.
- intros q u _ g c0 p0[].
- intros y sh args' tl u R;exfalso;pose proof(YaR sb_mark YfUx Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M.
- intros de dv u R;pose proof(YaR sb_mark YfUx Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;destruct(Ykr de);[discriminate M|reflexivity].
- intros b0 e1 p0 s0 f args' bd' ls' rt' _ _ Wf;discriminate Wf.
- exact Hc.
Qed.
  Definition kv(x:string):exp 64:=Var Local(strlit x).
Definition kg:exp 64:=Cmp asm.NotLower(kv "n")(Op asm.Add[kv "i";panLang.Const(n2w 136)]).
Definition kLb:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "keccak_absorb_block")[kv "stp";Op asm.Add[kv "p";kv "i"]]) (Assign Local(strlit "i")(Op asm.Add[kv "i";panLang.Const(n2w 136)])).
Definition kW:prog 64:=While kg kLb.
Definition kpad:exp 64:=Var Global(strlit "keccak_pad").
Definition kO:prog 64:=If(Cmp asm.Equal(Op asm.And[kv "out";panLang.Const(n2w 7)])(panLang.Const(n2w 0))) (Seq(panLang.Store(kv "out")(panLang.Load One(kv "stp"))) (Seq(panLang.Store(Op asm.Add[kv "out";panLang.Const(n2w 8)])(panLang.Load One(Op asm.Add[kv "stp";panLang.Const(n2w 8)]))) (Seq(panLang.Store(Op asm.Add[kv "out";panLang.Const(n2w 16)])(panLang.Load One(Op asm.Add[kv "stp";panLang.Const(n2w 16)]))) (panLang.Store(Op asm.Add[kv "out";panLang.Const(n2w 24)])(panLang.Load One(Op asm.Add[kv "stp";panLang.Const(n2w 24)])))))) (panLang.Call(Some(None,None))(strlit "memcpy")[kv "out";kv "stp";panLang.Const(n2w 32)]).
Definition kR:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "memzero")[kpad;panLang.Const(n2w 136)]) (Seq(panLang.Call(Some(None,None))(strlit "memcpy")[kpad;Op asm.Add[kv "p";kv "i"];kv "rem"]) (Seq(StoreByte(Op asm.Add[kpad;kv "rem"])(panLang.Const(n2w 1))) (Seq(StoreByte(Op asm.Add[kpad;panLang.Const(n2w 135)])(Op asm.Or[LoadByte(Op asm.Add[kpad;panLang.Const(n2w 135)]);panLang.Const(n2w 128)])) (Seq(panLang.Call(Some(None,None))(strlit "keccak_absorb_block")[kv "stp";kpad]) (Seq kO(panLang.Return(panLang.Const(n2w 0)))))))).
Definition kB:prog 64:=Dec(strlit "stp")One(Var Global(strlit "keccak_st")) (Seq(panLang.Call(Some(None,None))(strlit "memzero")[kv "stp";panLang.Const(n2w 200)]) (Dec(strlit "i")One(panLang.Const(n2w 0))(Seq kW(Dec(strlit "rem")One(Op asm.Sub[kv "n";kv "i"])kR)))).
Lemma kB_eq:Yh guestFn_keccak256=kB.
Proof. reflexivity. Qed.
Lemma YfUz {F} f args(s t:state 64 F)r:evaluate(panLang.Call(Some(None,None))f args,s)=(Some r,t) ->r<>Break/\r<>Continue.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- _;split;discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|injection E as<- _;split;discriminate].
destruct(clock s=?0);[injection E as<- _;split;discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z].
destruct o as[[| | | |v|tag exn|ev']|];try(injection E as<- _;split;discriminate);try discriminate E.
destruct(negb _)in E;[injection E as<- _;split;discriminate|discriminate E].
Qed.
Lemma YfV0 {F} k ex(s t:state 64 F)r:evaluate(Assign Local k ex,s)=(Some r,t) ->r<>Break/\r<>Continue.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex);[|injection E as<- _;split;discriminate].
destruct(is_valid_value _ _ _ _);[discriminate E|injection E as<- _;split;discriminate].
Qed.
Lemma kLb_run {F}(s u:state 64 F)r:evaluate(kLb,s)=(r,u) ->r=None \/r=Some Continue \/r=Some Break ->r=None/\exists iw,FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) /\locals u=locals(set_var(strlit "i")(ValWord(iw+n2w 136)%w)s).
Proof.
intros E Rr;unfold kLb in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(panLang.Call _ _ _,s))as[[r1|]m]eqn:Ec.
- injection E as<- <-;destruct(YfUz _ _ _ _ _ Ec)as(N1&N2);exfalso;destruct Rr as[Q|[Q|Q]];[discriminate Q|injection Q as ->;tauto|injection Q as ->;tauto].
- destruct(call_none _ _ _ _ Ec)as(bm&lsm&rtm&vm&zm&_&_& ->).
destruct r as[r|].
+destruct(YfV0 _ _ _ _ _ E)as(N1&N2);exfalso;destruct Rr as[Q|[Q|Q]];[discriminate Q|injection Q as ->;tauto|injection Q as ->;tauto].
+destruct(YF2 _ _ _ _ E)as(v&Ev& ->);split;[reflexivity|].
unfold kv in Ev;cbn[eval extra.OPT_MMAP]in Ev;cbn[locals set_locals]in Ev.
destruct(FLOOKUP(locals s)(strlit "i"))as[[[iw]| |]|]eqn:Li;cbn in Ev;try discriminate Ev.
injection Ev as<-;exists iw;split;[reflexivity|].
cbn[set_var set_locals locals];rewrite ?(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YfV1 {F}(s:state 64 F)nw w:FLOOKUP(locals s)(strlit "n")=Some(ValWord nw) ->eval s kg=Some(ValWord w) ->exists iw,FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) /\w=(if asm.word_cmp asm.NotLower nw(iw+n2w 136)%w then n2w 1 else n2w 0).
Proof.
intros Ln E;unfold kg,kv in E;cbn[eval extra.OPT_MMAP]in E;rewrite Ln in E.
destruct(FLOOKUP(locals s)(strlit "i"))as[[[iw]| |]|]eqn:Li;cbn in E;try discriminate E.
exists iw;split;[reflexivity|];rewrite ?(proj1 WORD_ADD_0)in E;injection E as<-;reflexivity.
Qed.
Definition KP {F}(st nw:word 64)(u:state 64 F):= (forall v,FLOOKUP(locals u)(strlit "stp")=Some v ->v=ValWord st) /\ (forall v,FLOOKUP(locals u)(strlit "i")=Some v ->exists w,v=ValWord w/\w2n w<=w2n nw) /\ (forall v,FLOOKUP(locals u)(strlit "rem")=Some v ->exists w,v=ValWord w/\w2n w<136) /\ FLOOKUP(locals u)(strlit "n")=Some(ValWord nw).
Lemma KP_locals {F} st nw(s u:state 64 F):locals u=locals s ->KP st nw s ->KP st nw u.
Proof. intros L;unfold KP;rewrite L;exact(fun x=>x). Qed.
Lemma KP_set_i {F} st nw(s:state 64 F)w:w2n w<=w2n nw ->KP st nw s ->KP st nw(set_var(strlit "i")(ValWord w)s).
Proof.
intros B(P1&P2&P3&Ln);split;[|split;[|split]].
- rewrite YuO by discriminate;exact P1.
- rewrite Ypo;intros v Q;injection Q as<-;exists w;auto.
- rewrite YuO by discriminate;exact P3.
- rewrite YuO by discriminate;exact Ln.
Qed.
Lemma wadd136(iw nw:word 64):w2n iw<=w2n nw ->w2n nw+136<dimword 64 ->w2n(iw+n2w 136)%w=w2n iw+136.
Proof. intros B Fit;rewrite wadd;[reflexivity|change(w2n(n2w 136:word 64))with 136;lia]. Qed.
Lemma kW_exit {F} st nw:w2n nw+136<dimword 64 ->forall(s u:state 64 F),KP st nw s ->evaluate(kW,s)=(None,u) ->KP st nw u/\exists iw,FLOOKUP(locals u)(strlit "i")=Some(ValWord iw) /\w2n nw<w2n iw+136.
Proof.
intros Fit.
assert(G:forall k(s u:state 64 F),clock s=k ->KP st nw s ->evaluate(kW,s)=(None,u) ->KP st nw u/\exists iw,FLOOKUP(locals u)(strlit "i")=Some(ValWord iw) /\w2n nw<w2n iw+136).
{ intro k;induction k as[k IH]using(well_founded_induction N.lt_wf_0);intros s u Ck Kp E.
destruct(while_step _ _ _ _ _ E)as[(w&Gv&W0&_& ->)|[(w&Gv&Nz&Cl&r1&u1&B&Rest)|(Nn&_)]].
- split;[exact Kp|];pose proof Kp as(_&P2&_&Ln).
destruct(YfV1 s nw w Ln Gv)as(iw&Li&Ew).
destruct(P2 _ Li)as(iw' &Q&Bi);injection Q as<-.
pose proof(YdOM asm.NotLower nw(iw+n2w 136)%w w(eq_sym Ew)W0)as Fl;cbn[asm.word_cmp]in Fl.
apply negb_false_iff in Fl;apply WORD_LO in Fl;rewrite(wadd136 iw nw Bi Fit)in Fl.
exists iw;split;[exact Li|exact Fl].
- pose proof Kp as(_&P2&_&Ln).
destruct(YfV1 s nw w Ln Gv)as(iw&Li&Ew).
destruct(P2 _ Li)as(iw' &Q&Bi);injection Q as<-.
pose proof(YdOL asm.NotLower nw(iw+n2w 136)%w w(eq_sym Ew)Nz)as Tr;cbn[asm.word_cmp]in Tr.
apply negb_true_iff in Tr.
assert(Le:w2n(iw+n2w 136)%w<=w2n nw).
{ destruct(N.le_gt_cases(w2n(iw+n2w 136)%w)(w2n nw))as[L|L];[exact L|apply(proj2(WORD_LO nw _))in L;rewrite L in Tr;discriminate Tr]. }
destruct Rest as[(Rn&E1)|[(Rb&_& ->)|(N1&_&_&Rr&_)]].
+destruct(kLb_run _ _ _ B(ltac:(destruct Rn;[left|right;left];assumption)))as(-> &iw2&Li2&Lu).
change(locals(dec_clock s))with(locals s)in Li2;rewrite Li in Li2;injection Li2 as<-.
assert(K1:KP st nw u1).
{ apply(KP_locals st nw(set_var(strlit "i")(ValWord(iw+n2w 136)%w)(dec_clock s))u1 Lu).
apply KP_set_i;[exact Le|exact(KP_locals st nw s(dec_clock s)eq_refl Kp)]. }
assert(Lt:clock u1<k).
{ pose proof(panSem.evaluate_clock _ _ _ _ B)as Cb;change(clock(dec_clock s))with(clock s-1)in Cb;lia. }
exact(IH(clock u1)Lt u1 u eq_refl K1 E1).
+destruct(kLb_run _ _ _ B(or_intror(or_intror Rb)))as(Q&_);rewrite Rb in Q;discriminate Q.
+exfalso;exact(N1(eq_sym Rr)).
- exfalso;exact(Nn eq_refl). }
intros s u;exact(G(clock s)s u eq_refl).
Qed.
Lemma kLb_step {F} st nw(s u:state 64 F)w r:w2n nw+136<dimword 64 ->KP st nw s ->eval s kg=Some(ValWord w) ->w<>n2w 0 ->evaluate(kLb,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) ->KP st nw u.
Proof.
intros Fit Kp Gv Nz B Rn;pose proof Kp as(_&P2&_&Ln).
destruct(YfV1 s nw w Ln Gv)as(iw&Li&Ew).
destruct(P2 _ Li)as(iw' &Q&Bi);injection Q as<-.
pose proof(YdOL asm.NotLower nw(iw+n2w 136)%w w(eq_sym Ew)Nz)as Tr;cbn[asm.word_cmp]in Tr;apply negb_true_iff in Tr.
assert(Le:w2n(iw+n2w 136)%w<=w2n nw).
{ destruct(N.le_gt_cases(w2n(iw+n2w 136)%w)(w2n nw))as[L|L];[exact L|apply(proj2(WORD_LO nw _))in L;rewrite L in Tr;discriminate Tr]. }
destruct(kLb_run _ _ _ B(ltac:(destruct Rn;[left|right;left];assumption)))as(_&iw2&Li2&Lu).
change(locals(dec_clock s))with(locals s)in Li2;rewrite Li in Li2;injection Li2 as<-.
apply(KP_locals st nw(set_var(strlit "i")(ValWord(iw+n2w 136)%w)(dec_clock s))u Lu).
apply KP_set_i;[exact Le|exact(KP_locals st nw s(dec_clock s)eq_refl Kp)].
Qed.
Lemma KP_set_stp {F} st nw(s:state 64 F):KP st nw s ->KP st nw(set_var(strlit "stp")(ValWord st)s).
Proof.
intros(P1&P2&P3&Ln);split;[|split;[|split]].
- rewrite Ypo;intros v Q;injection Q as<-;reflexivity.
- rewrite YuO by discriminate;exact P2.
- rewrite YuO by discriminate;exact P3.
- rewrite YuO by discriminate;exact Ln.
Qed.
Lemma YfV2 {F} st nw(s:state 64 F)val:KP st nw s ->(exists iw,FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) /\w2n nw<w2n iw+136) ->eval s(Op asm.Sub[Var Local(strlit "n");Var Local(strlit "i")])=Some val ->KP st nw(set_var(strlit "rem")val s).
Proof.
intros Kp(iw&Li&Lt)E;pose proof Kp as(P1&P2&P3&Ln).
destruct(P2 _ Li)as(iw' &Q&Bi);injection Q as<-.
cbn[eval extra.OPT_MMAP]in E;rewrite Ln,Li in E;cbn in E;injection E as<-.
assert(Sub:w2n(nw-iw)%w=w2n nw-w2n iw)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact Bi]).
split;[|split;[|split]].
- rewrite YuO by discriminate;exact P1.
- rewrite YuO by discriminate;exact P2.
- rewrite Ypo;intros v Q;injection Q as<-;eexists;split;[reflexivity|rewrite Sub;lia].
- rewrite YuO by discriminate;exact Ln.
Qed.
Lemma KP_keep {F} st nw a(s u:state 64 F):forallb(fun k=>keeps_local k a)[strlit "stp";strlit "i";strlit "rem";strlit "n"]=true ->evaluate(a,s)=(None,u) ->KP st nw s ->KP st nw u.
Proof.
intros A E(P1&P2&P3&Ln);rewrite forallb_forall in A.
assert(K:forall k,In k[strlit "stp";strlit "i";strlit "rem";strlit "n"] ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intros k I;exact(YeO k(a,s)(A k I)None u E(or_introl eq_refl))).
split;[|split;[|split]];(rewrite K by(cbn;tauto);assumption).
Qed.
Definition is_rem(q:prog 64):bool:=match q with Dec x _ _ _=>bool_decide(x=strlit "rem") |_=>false end.
Definition KI {F} st nw(q:prog 64)(u:state 64 F):=KP st nw u/\(is_rem q=true ->exists iw,FLOOKUP(locals u)(strlit "i")=Some(ValWord iw) /\w2n nw<w2n iw+136).
Lemma k_inv {F}(en:state 64 F)st nw q u:code en=Yi ->FLOOKUP(globals en)(strlit "keccak_st")=Some(ValWord st) ->w2n nw+136<dimword 64 ->KP st nw en ->lreach kB en q u ->KI st nw q u.
Proof.
intros Ce Gs Fit K0 R;induction R as[|p s q u R IH L];[split;[exact K0|intro N;discriminate N]|].
pose proof(YdOF(strlit "keccak_st")12 kB en p s Ce ltac:(vm_compute;reflexivity)R)as Gss;rewrite Gs in Gss.
destruct IH as(Kp&Ex).
pose proof(lreach_sub _ _ _ _ R)as I;cbv[kB kR kO kW kLb kg kpad kv Qca.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst|]);[..|destruct I].
all:first[match goal with Hx:eval _(Var Global _)=Some _|- _=>cbn[eval]in Hx;rewrite Gss in Hx;injection Hx as<-;split;[exact(KP_set_stp st nw _ Kp)|intro N;vm_compute in N;discriminate N]end|match goal with Hx:eval _(panLang.Const _)=Some _|- _=>cbn[eval]in Hx;injection Hx as<-;split;[apply KP_set_i;[change(w2n(n2w 0:word 64))with 0;lia|exact Kp]|intro N;vm_compute in N;discriminate N]end|match goal with Hx:eval _(Op asm.Sub _)=Some _|- _=>split;[exact(YfV2 st nw _ _ Kp(Ex eq_refl)Hx)|intro N;vm_compute in N;discriminate N]end|match goal with Hx:evaluate(While _ _,_)=(None,_) |- _=>destruct(kW_exit st nw Fit _ _ Kp Hx)as(K1&X1);split;[exact K1|intros _;exact X1]end|match goal with Hx:evaluate(_,dec_clock _)=(_,_),Gx:eval _ _=Some(ValWord _),Nx:_<>n2w 0,Rx:_=None \/_=Some Continue|- _=>split;[exact(kLb_step st nw _ _ _ _ Fit Kp Gx Nx Hx Rx)|intro N;vm_compute in N;discriminate N]end|match goal with Hx:evaluate(_,_)=(None,_) |- _=>split;[refine(KP_keep st nw _ _ _ _ Hx Kp);vm_compute;reflexivity|intro N;vm_compute in N;discriminate N]end|split;[exact Kp|intro N;first[vm_compute in N;discriminate N|destruct(negb _);vm_compute in N;discriminate N]] |split;[exact(KP_locals st nw _ _ eq_refl Kp)|intro N;vm_compute in N;discriminate N]].
Qed.
Definition isWK(f:funname):bool:=bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "keccak_absorb_block").
Lemma k_act {F}(en:state 64 F)b0 e0 q u:act isWK kB en b0 e0 q u ->lreach kB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(YK4 _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic.
assert(Cl:forallb isWK(Qca.callees kB)=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Cl;rewrite(Cl f Ic)in Wf;discriminate Wf.
Qed.
Lemma YfV3 {F}(s:state 64 F)e v:eval s(panLang.Load One e)=Some v ->length(flatten v)=1%nat.
Proof.
cbn[eval];destruct(is_wf_shape _ _);[|discriminate];destruct(eval s e)as[[[w]| |]|];try discriminate.
unfold mem_load;cbn;destruct(classical_dec _);[intros[= <-];reflexivity|discriminate].
Qed.
Example k_decls:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_keccak256,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YfV4 {F}(en:state 64 F)(st pad o nw c:word 64):code en=Yi ->FLOOKUP(globals en)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals en)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(locals en)(strlit "out")=Some(ValWord o) ->KP st nw en ->w2n nw+136<dimword 64 ->w2n st+200<=scratchStart ->w2n pad+136<=scratchStart ->w2n o+32<=scratchStart ->scratchStart<=w2n c ->YfJ(Yh guestFn_keccak256)en c.
Proof.
intros Ce Gst Gpd Lo K0 Fit Rst Rpd Ro Hc;rewrite kB_eq.
pose proof QbEr.scratch_room2 as Hd0.
assert(Site:forall p(s:state 64 F),lreach kB en p s ->code s=Yi/\FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\FLOOKUP(locals s)(strlit "out")=Some(ValWord o) /\KI st nw p s).
{ intros p s R;split;[exact(Ydb _ _ _ _ Ce R)|split;[|split;[|split]]].
- rewrite(YdOF(strlit "keccak_st")12 kB en p s Ce ltac:(vm_compute;reflexivity)R);exact Gst.
- rewrite(YdOF(strlit "keccak_pad")12 kB en p s Ce ltac:(vm_compute;reflexivity)R);exact Gpd.
- rewrite(YjI(strlit "out")kB en p s ltac:(vm_compute;reflexivity)R);exact Lo.
- exact(k_inv en st nw p s Ce Gst Fit K0 R). }
apply(YfJl isWK kB en c).
- intros b0 e0 de dv s dst v A D V;pose proof(k_act en _ _ _ _ A)as R.
destruct(Site _ _ R)as(Cs&Gs&Gp&Los&_).
pose proof(lreach_sub _ _ _ _ R)as I;cbv[kB kR kO kW kLb kg kpad kv Qca.subs app]in I.
assert(W:forall k,k<=24 ->w2n dst=w2n o+k ->length(flatten v)=1%nat ->misses_words c dst(flatten v)).
{ intros k Bk Ed Lv;apply YdI9;rewrite Lv;cbn;[unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia|right;lia]. }
repeat(destruct I as[E|I];[first[discriminate E|injection E as<- <-]|]);[..|destruct I].
all:pose proof(YfV3 _ _ _ V)as Lv;cbn[eval extra.OPT_MMAP]in D;rewrite Los in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-.
+exact(W 0 ltac:(lia)ltac:(lia)Lv).
+refine(W 8 ltac:(lia)_ Lv);rewrite wadd;[reflexivity|change(w2n(n2w 8:word 64))with 8;lia].
+refine(W 16 ltac:(lia)_ Lv);rewrite wadd;[reflexivity|change(w2n(n2w 16:word 64))with 16;lia].
+refine(W 24 ltac:(lia)_ Lv);rewrite wadd;[reflexivity|change(w2n(n2w 24:word 64))with 24;lia].
- intros b0 e0 de dv s dst A D;pose proof(k_act en _ _ _ _ A)as R.
destruct(Site _ _ R)as(Cs&Gs&Gp&Los& (P1&P2&P3&Ln) &_).
pose proof(lreach_sub _ _ _ _ R)as I;cbv[kB kR kO kW kLb kg kpad kv Qca.subs app]in I.
assert(W:w2n dst<w2n c ->c<>byte_align dst)by(intros Lt E;pose proof(YeOk dst);subst c;lia).
repeat(destruct I as[E|I];[first[discriminate E|injection E as<- <-]|]);[..|destruct I].
+cbn[eval extra.OPT_MMAP]in D;rewrite Gp in D.
destruct(FLOOKUP(locals s)(strlit "rem"))as[vr|]eqn:Lr;[|cbn in D;discriminate D].
destruct(P3 _ eq_refl)as(r& -> &Br).
cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-.
apply W;rewrite wadd;lia.
+cbn[eval extra.OPT_MMAP]in D;rewrite Gp in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-.
apply W;rewrite wadd;change(w2n(n2w 135:word 64))with 135;lia.
- intros b0 e0 p s f args bd ls rt A Here Wf En;pose proof(k_act en _ _ _ _ A)as R.
destruct(Site _ _ R)as(Cs&Gs&Gp&Los& (P1&P2&P3&Ln) &_).
pose proof(lreach_sub _ _ _ _ R)as I;cbv[kB kR kO kW kLb kg kpad kv Qca.subs app]in I.
destruct(QbEr.helper_decls)as(_&Dz&Dc);destruct kab_ok as(_&_&_&_&Dk).
repeat(destruct I as[<-|I];[cbn[YJ]in Here;try contradiction|]);[..|destruct I];destruct Here as[<- <-].
+destruct(YdG s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ Cs En Dz eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;pose proof(P1 _ Eb)as Q;injection Q as ->.
destruct(YdG s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ Cs En Dz eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;injection El as<-.
exact(YcOs _ st 200 c Hb Hl ltac:(lia)ltac:(lia)).
+destruct(YdG s _ _ bd ls rt _ _ _ 0%nat(strlit "stp")_ Cs En Dk eq_refl eq_refl)as(base&_&Eb&_).
pose proof Eb as Eb';cbn[eval]in Eb';pose proof(P1 _ Eb')as Q;injection Q as ->.
exact(YfUy s _ bd ls rt c Cs En _ st eq_refl Eb ltac:(lia)Hc).
+destruct(YdG s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ Cs En Dz eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;rewrite Gp in Eb;injection Eb as<-.
destruct(YdG s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ Cs En Dz eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;injection El as<-.
exact(YcOs _ pad 136 c Hb Hl ltac:(lia)ltac:(lia)).
+destruct(YdG s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ Cs En Dc eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;rewrite Gp in Eb;injection Eb as<-.
destruct(YdG s _ _ _ ls rt _ _ _ 2%nat(strlit "n")_ Cs En Dc eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;destruct(P3 _ El)as(r&Q&Br);injection Q as<-.
refine(YbfE _ pad(w2n len)c Hb _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia].
+destruct(YdG s _ _ bd ls rt _ _ _ 0%nat(strlit "stp")_ Cs En Dk eq_refl eq_refl)as(base&_&Eb&_).
pose proof Eb as Eb';cbn[eval]in Eb';pose proof(P1 _ Eb')as Q;injection Q as ->.
exact(YfUy s _ bd ls rt c Cs En _ st eq_refl Eb ltac:(lia)Hc).
+destruct(YdG s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ Cs En Dc eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;rewrite Los in Eb;injection Eb as<-.
destruct(YdG s _ _ _ ls rt _ _ _ 2%nat(strlit "n")_ Cs En Dc eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;injection El as<-.
exact(YbfE _ o 32 c Hb Hl ltac:(lia)ltac:(lia)).
Qed.
Lemma entry3 {F}(s:state 64 F)f x y z b0 args vs body ls rt:code s=Yi ->FLOOKUP Yi f=Some([(x,One);(y,One);(z,One)],(b0,One)) ->extra.OPT_MMAP(eval s)args=Some vs ->QJ.entry_call s f args body ls rt ->exists wa wb wc,vs=[ValWord wa;ValWord wb;ValWord wc] /\body=b0/\ls=(FEMPTY|++list.ZIP([x;y;z],[ValWord wa;ValWord wb;ValWord wc])).
Proof.
intros C D Av(vs' &Av' &L&_);rewrite Av in Av';injection Av' as<-;unfold lookup_code in L;rewrite C,D in L.
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Rel);apply bool_decide_spec in Rel.
pose proof(YSd _ _ Rel)as RL;destruct vs as[|va[|vb[|vc[|vd r]]]];cbn in RL;try discriminate RL.
pose proof(Ydhx _ _ 0 _ _ Rel eq_refl eq_refl)as Sa;pose proof(Ydhx _ _ 1 _ _ Rel eq_refl eq_refl)as Sb;pose proof(Ydhx _ _ 2 _ _ Rel eq_refl eq_refl)as Sc;cbn in Sa,Sb,Sc.
destruct(YeQn va(eq_sym Sa))as(wa& ->);destruct(YeQn vb(eq_sym Sb))as(wb& ->);destruct(YeQn vc(eq_sym Sc))as(wc& ->).
exists wa,wb,wc;split;[reflexivity|split;reflexivity].
Qed.
  Theorem YfV5 {F}(s:state 64 F)args bd ls rt c st pad:code s=Yi ->QJ.entry_call s(strlit "keccak256")args bd ls rt ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->w2n st+200<=scratchStart ->w2n pad+136<=scratchStart ->forall vs nw o,extra.OPT_MMAP(eval s)args=Some vs ->nth_error vs 1=Some(ValWord nw) ->nth_error vs 2=Some(ValWord o) ->w2n nw+136<dimword 64 ->w2n o+32<=scratchStart ->scratchStart<=w2n c ->YfJ bd(set_locals ls(dec_clock s))c.
Proof.
intros C En Gs Gp Rs Rp vs nw o Av N1 N2 Fit Ro Hc.
destruct(entry3 s _ _ _ _ _ args vs bd ls rt C k_decls Av En)as(wa&wb&wc& -> & -> & ->).
cbn in N1,N2;injection N1 as<-;injection N2 as<-.
refine(YfV4(set_locals _(dec_clock s))st pad wc wb c C Gs Gp _ _ Fit Rs Rp Ro Hc).
- cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- split;[|split;[|split]];cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;[intros v Q;vm_compute in Q;discriminate Q..|reflexivity].
Qed.
End QbEy.
Module QbEz.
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
Import QT QN QU QkO QbX.
Open Scope N_scope.
Import QtK QaN Qt7 QJ Qaf QcI QEM Qap Qx4 QpM Qs9 Qav QEg QIQ.
Import Parameters.
Import alignment.
Import LowCells QcI.
Import list.
Import alist.
Import Qvw Qaeo QML Qbs Qs5 QaN Qt7 Qrv Qaa QNb QbP QkU Qvq.
Open Scope N_scope.
  Definition YfV6 f:=YdKn f||bool_decide(f=strlit "alloc").
Example fresh_alloc_no_stores:forallb(YaD is_store YfV6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YfV7 tab(gw:list varname)(N off:N)(v:exp 64):bool:=YdKw tab N off v||match v with Var Global g=>existsb(fun h=>bool_decide(h=g))gw&&(off+8<=?N)|_=>false end.
  Definition YfV8(key:varname)(N:N)(f:funname)(args:list(exp 64)):bool:= (bool_decide(f=strlit "memzero") &&match args with[Var Local k;panLang.Const c]=>bool_decide(k=key) &&(w2n c<=?N) &&(w2n c+32<?18446744073709551616)|_=>false end) || (bool_decide(f=strlit "memcpy") &&match args with[Var Local k;_;panLang.Const c]=>bool_decide(k=key) &&(w2n c<=?N) &&(w2n c+32<?18446744073709551616)|_=>false end).
Lemma YfV9 key N f args:YfV8 key N f args=true -> (f=strlit "memzero" /\exists c,args=[Var Local key;panLang.Const c] /\w2n c<=N/\w2n c+32<18446744073709551616) \/ (f=strlit "memcpy" /\exists src c,args=[Var Local key;src;panLang.Const c] /\w2n c<=N/\w2n c+32<18446744073709551616).
Proof.
unfold YfV8;intro H;apply Bool.orb_true_iff in H as[H|H];apply Bool.andb_true_iff in H as(Ef&H);apply bool_decide_spec in Ef;subst f;[left|right];split;auto.
all:repeat match type of H with context[match ?x with _=>_ end]=>is_var x;destruct x;try discriminate H end.
all:repeat match goal with H:(_&&_)%bool=true|- _=>apply Bool.andb_true_iff in H as[H ?]end.
all:repeat match goal with H:bool_decide _=true|- _=>apply bool_decide_spec in H;subst end.
all:repeat match goal with H:(_<=? _)=true|- _=>apply N.leb_le in H|H:(_<? _)=true|- _=>apply N.ltb_lt in H end.
all:eauto.
Qed.
Lemma YfVA(k:option(option(varkind*varname)*option(eid*(varname*prog 64))))(b:bool):match k with Some(None,None)=>b|_=>false end=true ->k=Some(None,None) /\b=true.
Proof. destruct k as[[[[]|][[? []]|]]|];intro H;try discriminate H;auto. Qed.
Fixpoint slot_ok(key:varname)(tab:list(varname*shape))(gw:list varname)(N:N)(p:prog 64):bool:=match p with|panLang.Store a v=>match YAp key a with Some off=>YfV7 tab gw N off v|None=>false end|Seq a b|If _ a b=>slot_ok key tab gw N a&&slot_ok key tab gw N b|Dec k sh _ b=>negb(bool_decide(k=key)) &&match tab_find tab k with None=>true|Some sh'=>YdKu sh' &&YdKu sh end&&slot_ok key tab gw N b|DecCall k sh f _ b=>YfV6 f&&negb(bool_decide(k=key)) &&YdKu sh&&match tab_find tab k with None=>true|Some sh'=>YdKu sh' end&&slot_ok key tab gw N b|Assign Local k _=>negb(bool_decide(key=k)) |panLang.Call k f args=>match k with Some(None,None)=>YfV8 key N f args|_=>false end|panLang.Skip|panLang.Return _|Raise _ _=>true|_=>false end.
Lemma YfVB key tab gw N p:slot_ok key tab gw N p=true ->framed key p=true/\shape_checked p=true.
Proof.
induction p;cbn[slot_ok framed shape_checked];intro H;try discriminate H;try(split;reflexivity).
all:try(apply YfVA in H as(-> &_);split;reflexivity).
all:repeat match goal with H:(_&&_)%bool=true|- _=>apply Bool.andb_true_iff in H as[? ?]end;try solve[auto].
all:try(destruct v;[|discriminate H];split;[exact H|reflexivity]).
all:match goal with I1:slot_ok _ _ _ _ ?a=true->_,I2:slot_ok _ _ _ _ ?b=true->_,A:slot_ok _ _ _ _ ?a=true,B:slot_ok _ _ _ _ ?b=true|-_=>destruct(I1 A)as[-> ->];destruct(I2 B)as[-> ->];split;reflexivity end.
Qed.
Lemma YfVC tab gw N off v:YfV7 tab gw N off v=true ->off+8<=N.
Proof.
unfold YfV7,YdKw;intro H;apply Bool.orb_true_iff in H as[H|H];[apply Bool.orb_true_iff in H as[H|H]|].
- apply Bool.andb_true_iff in H as(_&H);apply N.leb_le;exact H.
- destruct v;try discriminate H;destruct v;try discriminate H;destruct(tab_find tab m);try discriminate H;destruct(YdKv s);try discriminate H;apply Bool.andb_true_iff in H as(_&H);apply N.leb_le;exact H.
- destruct v;try discriminate H;destruct v;try discriminate H;apply Bool.andb_true_iff in H as(_&H);apply N.leb_le;exact H.
Qed.
Theorem YfVD {F} key tab gw N p:slot_ok key tab gw N p=true ->forall(s:state 64 F)base a,code s=Yi ->Ya s key base ->YdL0 tab s -> (forall h,List.In h gw ->YiN s h) ->w2n base+N<=dimword 64 ->(w2n a+8<=w2n base \/w2n base+N<=w2n a) ->YfJ p s a.
Proof.
intros Sl s base a C K Ts Gw Fit Out.
assert(Inv:forall q u,reached p s q u ->(slot_ok key tab gw N q=true/\Ya u key base/\YdL0 tab u) \/excludes_site is_store YfV6 q=true \/exists b en,reached b en q u/\YfJ b en a).
{ induction 1 as[|p' s' q u R IH Edge];[left;auto|].
pose proof(YN _ _ C _ _ R)as Cs.
destruct IH as[(Sq&Ku&Tu)|[Ex|(b&en&Rb&Ws)]]; [|right;left;exact(Yy5 is_store YfV6 fresh_alloc_no_stores _ _ _ _ Cs Edge Ex) |right;right;exists b,en;split;[eapply reached_child;[exact Rb|exact Edge]|exact Ws]].
destruct Edge;cbn[slot_ok]in Sq;try discriminate Sq.
all:try(apply YfVA in Sq as(Ek&_);discriminate Ek).
all:try(match type of Sq with context[match ?x with _=>_ end]=>is_var x;destruct x as[[]|];discriminate Sq end).
- apply Bool.andb_true_iff in Sq as(Nk&Sb);apply Bool.andb_true_iff in Nk as(Nk&Tk);apply Bool.negb_true_iff in Nk.
left;split;[exact Sb|split].
+unfold Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in Nk;discriminate Nk|exact Ku].
+intros y sh' v' Ty Fy;unfold set_var in Fy;cbn[set_locals locals]in Fy;rewrite FLOOKUP_UPDATE in Fy.
destruct(decide _)as[<-|_];[injection Fy as<-|exact(Tu y sh' v' Ty Fy)].
rewrite Ty in Tk;apply Bool.andb_true_iff in Tk as(A&B);destruct sh';try discriminate A;destruct sh;try discriminate B;congruence.
- apply Bool.andb_true_iff in Sq as(A&_);left;auto.
- apply Bool.andb_true_iff in Sq as(A&B);left;split;[exact B|].
destruct(YfVB _ _ _ _ _ A)as(Fk&Sc).
split;[unfold Ya;rewrite(Ybg key _ Fk _ _ None H Logic.I);exact Ku|].
intros y sh' v' Ty Fy.
pose proof(YbG1 y _ Sc _ _ None H Logic.I)as Ss;unfold YLC in Ss;rewrite Fy in Ss.
destruct(FLOOKUP(locals s0)y)as[v0|]eqn:F0;[|discriminate Ss];injection Ss as Ss;rewrite Ss;exact(Tu y sh' v0 Ty F0).
- apply Bool.andb_true_iff in Sq as(A&B);left;destruct(negb _);auto.
- apply YfVA in Sq as(-> &Sq);right;right;eexists _,_;split;[apply reached_root|].
unfold Ya in Ku.
destruct(YfV9 _ _ _ _ Sq)as[(-> &c& -> &Lc&Sm)|(-> &src&c& -> &Lc&Sm)].
+apply(YdKm s0(strlit "memzero")_ _ _ _ a Cs ltac:(vm_compute;reflexivity)H).
intros d n A;cbn[extra.OPT_MMAP eval]in A;rewrite Ku in A;injection A as<- <-.
change(dimword 64)with 18446744073709551616 in*;lia.
+apply(YdN9 s0 _ _ _ _ a Cs H).
intros d sv n A;cbn[extra.OPT_MMAP eval]in A;rewrite Ku in A.
destruct(eval s0 src);[|discriminate A];injection A as<- _<-.
change(dimword 64)with 18446744073709551616 in*;lia.
- right;left;repeat(apply Bool.andb_true_iff in Sq as(Sq&_));exact(YeI is_store YfV6 fresh_alloc_no_stores _ _ _ _ _ _ Cs H Sq).
- apply Bool.andb_true_iff in Sq as(Sq&Sb);apply Bool.andb_true_iff in Sq as(Sq&Tk);apply Bool.andb_true_iff in Sq as(Sq&Sh);apply Bool.andb_true_iff in Sq as(_&Nk);apply Bool.negb_true_iff in Nk.
left;split;[exact Sb|split].
+unfold Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in Nk;discriminate Nk|exact Ku].
+intros y sh' v' Ty Fy;unfold set_var in Fy;cbn[set_locals locals]in Fy;rewrite FLOOKUP_UPDATE in Fy.
destruct(decide _)as[<-|_];[injection Fy as<-|exact(Tu y sh' v' Ty Fy)].
rewrite Ty in Tk;destruct sh';try discriminate Tk.
match goal with E:shape_of _= ?x,S:YdKu ?x=true|-_=>rewrite E;revert S;generalize x;intros z S;destruct z;try discriminate S;reflexivity end. }
split.
- intros e v u dst val R D V.
destruct(Inv _ _ R)as[(Sq&Ku&Tu)|[Ex|(b&en&Rb&Ws)]];[|cbn in Ex;discriminate Ex|exact(proj1 Ws _ _ _ _ _ Rb D V)];cbn[slot_ok]in Sq.
destruct(YAp key e)as[off|]eqn:Fo;[|discriminate Sq].
rewrite(YaeY key e off u base Fo Ku)in D;injection D as<-.
assert(Fo':w2n(base+n2w off)%w=w2n base+off)by(pose proof(YfVC _ _ _ _ _ Sq);apply Yq;change(dimword 64)with 18446744073709551616 in*;lia).
unfold YfV7 in Sq;apply Bool.orb_true_iff in Sq as[S|S].
+unfold YdKw in S;apply Bool.orb_true_iff in S as[S|S].
*apply Bool.andb_true_iff in S as(Sv&Le);apply N.leb_le in Le.
destruct(Yd9T u v val Sv V)as(w& ->);apply YdKz;rewrite Fo';unfold ValWord;cbn[flatten length];change(N.of_nat 1)with 1;lia.
*destruct v;try discriminate S;destruct v;try discriminate S.
destruct(tab_find tab m)as[sh|]eqn:Tm;[|discriminate S].
destruct(YdKv sh)as[n|]eqn:Fw;[|discriminate S].
apply Bool.andb_true_iff in S as(L1&L2);apply N.leb_le in L1,L2.
cbn[eval]in V;pose proof(YdKy val sh n(Tu m sh val Tm V)Fw)as Ln.
apply YdKz;rewrite Fo',Ln;lia.
+destruct v;try discriminate S;destruct v;try discriminate S.
apply Bool.andb_true_iff in S as(Ex&Le);apply N.leb_le in Le.
apply existsb_exists in Ex as(h&I&Eh);apply bool_decide_spec in Eh;subst h.
destruct(Yse _ _ _ _ _ R(Gw m I))as(w&W);cbn[eval]in V;rewrite W in V;injection V as<-.
apply YdKz;rewrite Fo';unfold ValWord;cbn[flatten length];change(N.of_nat 1)with 1;lia.
- intros e v u dst R D;destruct(Inv _ _ R)as[(Sq&_)|[Ex|(b&en&Rb&Ws)]];[discriminate Sq|cbn in Ex;discriminate Ex|exact(proj2 Ws _ _ _ _ Rb D)].
Qed.
Lemma YfVE(ps extra:list(varname*shape))y sh sh':NoDup(List.map fst ps) ->List.In(y,sh)ps ->tab_find(ps++extra)y=Some sh' ->sh=sh'.
Proof.
induction ps as[|[z t]ps IH];cbn[List.In List.map app tab_find];intros Nd I T;[destruct I|].
inversion Nd as[|? ? Nz Nd'];subst.
destruct I as[E|I].
- injection E as -> ->;rewrite(proj2(bool_decide_spec _)eq_refl)in T;injection T as ->;reflexivity.
- destruct(bool_decide(z=y))eqn:Z.
+apply bool_decide_spec in Z;subst z;exfalso;apply Nz;apply(in_map fst)in I;exact I.
+exact(IH Nd' I T).
Qed.
  Definition fresh_room {F}(e:state 64 F)g args N(a:word 64):=forall body ls rt val u,entry_call e g args body ls rt ->evaluate(body,set_locals ls(dec_clock e))=(Some(panSem.Return val),u) ->exists m,val=ValWord m/\w2n m+N<=dimword 64/\(w2n a+8<=w2n m \/w2n m+N<=w2n a).
Theorem YfVF {F}(e:state 64 F)x g args r tab gw N a:code e=Yi ->YfV6 g=true ->slot_ok x tab gw N r=true ->tab_find tab x=None ->YdL0 tab e ->(forall h,List.In h gw ->YiN e h) ->fresh_room e g args N a ->YfJ(DecCall x One g args r)e a.
Proof.
intros C Fa Sl Nx Ts Gw Room.
assert(Main:forall q u,reached(DecCall x One g args r)e q u ->is_store q=true ->exists body en,reached body en q u/\YfJ body en a).
{ intros q u R Sq.
destruct(Ya3 _ _ _ _ R)as[(<- & <-)|(q1&u1&E1&R1)];[discriminate Sq|].
inversion E1;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>rename En into Ent end.
pose proof(YeI is_store YfV6 fresh_alloc_no_stores _ _ _ _ _ _ C Ent Fa)as X.
pose proof(YaR is_store YfV6 fresh_alloc_no_stores _ _ q u(C:code(set_locals ls(dec_clock e))=Yi)X R1)as Off.
rewrite Sq in Off;discriminate Off.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>rename En into Ent end.
match goal with Bv:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename Bv into Bv0 end.
destruct(Room _ _ _ _ _ Ent Bv0)as(m& -> &Fit&Out).
eexists _,_;split;[exact R1|].
apply(YfVD x tab gw N _ Sl _ m a).
+cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Bv0);exact C.
+unfold Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction].
+intros y sh v Ty Fy;unfold set_var in Fy;cbn[set_locals locals]in Fy;rewrite FLOOKUP_UPDATE in Fy.
destruct(decide _)as[<-|_];[rewrite Nx in Ty;discriminate Ty|exact(Ts y sh v Ty Fy)].
+intros h I;match type of Bv0 with evaluate(_,?st)=_=>assert(G0:YiN st h)by exact(Gw h I)end.
destruct(Yuv _ _ _ _ h G0 Bv0)as(w&W);exists w;exact W.
+exact Fit.
+exact Out. }
split.
- intros dst_e val_e u dst v R D V.
destruct(Main _ _ R eq_refl)as(body&en&R' &Ws);exact(proj1 Ws _ _ _ _ _ R' D V).
- intros dst_e val_e u dst R D.
destruct(Main _ _ R eq_refl)as(body&en&R' &Ws);exact(proj2 Ws _ _ _ _ R' D).
Qed.
Lemma scratch_room {F}(e:state 64 F)n a:code e=Yi ->YdKt e a ->fresh_room e(strlit "scratch_alloc")[panLang.Const n](w2n n)a.
Proof.
intros C(fp&sp&Fp&Sp&Ord&Out)body ls rt val u Ent Bv0.
pose proof Ent as(vs&A&L&_);cbn[extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite C,YdKq in L.
destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- _.
assert(Cn:code(set_locals(FEMPTY|++ZIP(List.map fst[(strlit "n",One)],[ValWord n]))(dec_clock e))=Yi)by exact C.
destruct(YzG n _ _ _ Cn ltac:(unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Bv0)as(p&low&Pp&Lp&Lq&Room& -> &_&_).
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord p))in Pp;change(FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord low))in Lp.
rewrite Sp in Pp;injection Pp as<-;rewrite Fp in Lp;injection Lp as<-.
specialize(Room Ord).
eexists;split;[reflexivity|].
pose proof(w2n_lt sp);change(dimword 64)with 18446744073709551616 in*;split;[lia|lia].
Qed.
  Fixpoint ones(p:prog 64):list(varname*shape):=match p with|Seq a b|If _ a b=>ones a++ones b|Dec k One _ b|DecCall k One _ _ b=>(k,One)::ones b|Dec _ _ _ b|DecCall _ _ _ _ b=>ones b|_=>[]end.
Definition YfVG(g:funname)(ps:list(varname*shape))(body:prog 64):bool:=match body with|DecCall x One g' [panLang.Const n]r=>bool_decide(g'=g) &&slot_ok x(ps++ones r)[strlit "empty_trie_root"](w2n n)r&&match tab_find(ps++ones r)x with None=>true|Some _=>false end|_=>false end.
Definition YfVH(g:funname)(o:option(list(varname*shape)*(prog 64*shape))):bool:=match o with Some(ps,(body,_))=>YfVG g ps body|None=>false end.
Definition YfVI(g f:funname):bool:=YfVH g(FLOOKUP Yi f).
Lemma YfVJ g o:YfVH g o=true ->exists ps body sh,o=Some(ps,(body,sh)) /\YfVG g ps body=true.
Proof. destruct o as[[ps[body sh]]|];cbn;intro H;[exists ps,body,sh;auto|discriminate H]. Qed.
Lemma YfVK g ps body:YfVG g ps body=true ->exists x n r,body=DecCall x One g[panLang.Const n]r/\ slot_ok x(ps++ones r)[strlit "empty_trie_root"](w2n n)r=true/\tab_find(ps++ones r)x=None.
Proof.
unfold YfVG;intro Fs.
repeat match type of Fs with context[match ?x with _=>_ end]=>is_var x;destruct x;try discriminate Fs end.
apply Bool.andb_true_iff in Fs as(Fs&Nx);apply Bool.andb_true_iff in Fs as(Gg&Sl);apply bool_decide_spec in Gg;subst g.
destruct(tab_find _ _)eqn:Nx' in Nx;[discriminate Nx|].
eexists _,_,_;split;[reflexivity|split;[exact Sl|exact Nx']].
Qed.
  Strategy expand[YfVI].
Strategy opaque[YfVH YfVG].
Lemma YfVL {F}(s:state 64 F)f args q ls rt ps body sh:code s=Yi ->FLOOKUP Yi f=Some(ps,(body,sh)) ->entry_call s f args q ls rt ->q=body/\NoDup(List.map fst ps) /\(forall y v,FLOOKUP ls y=Some v ->exists sh',List.In(y,sh')ps/\shape_of v=sh').
Proof.
intros C T Entry;pose proof Entry as(vs&_&L&_).
pose proof(YdL3 s _ vs q ls rt _ _ _ C T L)as Shp.
unfold lookup_code in L;rewrite C,T in L;destruct(_&&_)%bool eqn:B in L;[|discriminate L];injection L as Hq _ _.
apply Bool.andb_true_iff in B as(Dis&_);apply ALL_DISTINCT_NoDup_list in Dis.
split;[symmetry;exact Hq|split;[exact Dis|exact Shp]].
Time Qed.
Theorem YfVM {F}(s:state 64 F)g f args q ls rt a:code s=Yi ->YfV6 g=true ->YfVI g f=true ->entry_call s f args q ls rt ->YiN s(strlit "empty_trie_root") ->(forall n,fresh_room(set_locals ls(dec_clock s))g[panLang.Const n](w2n n)a) ->YfJ q(set_locals ls(dec_clock s))a.
Proof.
intros C Fa Fs Entry G Room.
destruct(YfVJ g _ Fs)as(ps&body&sh&T&Fm).
destruct(YfVL s f args q ls rt ps body sh C T Entry)as(-> &Dis&Shp).
clear T Entry.
destruct(YfVK g ps body Fm)as(x&n&r& -> &Sl&Nx').
apply(YfVF(set_locals ls(dec_clock s))_ _ _ _ _ _ _ a C Fa Sl Nx').
- intros y sh' v Ty Fy;destruct(Shp y v Fy)as(sh0&I&S);rewrite S;exact(YfVE _ _ _ _ _ Dis I Ty).
- intros h[<-|[]];exact G.
- apply Room.
Time Qed.
Definition YfVN:=List.map strlit["htab_new";"node_new_hashed";"node_new_leaf";"node_new_ext";"mpt_new";"acct_new";"lst_new";"node_new_branch";"msg_new";"acct_copy"].
Definition YfVO:=List.map strlit["htab_new_scratch";"lst_new_scratch"].
Definition YfVP(f:funname):bool:=existsb(fun h=>bool_decide(h=f))(YfVN++YfVO).
  End QbEz.
Module QbF0.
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
Import QhA Qdc QaQ Qef Qbe QgV QJ Qab Qow QiB QJZ QLT QLE.
Import QT QN QU Qa1 Qam Qax QkO QaA QbX QeM QdS QfQ QcL QZ Qbc. Open Scope N_scope. Local Opaque evaluate Yi. Import Qxr. Import QtK QaN. Import Qt7 Qa4 Qhw QQ Qch Qnq Qc8 Qea Qag Qcu Qaj. Import QJ Qaf QcI QEM QAH. Import QY QbI Qap Qeh Qs9 Qs1 Qvt QC9 QIy QbQ Qav QEg QJx QId QJM Qg5 QIQ Qco QAd QdS Qc0 ProtectedGlobal QEV QaA QBf Qf2 QJz QKT Qke Qaq Qwg QmR QwL Qce QnH Qqa QcS QpM Qx4 Qac QK7 LowCells QLh QLi QKU Qar QKY QCU Qj1 Qbv Qrr Qma QKu QJZ QbB.
Import Parameters.
Import QLq Qvw QL8 QbX.
Import list.
Import alist.
Open Scope N_scope.
  Import Qvq QbEz.
Open Scope N_scope.
  Definition w4(f:funname):bool:=w3 f||YfVP f.
  End QbF0.
Module Q4r.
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
Import QhA Qdc QaQ Qef Qbe QgV QJ Qab Qow QiB QJZ QLT QLE.
Import QT QN QU Qa1 Qam Qax QkO QaA QbX QeM QdS QfQ QcL QZ Qbc. Open Scope N_scope. Local Opaque evaluate Yi. Import Qxr. Import QtK QaN. Import Qt7 Qa4 Qhw QQ Qch Qnq Qc8 Qea Qag Qcu Qaj. Import QJ Qaf QcI QEM QAH. Import QY QbI Qap Qeh Qs9 Qs1 Qvt QC9 QIy QbQ Qav QEg QJx QId QJM Qg5 QIQ Qco QAd QdS Qc0 ProtectedGlobal QEV QaA QBf Qf2 QJz QKT Qke Qaq Qwg QmR QwL Qce QnH Qqa QcS QpM Qx4 Qac QK7 LowCells QLh QLi QKU Qar QKY QCU Qj1 Qbv Qrr Qma QKu QJZ QbB.
Import Parameters.
Import QLq Qvw QL8 QbX.
Import list.
Import alist.
Open Scope N_scope.
  Import QbEz.
Open Scope N_scope.
Import QbEz QEg QpM.
Open Scope N_scope.
  Definition bulk_f(f:funname):bool:=bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "memcpy").
  Definition YfVQ {F}(s:state 64 F)(f:funname)(args:list(exp 64))(rec:word 64):= (f=strlit "memzero" ->forall d n,extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord n] ->w2n d+w2n n<=w2n rec) /\ (f=strlit "memcpy" ->forall d src n,extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord src;ValWord n] ->w2n d+w2n n<=w2n rec).
Lemma YfVR f:bulk_f f=true ->f=strlit "memzero" \/f=strlit "memcpy".
Proof. unfold bulk_f;intro H;apply Bool.orb_true_iff in H as[H|H];apply bool_decide_spec in H;auto. Qed.
End Q4r.
Module QbF1.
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
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QZE QFE Qk2.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition YfVS {F}(s:state 64 F)(f:funname)(args:list(exp 64))(H:N):= (f=strlit "memzero" ->forall d n,extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord n] ->w2n d+w2n n<=H) /\ (f=strlit "memcpy" ->forall d src n,extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord src;ValWord n] ->w2n d+w2n n<=H).
Definition scratch_site {F} root(e s:state 64 F)f args:=exists y sh sz k t sp0 fp0,lreach root e(DecCall y sh(strlit "scratch_alloc")[sz]k)t/\ FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord sp0) /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp0) /\ (w2n fp0<=w2n sp0 ->YfVS s f args(w2n sp0)) /\ FLOOKUP(globals s)(strlit "cur_cont")=FLOOKUP(globals t)(strlit "cur_cont") /\FLOOKUP(globals s)(strlit "ev")=FLOOKUP(globals t)(strlit "ev").
    End QbF1.
Module QbF2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import QZ.
Import QcS RunInvCont.
Import Qq3 SiteEm Qw0 QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 CoreSites3 Qbe SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QaeQ Qpy.
Import alignment.
Import lemmas.
Import list.
Import alist.
    Lemma copy_entry {F}(e:state 64 F)(ev rec:word 64):pcore ev rec e ->YeK(w2n rec)(globals e) ->w2n rec+104<=w2n ev ->exists mem cur cap fp sp sp0,FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) /\Yl e ev 16=panSem.Word sp0/\ Yl e ev 24=panSem.Word mem/\Yl e ev 32=panSem.Word cur/\Yl e ev 40=panSem.Word cap/\w2n cur mod 32=0/\ FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp) /\ w2n mem+w2n cap<=w2n fp/\w2n fp<=w2n sp/\w2n cur<=w2n cap/\w2n sp+64<=w2n ev.
Proof.
intros(Ev& ((mem&len&cap&fp&C24&C32&C40&Fp&L1&L2&L3) &_&_&_) & (base&sp0&scap&fp2&C8&C16&_)) (fp' &sp&Fp' &Sp&O1&O2)B.
rewrite Fp in Fp';injection Fp' as<-.
exists mem,len,cap,fp,sp,sp0;repeat split;first[assumption|lia].
Qed.
  End QbF2.
Module QFr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ Qaq.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QZE QQ QFE Qk2 Qe0.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition wkeep {F}(ev:word 64)(s z:state 64 F):= (forall i,(i=16 \/i=24 \/i=32 \/i=40 \/i=64) ->memory z(ev+n2w i)%w=memory s(ev+n2w i)%w) /\ (forall k,(k=strlit "ev" \/k=strlit "frame_mem_ptr" \/k=strlit "scratch_ptr") ->FLOOKUP(globals z)k=FLOOKUP(globals s)k).
Definition xkeep {F} root(e:state 64 F)(ev:word 64):=forall q0 s0 f0 a0 b0 ls0 rt0 v0 z0,lreach root e q0 s0 ->YJ q0 f0 a0 -> (f0=strlit "to_address_masked" \/f0=strlit "warm_after_charge" \/f0=strlit "ext_code_of") ->entry_call s0 f0 a0 b0 ls0 rt0 ->evaluate(b0,set_locals ls0(dec_clock s0))=(Some(panSem.Return v0),z0) ->wkeep ev s0 z0.
Lemma tdec {F} root(e:state 64 F)k sh f args tl s q u:lreach root e(DecCall k sh f args tl)s ->lreach(DecCall k sh f args tl)s q u -> (q=DecCall k sh f args tl/\u=s) \/exists body ls rt val z,entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\shape_of val=sh/\ lreach root e tl(set_var k val(set_locals(locals s)z)) /\lreach tl(set_var k val(set_locals(locals s)z))q u.
Proof.
intros P R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
pose proof(lrs _ _ _ _ _ _ P L)as P'.
inversion L;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|split;eassumption]]].
Qed.
Lemma tseq {F} root(e:state 64 F)a b s q u:lreach root e(Seq a b)s ->lreach(Seq a b)s q u -> (q=Seq a b/\u=s) \/lreach a s q u \/exists w,evaluate(a,s)=(None,w) /\lreach root e b w/\lreach b w q u.
Proof.
intros P R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
pose proof(lrs _ _ _ _ _ _ P L)as P'.
inversion L;subst;[left;exact R'|right;eexists;split;[eassumption|split;eassumption]].
Qed.
Lemma tif {F} root(e:state 64 F)g a b s q u:lreach root e(If g a b)s ->lreach(If g a b)s q u -> (q=If g a b/\u=s) \/exists w,eval s g=Some(ValWord w) /\lreach root e(if negb(bool_decide(w=n2w 0))then a else b)s/\ lreach(if negb(bool_decide(w=n2w 0))then a else b)s q u.
Proof.
intros P R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
pose proof(lrs _ _ _ _ _ _ P L)as P'.
inversion L;subst;eexists;split;[eassumption|split;eassumption].
Qed.
Lemma W_writer {F} ev mem cur cap g(s:state 64 F)b ls k v z:Wst ev mem cur cap g s ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->wkeep ev s z ->Wst ev mem cur cap(globals z)(set_var k v(set_locals(locals s)z)) /\ Yl(set_var k v(set_locals(locals s)z))ev 16=Yl s ev 16/\Yl(set_var k v(set_locals(locals s)z))ev 64=Yl s ev 64/\ (forall kk,(kk=strlit "ev" \/kk=strlit "frame_mem_ptr" \/kk=strlit "scratch_ptr") ->FLOOKUP(globals z)kk=FLOOKUP g kk).
Proof.
intros(C&M&G&C24&C32&C40)E(Kc&Kg).
unfold Yl in*;cbn[memory set_var set_locals].
split;[|split;[apply Kc;lia|split;[apply Kc;lia|intros kk Hk;rewrite<-G;exact(Kg kk Hk)]]].
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E);exact C|].
split;[exact(YI _ _ _ _ E(M:mapped(set_locals ls(dec_clock s))))|].
split;[reflexivity|].
unfold Yl;cbn[memory set_var set_locals];rewrite !Kc by lia;repeat split;assumption.
Qed.
Lemma W_stmt {F} ev mem cur cap g(s:state 64 F)b ls v z:Wst ev mem cur cap g s ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->wkeep ev s z ->Wst ev mem cur cap(globals z)(set_locals(locals s)z) /\Yl(set_locals(locals s)z)ev 64=Yl s ev 64/\ (forall kk,(kk=strlit "ev" \/kk=strlit "frame_mem_ptr" \/kk=strlit "scratch_ptr") ->FLOOKUP(globals z)kk=FLOOKUP g kk).
Proof.
intros(C&M&G&C24&C32&C40)E(Kc&Kg).
unfold Yl in*;cbn[memory set_locals].
split;[|split;[apply Kc;lia|intros kk Hk;rewrite<-G;exact(Kg kk Hk)]].
split;[cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ E);exact C|].
split;[exact(YI _ _ _ _ E(M:mapped(set_locals ls(dec_clock s))))|].
split;[reflexivity|].
unfold Yl;cbn[memory set_locals];rewrite !Kc by lia;repeat split;assumption.
Qed.
End QFr.
Module QF4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaQ QsR Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qad Qax SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ QsR Qqf Qbe Qq3 CoreSites3 Qa1 QaB QeS QoD Qc0 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QbEr QZE QFE Qk2 Qf9.
Import QFt QIS QbEt LinRel Qy9 QEO LinDom.
Open Scope N_scope.
Import QbEu QbEv QbEw Qy9 QRl Qsq Qgh QaB Qad Qe0 QeS QFr QoD Qc0 QeM Qax.
  Lemma YfVT {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_u256_to_be_min,s)=(Some(panSem.Return ret),t) ->exists n,ret=ValWord n/\w2n n<=32.
Proof.
intros C E;unfold Yh in E;cbn[guestFn_u256_to_be_min body]in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&lv&mid&last&Args&Look&Call&Run&_).
assert(Fn:FLOOKUP Yi(strlit "u256_byte_length")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_byte_length,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YbEc(set_locals _(dec_clock s))_ lv C Call)as(n& -> &Le).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v0&z0&V0&Tail&_).
lazymatch type of Tail with evaluate(Seq ?lp _,?st)=_=>destruct(YNu _ _ _ _ _ Tail)as[Early|(u&Loop&Ret)]; [exfalso;exact(no_return_sound(lp,st)ltac:(vm_compute;reflexivity)_ _ Early ret eq_refl)|];pose proof(YeO(strlit "len")(lp,st)ltac:(vm_compute;reflexivity)None u Loop(or_introl eq_refl))as K end.
apply Yvs in Ret;cbn[eval]in Ret;rewrite K in Ret;cbn[snd]in Ret.
rewrite YuO in Ret by discriminate;rewrite Ypo in Ret;injection Ret as<-.
exists n;split;[reflexivity|exact Le].
Qed.
Lemma YfVU {F}(s t:state 64 F)(d hp:word 64)ret:code s=Yi ->Ya s(strlit "dst")d ->w2n d+56<=dimword 64 ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_rlp_put_u256,s)=(Some(panSem.Return ret),t) ->exists w,ret=ValWord w/\w2n w<=33.
Proof.
intros C D Fit Hp Hl E;unfold Yh in E;cbn[guestFn_rlp_put_u256 body]in E.
change(w2n Yy)with 2952790016 in Hl.
  destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs1&pc1&ls1&sh1&mk&z1&u1&Args1&Look1&B1&E1&_).
cbn[extra.OPT_MMAP]in Args1;injection Args1 as<-.
assert(Fm:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C,Fm in Look1;destruct(_&&_)%bool in Look1;[injection Look1 as<- <- <-|discriminate Look1].
unfold Yh in B1;cbn[guestFn_heap_mark body]in B1.
lazymatch type of B1 with evaluate(_,?st)=_=>assert(V1:eval st(Var Global(strlit "heap_ptr"))=Some(ValWord hp))by(cbn[eval];exact Hp)end.
destruct(YmR _ _ _ _ _ V1 B1)as(-> & ->).
set(s1:=set_var(strlit "mark")_ _)in E1.
assert(C1:code s1=Yi)by exact C.
  destruct(Ybd _ _ _ _ _ _ _ _ E1)as(vs2&pc2&ls2&sh2&tv&z2&u2&Args2&Look2&B2&E2&_).
cbn[extra.OPT_MMAP eval]in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite C1,Yey in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of B2 with evaluate(_,?st)=_=>destruct(Yd8 st z2(n2w 32)tv C1 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)B2)as(p0&Hp0&_&_& -> &_&_)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p0))in Hp0;rewrite Hp in Hp0;injection Hp0 as<-.
set(s2:=set_var(strlit "tmp")_ _)in E2.
assert(C2:code s2=Yi)by(unfold s2;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ B2);exact C1).
  destruct(Ybd _ _ _ _ _ _ _ _ E2)as(vs3&pc3&ls3&sh3&nv&z3&u3&Args3&Look3&B3&E3&_).
assert(Lt2:FLOOKUP(locals s2)(strlit "tmp")=Some(ValWord hp))by(unfold s2;exact(Yrf _ _ _ _)).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Lt2 in Args3.
destruct(FLOOKUP(locals s2)(strlit "v"))as[vv|]in Args3;[|discriminate Args3];injection Args3 as<-.
assert(Ftb:FLOOKUP Yi(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look3;rewrite C2,Ftb in Look3;destruct(_&&_)%bool in Look3;[injection Look3 as<- <- <-|discriminate Look3].
lazymatch type of B3 with evaluate(_,?st)=_=>destruct(YbEj st z3 hp nv C2 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(change(dimword 64)with 18446744073709551616;lia)B3)as(len& -> &Len&_&_)end.
set(s3:=set_var(strlit "n")_ _)in E3.
assert(C3:code s3=Yi)by(unfold s3;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ B3);exact C2).
  destruct(Ybd _ _ _ _ _ _ _ _ E3)as(vs4&pc4&ls4&sh4&wv&z4&u4&Args4&Look4&B4&E4&_).
assert(Ld3:FLOOKUP(locals s3)(strlit "dst")=Some(ValWord d))by(unfold s3,s2,s1;rewrite !YkJ by discriminate;exact D).
assert(Lt3:FLOOKUP(locals s3)(strlit "tmp")=Some(ValWord hp))by(unfold s3;rewrite YkJ by discriminate;exact Lt2).
assert(Ln3:FLOOKUP(locals s3)(strlit "n")=Some(ValWord len))by(unfold s3;exact(Yrf _ _ _ _)).
cbn[extra.OPT_MMAP eval]in Args4;rewrite Ld3,Lt3,Ln3 in Args4;injection Args4 as<-.
assert(Frb:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look4;rewrite C3,Frb in Look4;destruct(_&&_)%bool in Look4;[injection Look4 as<- <- <-|discriminate Look4].
lazymatch type of B4 with evaluate(_,?st)=_=>destruct(YbEs st z4 d len wv C3 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(lia)Fit B4)as(k&Kb& -> &_&_)end.
  set(s4:=set_var(strlit "w")_ _)in E4.
pose proof(fun H=>QaB.YaG _ _ _ _ _ H E4)as RS;destruct(RS eq_refl)as(u5&Rel&Ret).
destruct(call_none _ _ _ _ Rel)as(b5&ls5&rt5&v5&z5&En5&Eb5& ->).
apply Yvs in Ret;change(FLOOKUP(locals s4)(strlit "w")=Some ret)in Ret.
unfold s4 in Ret;rewrite Yrf in Ret;injection Ret as<-.
exists(n2w k);split;[reflexivity|rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]].
Qed.
Definition PH {F}(prel:funname->list(nat*plin))(s:state 64 F)f args:=forall vs,extra.OPT_MMAP(eval s)args=Some vs ->forall jp,In jp(prel f) ->YWa scratchStart jp vs.
Theorem YfVV {F}(e:state 64 F)rets prel se env b q s f args:chkRn(fun _=>true)(fun _=>[([],[])])(fun _=>false)[]rets prel(fun _=>[])(fun _=>[])se env([],[])[] []b=true ->code e=Yi ->okH scratchStart env e ->sok se e -> (forall y sh a tl(u:state 64 F),lreach b e(DecCall y sh(strlit "alloc")a tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) -> (forall(u:state 64 F)g a body ls rt val z ie lo hi,code u=Yi ->iok ie u ->rets g a ie=Some(lo,hi) ->entry_call u g a body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return val),z) ->exists w,val=ValWord w/\lo<=w2n w<=hi) ->lreach b e q s ->YJ q f args ->PH prel s f args.
Proof.
intros Ck Ce Oh Os HA HR R Here vs Av.
pose proof QbEr.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall p(u:state 64 F),lreach b e p u ->okG scratchStart[]u)by(intros p u _ g c p0[]).
assert(HRR:forall(u:state 64 F)g a vs body ls rt val z,code u=Yi ->extra.OPT_MMAP(eval u)a=Some vs ->entry_call u g a body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return val),z) ->forall pb,In pb((fun _=>[]:list(plin*Z))g) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z)by(intros u g a vs0 body ls rt val z _ _ _ _ pb[]).
destruct(chkRn_sound(fun _=>true)(fun _=>[([],[])])(fun _=>false)[]rets prel(fun _=>[])(fun _=>[])scratchStart b e Ce Hd(N.le_refl _)HA HG HR HRR se env([],[]) [] []q s Ck Oh(okR_nil _ e)(okIx_nil _)(YePM _)Os R)as(se' &env' &lr&ix&ie&A&O&OR&Oi&Ii&So).
pose proof(cokRn_of(fun _=>true)(fun _=>[([],[])])(fun _=>false)[]rets prel(fun _=>[])(fun _=>[])se' env' lr ix ie q f args A Here)as Cok.
assert(Og:okG scratchStart[]s)by(intros g c p0[]).
exact(proj1(cokR_req(fun _=>true)(fun _=>[([],[])])(fun _=>false)[]rets prel(fun _=>[])scratchStart _ _ _ _ _ _ _ _ Hd O OR Oi Ii Og Cok Av)).
Qed.
Lemma YfVW H k(c:N)vs(p:word 64):YWa H(k,(Z.of_N c,[]))vs ->nth_error vs k=Some(ValWord p) ->w2n p+c<=H.
Proof.
intros Ph Np;destruct(Ph p Np)as(pv&Pv&B);unfold pval in Pv;cbn[fst snd pvt option_map]in Pv.
pose proof(f_equal(fun o=>match o with Some z=>z|None=>0%Z end)Pv)as Pq;cbv beta iota in Pq;subst pv;lia.
Qed.
Lemma ph_lin H k(c:N)i vs(p n:word 64):YWa H(k,(Z.of_N c,[(i,1%Z)]))vs ->nth_error vs k=Some(ValWord p) ->nth_error vs i=Some(ValWord n) ->w2n p+c+w2n n<=H.
Proof.
intros Ph Np Nn;destruct(Ph p Np)as(pv&Pv&B);unfold pval in Pv;cbn[fst snd pvt]in Pv;rewrite Nn in Pv;cbn[ValWord option_map]in Pv.
pose proof(f_equal(fun o=>match o with Some z=>z|None=>0%Z end)Pv)as Pq;cbv beta iota in Pq;subst pv;lia.
Qed.
Definition YfVX {F}(s:state 64 F)(f:funname)(args:list(exp 64)):=f=strlit "rlp_put_u256" ->forall d v,extra.OPT_MMAP(eval s)args=Some[ValWord d;v] ->w2n d+41<=scratchStart.
Definition rlp_only {F}(s:state 64 F)(f:funname)(args:list(exp 64)):=f=strlit "rlp_encode_bytes" ->forall d src n,extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord src;ValWord n] ->w2n d+9+w2n n<=scratchStart.
Lemma YfVY {F} prel(s:state 64 F)f args:prel(strlit "memzero")=[(0%nat,(0%Z,[(1%nat,1%Z)]))] ->prel(strlit "memcpy")=[(0%nat,(0%Z,[(2%nat,1%Z)]))] ->PH prel s f args ->YfUp s f args.
Proof.
intros Pz Pc Ph;split.
- intros ->d n Av;pose proof(Ph _ Av)as Q;rewrite Pz in Q;pose proof(ph_lin _ 0%nat 0 1%nat _ d n(Q _(or_introl eq_refl))eq_refl eq_refl);lia.
- intros ->d src n Av;pose proof(Ph _ Av)as Q;rewrite Pc in Q;pose proof(ph_lin _ 0%nat 0 2%nat _ d n(Q _(or_introl eq_refl))eq_refl eq_refl);lia.
Qed.
Lemma ph_kb {F} prel(s:state 64 F)f args:prel(strlit "keccak256")=[(2%nat,(32%Z,[]))] ->prel(strlit "buffer_read")=[(4%nat,(0%Z,[(3%nat,1%Z)]))] ->PH prel s f args -> (f=strlit "keccak256" ->forall a n o,extra.OPT_MMAP(eval s)args=Some[ValWord a;ValWord n;ValWord o] ->w2n o+32<=scratchStart) /\ (f=strlit "buffer_read" ->forall b l off sz o,extra.OPT_MMAP(eval s)args=Some[ValWord b;ValWord l;ValWord off;ValWord sz;ValWord o] ->w2n o+w2n sz<=scratchStart).
Proof.
intros Pk Pb Ph;split.
- intros ->a n o Av;pose proof(Ph _ Av)as Q;rewrite Pk in Q;exact(YfVW _ 2%nat 32 _ o(Q _(or_introl eq_refl))eq_refl).
- intros ->b l off sz o Av;pose proof(Ph _ Av)as Q;rewrite Pb in Q;pose proof(ph_lin _ 4%nat 0 3%nat _ o sz(Q _(or_introl eq_refl))eq_refl eq_refl);lia.
Qed.
Lemma ph_put {F} prel(s:state 64 F)f args:prel(strlit "rlp_put_u256")=[(0%nat,(41%Z,[]))] ->PH prel s f args ->YfVX s f args.
Proof. intros Pp Ph ->d v Av;pose proof(Ph _ Av)as Q;rewrite Pp in Q;exact(YfVW _ 0%nat 41 _ d(Q _(or_introl eq_refl))eq_refl). Qed.
Definition prelP(f:funname):list(nat*plin):=if bool_decide(f=strlit "rlp_put_u256")then[(0%nat,(41%Z,[]))]else prelA f.
Definition prelPE(f:funname):list(nat*plin):=if bool_decide(f=strlit "rlp_encode_bytes")then[]else prelP f.
Definition retsP(g:funname)(a:list(exp 64))(ie:ienv):option(N*N):=if bool_decide(g=strlit "u256_to_be_min")then Some(0,32)else None.
Local Example prelP_eq:prelP(strlit "memzero")=[(0%nat,(0%Z,[(1%nat,1%Z)]))] /\prelP(strlit "memcpy")=[(0%nat,(0%Z,[(2%nat,1%Z)]))] /\ prelP(strlit "keccak256")=[(2%nat,(32%Z,[]))] /\prelP(strlit "buffer_read")=[(4%nat,(0%Z,[(3%nat,1%Z)]))] /\ prelP(strlit "rlp_encode_bytes")=[(0%nat,(9%Z,[(2%nat,1%Z)]))] /\prelP(strlit "rlp_put_u256")=[(0%nat,(41%Z,[]))] /\ prelPE(strlit "memzero")=[(0%nat,(0%Z,[(1%nat,1%Z)]))] /\prelPE(strlit "memcpy")=[(0%nat,(0%Z,[(2%nat,1%Z)]))] /\ prelPE(strlit "keccak256")=[(2%nat,(32%Z,[]))] /\prelPE(strlit "buffer_read")=[(4%nat,(0%Z,[(3%nat,1%Z)]))] /\ prelPE(strlit "rlp_put_u256")=[(0%nat,(41%Z,[]))].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma retsP_sound {F}(u:state 64 F)g a body ls rt val z ie lo hi:code u=Yi ->iok ie u ->retsP g a ie=Some(lo,hi) ->entry_call u g a body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return val),z) ->exists w,val=ValWord w/\lo<=w2n w<=hi.
Proof.
intros Cu _ Q(vs&_&L&_)Run;unfold retsP in Q;destruct(bool_decide(g=strlit "u256_to_be_min"))eqn:D;[|discriminate Q].
apply bool_decide_spec in D;subst g;injection Q as<- <-.
assert(Ftb:FLOOKUP Yi(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,Ftb in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
destruct(YfVT(set_locals _(dec_clock u))z val Cu Run)as(n& -> &Le);exists n;split;[reflexivity|lia].
Qed.
Definition chkP(prel:funname->list(nat*plin))(se:senv)(env:renv)(b:prog 64):bool:=chkRn(fun _=>true)(fun _=>[([],[])])(fun _=>false)[]retsP prel(fun _=>[])(fun _=>[])se env([],[])[] []b.
Local Example put_ok:chkP prelP[(strlit "dst",One)][(strlit "dst",41)](bodyof(strlit "rlp_put_u256"))=true.
Proof. vm_compute;reflexivity. Qed.
Local Example ra_ok:chkP prelPE[] [](bodyof(strlit "recover_authority"))=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma tdecl {F} root(e:state 64 F)x sh ex p s q u:lreach root e(Dec x sh ex p)s ->lreach(Dec x sh ex p)s q u -> (q=Dec x sh ex p/\u=s) \/exists v,eval s ex=Some v/\lreach root e p(set_var x v s) /\lreach p(set_var x v s)q u.
Proof.
intros P R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
pose proof(lrs _ _ _ _ _ _ P L)as P'.
inversion L;subst;eexists;split;[eassumption|split;eassumption].
Qed.
Lemma tguard {F} root(e:state 64 F)g e0 rest s q u:lreach root e(Seq(If g(panLang.Return e0)panLang.Skip)rest)s ->lreach(Seq(If g(panLang.Return e0)panLang.Skip)rest)s q u -> (forall f a,~YJ q f a) \/exists w,evaluate(If g(panLang.Return e0)panLang.Skip,s)=(None,w) /\lreach root e rest w/\lreach rest w q u.
Proof.
intros P R;destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(w&E&P' &R')]];[left;intros f a H;exact H| |right;exists w;auto].
left;destruct(YdNE _ _ _ _ _ _ Rl)as[(-> &_)|(gw&_&Rb)];[intros f a H;exact H|].
destruct(negb(bool_decide(gw=n2w 0)));apply YJf in Rb;try(subst q;intros f a H;exact H);apply YdNH;exact Logic.I.
Qed.
Ltac adv P R Here:=let P':=fresh "P" in let R':=fresh "R" in lazymatch type of R with|lreach(DecCall _ _ _ _ _)_ _ _=>destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> &_)|(?b& ?ls& ?rt& ?v& ?z& ?En& ?Ev& ?Sh&P' &R')]; [notsite Here|];clear P R;rename P' into P;rename R' into R|lreach(Dec _ _ _ _)_ _ _=>destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(-> &_)|(?v& ?Ev&P' &R')]; [notsite Here|];clear P R;rename P' into P;rename R' into R|lreach(Seq(If _(panLang.Return _)panLang.Skip)_)_ _ _=>destruct(tguard _ _ _ _ _ _ _ _ P R)as[No|(?w& ?Ew&P' &R')]; [exfalso;exact(No _ _ Here)|];clear P R;rename P' into P;rename R' into R end.
  Theorem YfVZ {F}(e u:state 64 F)q args:code e=Yi -> (forall y sh a tl(x:state 64 F),lreach(Yh guestFn_recover_authority)e(DecCall y sh(strlit "alloc")a tl)x ->exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->lreach(Yh guestFn_recover_authority)e q u ->YJ q(strlit "rlp_encode_bytes")args ->rlp_only u(strlit "rlp_encode_bytes")args/\ exists buf p off,Ya u(strlit "buf")buf/\Ya u(strlit "p")p/\ w2n buf+128<=scratchStart/\w2n p=w2n buf+10+off/\off<=33.
Proof.
intros Ce HA R Here.
pose proof(SiteTracker.lr0(Yh guestFn_recover_authority)e)as P.
unfold Yh in R;cbn[guestFn_recover_authority body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_recover_authority)e bd e)in P end.
do 11 adv P R Here.
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> &_)|(b12&ls12&rt12&v12&z12&En12&E12&Sh12&P12&R12)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?st=>set(s11:=st)in*end.
destruct(HA _ _ _ _ _ P)as(hp&Hp&Hle).
assert(C11:code s11=Yi)by exact(Ydb _ _ _ _ Ce P).
destruct(Yo1 s11 _ _ b12 ls12 rt12 _ _ _[ValWord(n2w 128)]C11 Yey En12 eq_refl)as(-> & ->).
lazymatch type of E12 with evaluate(_,?st)=_=>destruct(Yd8 st z12(n2w 128)v12 C11 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)E12)as(p0&Hp0&Room&Lim& -> &_&Glob)end.
change(FLOOKUP(globals s11)(strlit "heap_ptr")=Some(ValWord p0))in Hp0;rewrite Hp in Hp0;injection Hp0 as<-.
change(w2n Yy)with 2952790016 in Room,Lim;change scratchStart with 2952790016 in Hle.
specialize(Room ltac:(lia));change(w2n(n2w 128:word 64))with 128 in Room.
set(q0:=Yac hp(n2w 128))in Room,Lim,Glob.
set(s12:=set_var(strlit "buf")_ _)in P12,R12.
  destruct(tdecl _ _ _ _ _ _ _ _ _ P12 R12)as[(-> &_)|(vp&Evp&P13&R13)];[notsite Here|].
destruct(YKX _ _ _ _ Evp)as(aa&bb&La&Lb& ->).
cbn[eval]in La;unfold s12 in La;rewrite Yrf in La;injection La as<-;cbn[eval]in Lb;injection Lb as<-.
set(s13:=set_var(strlit "p")_ _)in P13,R13.
assert(C13:code s13=Yi)by exact(Ydb _ _ _ _ Ce P13).
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P13 R13)as[(-> &_)|(b14&ls14&rt14&v14&z14&En14&E14&Sh14&P14&R14)];[notsite Here|].
pose proof En14 as(vs14&Av14&_&_).
pose proof Av14 as Av14o;cbn[extra.OPT_MMAP]in Av14.
assert(Lp13:eval s13(Var Local(strlit "p"))=Some(ValWord(hp+n2w 10)%w))by(unfold s13;cbn[eval];apply Ypo).
rewrite Lp13 in Av14;destruct(eval s13 _)as[lv|]in Av14;[|discriminate Av14];injection Av14 as<-.
assert(Fput:FLOOKUP Yi(strlit "rlp_put_u256")=Some([(strlit "dst",One);(strlit "v",Comb[One;One;One;One])],(Yh guestFn_rlp_put_u256,One)))by(vm_compute;reflexivity).
destruct(Yo1 s13 _ _ b14 ls14 rt14 _ _ _ _ C13 Fput En14 Av14o)as(-> & ->).
assert(Lw10:w2n(hp+n2w 10)%w=w2n hp+10)by(rewrite wadd;[reflexivity|change(dimword 64)with 18446744073709551616;change(w2n(n2w 10:word 64))with 10;lia]).
lazymatch type of E14 with evaluate(_,?st)=_=>destruct(YfVU st z14(hp+n2w 10)%w q0 v14 C13 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(rewrite Lw10;change(dimword 64)with 18446744073709551616;lia)ltac:(change(FLOOKUP(globals z12)(strlit "heap_ptr")=Some(ValWord q0));rewrite Glob,FLOOKUP_UPDATE;reflexivity)ltac:(change(w2n Yy)with 2952790016;lia)E14)as(wv& -> &Lwv)end.
set(s14:=set_var(strlit "w")_ _)in P14,R14.
  destruct(tseq _ _ _ _ _ _ _ P14 R14)as[(-> &_)|[Rl|(w15&E15&P15&R15)]];[notsite Here| |].
{ apply YJf in Rl;[subst q;notsite Here|intros rr ww LL;inversion LL]. }
destruct(YF2 _ _ _ _ E15)as(vq&Evq& ->).
destruct(YKX _ _ _ _ Evq)as(pa&wa&Lpa&Lwa& ->).
assert(Lp14:eval s14(Var Local(strlit "p"))=Some(ValWord(hp+n2w 10)%w))by(unfold s14;cbn[eval];rewrite YkJ by discriminate;exact Lp13).
rewrite Lp14 in Lpa;injection Lpa as<-.
cbn[eval]in Lwa;unfold s14 in Lwa;rewrite Yrf in Lwa;injection Lwa as<-.
  destruct(tseq _ _ _ _ _ _ _ P15 R15)as[(-> &_)|[Rl|(w16&_&_&Rr)]];[notsite Here| |].
2:{ pose proof(Ygi _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact(False_ind _ I). }
apply YGb in Rl;destruct Rl as(-> & ->).
cbn[YJ]in Here;destruct Here as[_<-].
assert(Lw:w2n(hp+n2w 10+wv)%w=w2n hp+10+w2n wv)by(rewrite wadd,Lw10;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
split.
- intros _ d src n Av;destruct(mmap3 _ _ _ _ _ _ _ Av)as(Ed&_&Enn).
cbn[eval]in Ed;rewrite Ypo in Ed;injection Ed as<-.
cbn[eval]in Enn;injection Enn as<-.
rewrite Lw;change scratchStart with 2952790016;change(w2n(n2w 20:word 64))with 20;lia.
- exists hp,(hp+n2w 10+wv)%w,(w2n wv).
split.
+unfold Ya;rewrite YuO by discriminate;unfold s14;rewrite YkJ by discriminate.
unfold s13;rewrite YuO by discriminate;unfold s12;apply Yrf.
+split;[unfold Ya;apply Ypo|]. change scratchStart with 2952790016;repeat split;lia.
Qed.
Theorem YfVa {F}(e u:state 64 F)q args:code e=Yi -> (forall y sh a tl(x:state 64 F),lreach(Yh guestFn_recover_authority)e(DecCall y sh(strlit "alloc")a tl)x ->exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->lreach(Yh guestFn_recover_authority)e q u ->YJ q(strlit "rlp_encode_bytes")args ->rlp_only u(strlit "rlp_encode_bytes")args.
Proof.
intros C A L H;exact(proj1(YfVZ e u q args C A L H)).
Qed.
Definition YNm:=Yh guestFn_recover_authority.
Lemma YfVb:bodyof(strlit "recover_authority")=YNm.
Proof. vm_compute;reflexivity. Qed.
  Theorem YfVc {F}(e:state 64 F)q s f args:code e=Yi -> (forall y sh a tl(u:state 64 F),lreach YNm e(DecCall y sh(strlit "alloc")a tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->lreach YNm e q s ->YJ q f args ->YfUp s f args/\f5_req s f args/\YfVX s f args.
Proof.
intros Ce HA R Here.
assert(Ph:PH prelPE s f args).
{ rewrite<-YfVb in HA,R.
apply(YfVV e retsP prelPE[] []_ q s f args ra_ok Ce);[intros x c p[]|intros x sh G;discriminate G|exact HA|exact(retsP_sound(F:=F))|exact R|exact Here]. }
destruct prelP_eq as(_&_&_&_&_&_&Pz&Pc&Pk&Pb&Pp).
split;[exact(YfVY _ _ _ _ Pz Pc Ph)|split;[|exact(ph_put _ _ _ _ Pp Ph)]].
destruct(ph_kb _ _ _ _ Pk Pb Ph)as(K&B);split;[exact K|split;[exact B|]].
intros ->;exact(YfVa e s q args Ce HA R Here eq_refl).
Qed.
End QF4.
Module QbF3.
Import QF4.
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
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
    Lemma YfVd {F}(s:state 64 F)args b ls rt:code s=Yi ->entry_call s(strlit "set_retdata")args b ls rt ->exists p n,extra.OPT_MMAP(eval s)args=Some[ValWord p;ValWord n] /\b=Yh guestFn_set_retdata/\ FLOOKUP ls(strlit "n")=Some(ValWord n).
Proof. apply Qaru.Ye2v. Qed.
  End QbF3.
Module QbF4.
Import Base.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QJ.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfVe(r:option(result 64)):Prop:=r=Some Error \/r=Some TimeOut.
End QbF4.
Module QbF5.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QJ QbF4 QT Qvf.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfVf(returns:bool)(r:option(result 64)) :=YfVe r \/if returns then exists v,r=Some(panSem.Return v)else r=None.
Lemma YfVg {F} g p:store_body p=true ->forall s:state 64 F,YfVf false(fst(evaluate(While g p,s))).
Proof.
intros Stores s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->.
rewrite evaluate_eqn;cbn[evaluate_body];unfold YfVf,YfVe.
destruct(eval s g)as[[[w]| |]|];try solve[cbn;auto].
destruct(negb _);[|now right].
destruct(clock s=?0)eqn:Tick;[now left;right|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate.
pose proof(Ya3e p(dec_clock s)Stores)as Cases.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:E.
- destruct r;try contradiction;now left;left.
- pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock u<=clock s-1)in Bound.
exact(IH(clock u)ltac:(lia)u eq_refl).
Qed.
Lemma YfVh {F} p q k: (forall s:state 64 F,YfVf false(fst(evaluate(p,s)))) -> (forall s:state 64 F,YfVf k(fst(evaluate(q,s)))) ->forall s:state 64 F,YfVf k(fst(evaluate(Seq p q,s))).
Proof.
intros P Q s;specialize(P s);rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(p,s))as[r u];change(YfVf false r)in P.
destruct P as[[->| ->]| ->];[now left;left|now left;right|apply Q].
Qed.
Lemma YfVi {F}(s:state 64 F):YfVf true(fst(evaluate(Yh guestFn_memcpy,s))).
Proof.
change(Yh guestFn_memcpy)with(Y8L(strlit "i")(strlit "n")YDv).
unfold Y8L;rewrite evaluate_eqn;cbn[evaluate_body eval].
destruct(bool_decide _);[|now left;left].
match goal with|- context[evaluate(Seq ?a ?b,?u)] =>enough(H:YfVf true(fst(evaluate(Seq a b,u))))by(destruct(evaluate(Seq a b,u));exact H)end.
apply YfVh.
- intros st;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval st _)as[[[w]| |]|];try solve[now left;left].
destruct(negb _);[apply YfVh;apply YfVg;reflexivity|].
rewrite evaluate_eqn;now right.
- unfold scan_suffix;apply YfVh;[apply YfVg;reflexivity|].
apply YfVh;[apply YfVg;reflexivity|].
intros st;rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval st _); [destruct(_<=? _);[right;eexists;reflexivity|now left;left]|now left;left].
Qed.
End QbF5.
Module QbF6.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import finite_map.
Import extra.
Import Ast.
Import Parameters.
Import QJ QT QN QaY QQ QaA QaDI QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YfVj {F}(s t:state 64 F)dst_exp src_exp len_exp len:mapped s ->eval s len_exp=Some(ValWord len) ->evaluate(discard "memcpy"[dst_exp;src_exp;len_exp],s)=(None,t) ->w2n len<=heapEnd+31.
Proof.
intros M N E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Call&_&_).
change(extra.OPT_MMAP(eval s)[dst_exp;src_exp;len_exp]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite N in Args.
destruct(eval s dst_exp)as[av|]in Args;try discriminate Args;destruct(eval s src_exp)as[src|]in Args;try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by exact(proj2 scan_code_lookup).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Valid;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of av=One)by(inversion Shape;subst;cbn in*;auto).
destruct av as[[dst]| |];try discriminate Sh.
lazymatch type of Call with evaluate(_,?en)=_=>apply(YbiC en z dst len rv M);[| |exact Call]end;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QbF6.
Module QbF7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QJ QaW SiteTracker QT QN QpM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma selected_lexical_site {F} root(start s:state 64 F)q select:lreach root start q s ->select q=true ->List.In q(collect_sites select root).
Proof.
intros At Mark.
assert(Found:forall p,List.In p(collect_sites select q) ->List.In p(collect_sites select root)).
{ clear Mark;induction At as[|a x b y Prefix IH Edge];[auto|].
intros p InSite;apply IH;destruct Edge;try exact InSite;cbn[collect_sites];try solve[apply in_or_app;right;assumption].
all:try solve[apply in_or_app;right;apply in_or_app;auto].
all:destruct(negb _)in InSite;apply in_or_app;right;apply in_or_app;auto. }
apply Found;destruct q;cbn[collect_sites];apply in_or_app;left;rewrite Mark;left;reflexivity.
Qed.
End QbF7.
Module QbF8.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ Qaq SiteTracker QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YfVk {F} root(start caller:state 64 F)q:reached root start q caller ->lreach root start q caller \/exists p s f args b ls rt,lreach root start p s/\YJ p f args/\entry_call s f args b ls rt/\ reached b(set_locals ls(dec_clock s))q caller.
Proof.
intros R;induction R as[|a x b y Prefix IH Edge];[left;apply lr0|].
destruct IH as[Here|(p&s&f&args&body&ls&rt&At&Here&Call&Rest)].
- destruct(YdNC _ _ _ _ Edge)as[Lex|(f&args&ls&rt&Call&Enter& ->)].
+left;exact(lrs _ _ _ _ _ _ Here Lex).
+right;exists a,x,f,args,b,ls,rt;split;[exact Here|split;[exact Call|split;[exact Enter|apply reached_root]]].
- right;exists p,s,f,args,body,ls,rt;split;[exact At|split;[exact Here|split;[exact Call|]]].
exact(reached_child _ _ _ _ _ _ Rest Edge).
Qed.
End QbF8.
Module QbF9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf Qav Qaq QT.
Import alignment.
Import finite_map.
Import QyN QaEp.
Open Scope N_scope.
Definition YfVl(args:list(exp 64)):=match nth_error args 2 with|Some(Const n)=>bool_decide(n=n2w 0 \/n=n2w 23) |_=>false end.
Definition YfVm(p:prog 64):=match p with|Call _ f args|DecCall _ _ f args _=>bool_decide(f=strlit "set_code")&&negb(YfVl args) |_=>false end.
Example delegation_code_lengths:forallb(YaD YfVm YbpN)(functions guestAst)=true/\ excludes_site YfVm YbpN YcL=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfVn {F}(en s:state 64 F)p args:code en=Yi ->reached YcL en p s ->YJ p(strlit "set_code")args ->exists n,nth_error args 2=Some(Const n) /\ (n=n2w 0 \/n=n2w 23).
Proof.
intros C At Here;pose proof(YaR YfVm YbpN(proj1 delegation_code_lengths)_ _ _ _ C(proj2 delegation_code_lengths)At)as Good.
assert(H:YfVl args=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];change(negb(YfVl args)=false)in Good;now apply Bool.negb_false_iff in Good. }
unfold YfVl in H;destruct(nth_error args 2)as[e|];[|discriminate].
destruct e;try solve[change(false=true)in H;discriminate H].
eexists;split;[reflexivity|now apply bool_decide_spec in H].
Qed.
Import QbEy QKx QU.
Import alist.
Import extra.
Example set_code_declaration:FLOOKUP Yi(strlit "set_code")=Some( [(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(Yh guestFn_set_code,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst evaluate.
Theorem YfVo {F}(en s:state 64 F)p args b ls rt:code en=Yi ->reached YcL en p s ->YJ p(strlit "set_code")args ->QJ.entry_call s(strlit "set_code")args b ls rt ->b=Yh guestFn_set_code/\exists src n,Ya(set_locals ls(dec_clock s))(strlit "code")src/\ Ya(set_locals ls(dec_clock s))(strlit "code_len")n/\(n=n2w 0 \/n=n2w 23).
Proof.
intros C At Here Enter;destruct(YfVn en s p args C At Here)as(n&Nth&Small).
pose proof Enter as(vs&Av&_).
destruct(QbEy.entry3 s _ _ _ _ _ args vs b ls rt(YN _ _ C _ _ At)set_code_declaration Av Enter)as(wa&src&nw& -> & -> & ->).
destruct(mmap_nth s _ _ _ _ Av Nth)as(v&E&V);cbn[eval]in E;injection E as<-;injection V as<-.
split;[reflexivity|exists src,nw;unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto].
Qed.
End QbF9.
Module QbFA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qaf QG QbW Qav QxW Qlc Qf7 Qad QQ QU Qax Qag QaEk Qmf Qaw Qah QbEy QcI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YfVp:list(exp 64):=[Var Local(strlit "addr");Const(n2w 20);Var Local(strlit "h")].
Definition YfVq:=Call(Some(None,None))(strlit "keccak256")YfVp.
Definition YfVr(p:prog 64):=match p with|Call(Some(None,None))f[Var Local k;Const n;Var Local dest]=>bool_decide(f=strlit "keccak256")&&bool_decide(k=strlit "addr")&&bool_decide(n=n2w 20)&&bool_decide(dest=strlit "h") |_=>false end.
Definition hash_tail:=match Yh guestFn_ws_account_leaf with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q))=>q|_=>Skip end.
Definition YfVs:=Seq YfVq hash_tail.
Definition YfVt:=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]YfVs.
Definition YfVu(p:prog 64):=match p with Seq c _=>YfVr c|_=>false end.
Definition YfVv(p:prog 64):=match p with DecCall _ _ _ _ q=>YfVu q|_=>false end.
Example hash_parents:Yq5 YfVr YfVs/\Yq5 YfVu YfVt.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example hash_alloc_writer_excludes:forallb(YaD YfVv writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example hash_alloc_init_excludes:forallb(YaD YfVv Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque hash_tail.
Lemma YfVw {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YfVq s ->exists dst,Ya s(strlit "h")dst/\w2n dst+32<=scratchStart.
Proof.
intros M Base At;pose proof(proj1 M)as C.
destruct(YkM _ _ _ _ _(proj1 hash_parents)C At eq_refl)as(mid&Visit&Edge).
change(child_run(Seq YfVq hash_tail)mid YfVq s)in Edge;inversion Edge;subst.
destruct(YkM _ _ _ _ _(proj2 hash_parents)C Visit eq_refl)as(en&Alloc&Step).
pose proof(YCP YfVv hash_alloc_writer_excludes hash_alloc_init_excludes eq_refl eq_refl eq_refl start en YfVt M Base eq_refl Alloc)as(hp&Pointer&Lo&Hi&Align).
unfold YfVt in Step;inversion Step;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite(YN _ _ C _ _ Alloc),Yey in L;destruct(_&&_)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>destruct(Yd8 st z(n2w 32)v(YN _ _ C _ _ Alloc)eq_refl H)as(dst&Old&Space&End& -> &_)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst))in Old;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 32:word 64))with 32 in Space;change(w2n Yy)with scratchStart in End;lia.
Qed.
Local Definition YduC key size:=forallb(YaD(Ybof key size)(fun _=>true))(functions guestAst)=true/\ (forallb(YaD(Ybod key size)writer_family)(functions guestAst)=true/\ forallb(YaD(Ybod key size)Ykd)(functions guestAst)=true) /\ forallb(entry_ok key writer_family)(functions guestAst)=true.
Local Example sponge_buffers:YduC(strlit "keccak_st")200/\ YduC(strlit "keccak_pad")136.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example sponge_keys_zero:declared_literal(strlit "keccak_st")(n2w 0)false guestAst=true/\ declared_literal(strlit "keccak_pad")(n2w 0)false guestAst=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque guestAst.
Theorem YfVx input ctxt s0 k s b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YfVq s ->QJ.entry_call s(strlit "keccak256")YfVp b ls rt ->scratchStart<=w2n addr ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Enter High.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(YfVw start s M Base At)as(out&H&Fit).
assert(Range:forall key size,size<=scratchStart ->declared_literal key(n2w 0)false guestAst=true ->YduC key size ->Yboh key size(globals s)).
{ intros key size Small Zero(Only&Observer&Callees).
exact(Yboj key size Small Only Observer Callees start M Base(Ybok key size Small Zero _ _ D)YfVq s At). }
destruct(Range(strlit "keccak_st")200 ltac:(change(200<=2952790016);lia) (proj1 sponge_keys_zero) (proj1 sponge_buffers))as(st&S&St).
destruct(Range(strlit "keccak_pad")136 ltac:(change(136<=2952790016);lia) (proj2 sponge_keys_zero) (proj2 sponge_buffers))as(pad&P&Pd).
pose proof Enter as(vs&Args&Lookup&Tick).
unfold Ya in H;cbn[YfVp extra.OPT_MMAP eval]in Args;rewrite H in Args.
destruct(FLOOKUP(locals s)(strlit "addr"))as[v|]eqn:Arg in Args;[injection Args as<-|discriminate].
exact(YfV5 s YfVp b ls rt addr st pad(YN _ _(proj1 M)_ _ At)Enter S P St Pd[v;ValWord(n2w 20);ValWord out] (n2w 20)out ltac:(cbn[YfVp extra.OPT_MMAP eval];now rewrite Arg,H)eq_refl eq_refl ltac:(vm_compute;reflexivity)Fit High).
Qed.
End QbFA.
Module QbFB.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QU QaM QaWh QQ Qac QeL Qab Qaf QJ Qbj Qae Qby Qak QajP QaA QcI Qad.
Import QN.
Open Scope N_scope.
Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None)) (strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example YbF2:nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.
Local Example nonce_callee_bindings:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YB5 _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with|Some m=>((None:option(result 64)),set_memory m s) |None=>(Some panSem.Error,s)end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Below].
apply(YEB a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.
Import Qa4 Qbt QaN.
Local Example nonce_copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)nonce_copy) [strlit "bal_accounts";strlit "bal_idx_accts"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfVy {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):mapped s ->R s -> (forall u v,Yj v=Yj u ->R u ->R v) -> (forall u v,Yj v=Yj u ->Post u ->Post v) -> (forall en last v,reached nonce_body s getter en ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) -> (forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->exists hp,Yn pre hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->R pre ->table_heap_frame pre updated hp next -> (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->R updated) -> (forall en last v,reached nonce_body s commit en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
rewrite YbF2 in Run.
destruct(YTq _ _ _ _ _ nonce_body s s t ret ltac:(rewrite<-YbF2;apply reached_root)Run)as(vs&body&ls&rt&value&loaded&finish&Args&Lookup&ReadAt&ReadRun&AtCopy&Tail& ->).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Arg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in LocalKey;rewrite LocalKey in Args;injection Args as<-.
destruct(Qbt.Yed _ _ _ _ _ _ _ _(proj1 nonce_callee_bindings)Lookup)as(w&E&Name&_).
injection E as<-;exact Name. }
assert(Ready:R before).
{ exact(Same loaded before eq_refl(Read _ _ _ ReadAt Arg(Same s(set_locals ls(dec_clock s))eq_refl Initial)ReadRun)). }
destruct(Position before AtCopy Ready)as(hp&Heap&Align&Cap).
destruct(YaG nonce_copy(Seq nonce_store nonce_finish)before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(YdbX before copied(strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)Heap Align Cap Copy)as(Ptr&Fit&Frame).
destruct(YaG nonce_store nonce_finish copied finish ret eq_refl Suffix)as(updated&Store&Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Store))as AtFinish.
destruct(YaG nonce_commit(panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)as(saved&CommitRun&End).
apply Yqg in End;subst finish.
destruct(Ydh updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)as(pc&ls' &rt' &v&last&Entry&Body&Exit&Bind).
pose proof Entry as(vs' &Args' &Lookup' &Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(Yal updated _ _ _ _ _ _ _ _(proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:Ya updated(strlit "addr")key).
{ unfold Ya;rewrite(Ybg _ nonce_store eq_refl _ _ _ Store Logic.I), (Ybg(strlit "addr")nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:Ya updated(strlit "a")hp).
{ unfold Ya;rewrite(Ybg _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn[nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names&Stable).
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&B&_).
assert(Updated:table_heap_frame before updated hp(Yac hp(n2w 56))).
{ constructor.
- exact OldPtr.
- unfold Yn;rewrite Names;exact Next.
- exact Al.
- exact Span.
- rewrite Names;exact Block.
- rewrite Names;exact Tx.
- exact(eq_trans D Domain).
- exact(eq_trans B Byte).
- intros a Below;rewrite Stable by exact Below;exact(Older a Below). }
assert(Keys:forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals updated)key=FLOOKUP(globals before)key).
{ intros key In;rewrite Names;pose proof nonce_copy_names as Check;rewrite forallb_forall in Check.
exact(YbU key _(YbM key 5)nonce_copy(Check key In)before copied None(YN _ _(proj1 Map)_ _ AtCopy)Copy). }
refine(ReturnFrame last _ _ _).
- change(Yj saved=Yj last);exact Exit.
- exact(Edit _ _ _ AtCommit CommitArg(Same updated(set_locals ls'(dec_clock updated))eq_refl(Transfer _ _ _ _ AtCopy Ready Updated Keys))Body).
Qed.
Theorem YfVz {F}(s t:state 64 F)ret(R:state 64 F->Prop):mapped s ->R s -> (forall u v,Yj v=Yj u ->R u ->R v) -> (forall en last v,reached nonce_body s getter en ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) -> (forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->exists hp,Yn pre hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->R pre ->table_heap_frame pre updated hp next -> (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->R updated) -> (forall en last v,reached nonce_body s commit en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same;exact(YfVy s t ret R R M Init Same Same).
Qed.
Theorem YfW0 {F}(s t:state 64 F)ret(R:state 64 F->Prop):mapped s ->R s -> (forall u v,Yj v=Yj u ->R u ->R v) -> (forall en last v,reached nonce_body s getter en ->R en ->evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) -> (forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->exists hp,Yn pre hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->R pre ->table_heap_frame pre updated hp next ->R updated) -> (forall en last v,reached nonce_body s commit en ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M R0 Same Read Position Transfer Edit.
exact(YfVz s t ret R M R0 Same(fun en last v At _=>Read en last v At)Position(fun pre updated hp next At Live Frame _=>Transfer pre updated hp next At Live Frame) (fun en last v At _=>Edit en last v At)).
Qed.
End QbFB.
Module QbFC.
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
Import Qbt QRz Qci Qad QT QN QJ Qaq Qaf QG Qax.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbEz QcI QbP QAl Qak QcK.
Local Opaque guestAst Yi.
Lemma YfW1 {F}(en:state 64 F)n a:code en=Yi ->YgZ en ->scratchStart<=w2n a ->fresh_room en(strlit "alloc")[Const n](w2n n)a.
Proof.
intros C(hp&H&_&Hi&_)Above b ls rt val t(vs&Args&Look&_)Run.
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite C in Look.
destruct(Yed _ _ _ _ _ _ _ _ Yey Look)as(w&E&Arg& ->).
injection E as<-.
destruct(Yd8(set_locals ls(dec_clock en))t n val C Arg Run)as(p&P&Room&Limit& -> &_).
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord p))in P;rewrite H in P;injection P as<-.
specialize(Room Hi);change(w2n(Yac hp n)<=scratchStart)in Limit.
exists hp;split;[reflexivity|split;[pose proof(w2n_lt a);lia|right;lia]].
Qed.
Theorem YfW2 input ctxt s0 k p s f args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start p s ->YJ p f args ->QJ.entry_call s f args b ls rt ->YfVI(strlit "alloc")f=true ->scratchStart<=w2n addr ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter Shape High.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ At)as Cs.
apply(YfVM s(strlit "alloc")f args b ls rt addr Cs eq_refl Shape Enter).
- apply(Yse _ _ _ _ _ At);exact(YXh input ctxt s0 k D _(or_introl eq_refl)).
- intros n;apply(YfW1(set_locals ls(dec_clock s))n addr Cs);[|exact High].
destruct(YfVJ _ _ Shape)as(ps&body&sh&Fn&Match).
destruct(YfVK _ _ _ Match)as(key&size&tail&Form&_).
pose proof Enter as(vs&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cs Fn Look)as ->.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
rewrite Form in Inside;exact(YdbO input ctxt s0 k key One[Const size]tail _ D Inside).
Qed.
Example copied_account_checked:YfVI(strlit "alloc")(strlit "acct_copy")=true.
Proof. vm_compute;reflexivity. Qed.
End QbFC.
Module QbFD.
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
Import QT QN QJ Qaq Qaf QG.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbEz QcI QcK.
Local Opaque guestAst Yi.
Import lemmas.
Import QbFB QajO QbFC QbF8 QaCr QY SiteTracker Qca Qkm QjJ Qyx QDq.
Definition YfW3 {F}(en:state 64 F)addr:=forall site s f args b ls rt,lreach(Yh guestFn_increment_nonce)en site s ->YJ site f args -> (f=strlit "get_account" \/f=strlit "modify_state_commit") ->QJ.entry_call s f args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr.
Lemma YfW4 input ctxt s0 k en u de dv dst v addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_increment_nonce)en ->lreach(Yh guestFn_increment_nonce)en(Store de dv)u ->scratchStart<=w2n addr ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
intros D start Origin Path High Dest Value.
change(lreach(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail)en(Store de dv)u)in Path.
apply Yfy in Path;destruct Path as[[Eq _]|(b&ls&rt&val&z&Entry&Run&Sh&Got&L)];[discriminate Eq|].
set(x:=set_var(strlit "a")val(set_locals(locals en)z))in*.
assert(To:reached QG.entry_call start(Y7f(strlit "a"))x).
{ eapply reached_child;[|apply seq_left_run].
exact(reached_child _ _ _ _ _ _ Origin(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run Sh Got)). }
unfold nonce_copy_tail in L;apply YdW in L;destruct L as[[Eq _]|[L|(after&Copy&L)]];[discriminate Eq|sfree L|].
apply YdW in L;destruct L as[[Eq _]|[L|(last&_&L)]];[discriminate Eq| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YdbV input ctxt s0 k(strlit "a")x after addr D To(YN _ _ C _ _ To)High Copy)as(hp&Ptr&Bound&_).
change(eval after(Op asm.Add[Var Local(strlit "a");Const(n2w 0)])=Some(ValWord dst))in Dest.
cbn[eval extra.OPT_MMAP]in Dest;rewrite Ptr in Dest;cbn in Dest;rewrite !(proj1 WORD_ADD_0)in Dest;injection Dest as<-.
apply flatten_one;[exact(op_val _ _ _ _ Value)|intro E;subst addr;lia].
Qed.
Theorem YfW5 input ctxt s0 k en addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_increment_nonce)en ->scratchStart<=w2n addr ->YfW3 en addr ->YfJ(Yh guestFn_increment_nonce)en addr.
Proof.
intros D start Origin High Sites;apply Ybf5;intros q u Visit.
destruct(YfVk _ _ _ _ Visit)as[L|(site&s&f&args&b&ls&rt&At&Here&Entry&R)].
- destruct q;try exact Logic.I.
+intros dst v;exact(YfW4 input ctxt s0 k en u _ _ dst v addr D Origin L High).
+assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(Yh guestFn_increment_nonce))=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))No _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof(YK4 _ _ _ _(lreach_sub _ _ _ _ At)Here)as Class.
change(List.In f[strlit "get_account";strlit "acct_copy";strlit "modify_state_commit"])in Class.
assert(S:YfJ b(set_locals ls(dec_clock s))addr).
{ destruct Class as[<-|[<-|[<-|[]]]].
- exact(Sites _ _ _ _ _ _ _ At Here(or_introl eq_refl)Entry).
- exact(YfW2 input ctxt s0 k site s _ args b ls rt addr D(reached_trans _ _ _ _ _ _ Origin(Y8 _ _ _ _ At))Here Entry copied_account_checked High).
- exact(Sites _ _ _ _ _ _ _ At Here(or_intror eq_refl)Entry). }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v R)|exact(fun dst=>proj2 S _ _ _ dst R)].
Qed.
End QbFD.
Module Q1q.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf Qaq QcI QT.
Import alignment.
Import Q9i QY Qak.
Import finite_map.
Section CallTree.
Variable boundary:funname->bool.
Variable at_site:prog 64->funname->bool.
Fixpoint checked_writer_sites(n:nat)(site:prog 64)(f:funname):bool:=if boundary f then at_site site f else match n with|O=>false|S k=>match FLOOKUP Yi f with|Some(_,(body,_))=>site_writer_check(fun _ _=>false)(fun _ _=>false)(checked_writer_sites k)body|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(addr:word 64).
Hypothesis Code:code start=Yi.
Hypothesis Store:forall site s f args b ls rt,reached root start site s ->YJ site f args ->boundary f=true ->at_site site f=true ->QJ.entry_call s f args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr.
Local Opaque Yi guestAst.
Theorem YfW6 n:forall site s f args b ls rt,reached root start site s ->YJ site f args ->checked_writer_sites n site f=true ->QJ.entry_call s f args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
induction n as[|n IH];intros site s f args b ls rt At Here Check Enter;cbn[checked_writer_sites]in Check;destruct(boundary f)eqn:Bound.
- exact(Store _ _ _ _ _ _ _ At Here Bound Check Enter).
- discriminate Check.
- exact(Store _ _ _ _ _ _ _ At Here Bound Check Enter).
- destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:D in Check;[|discriminate].
pose proof(YN _ _ Code _ _ At)as Cs.
pose proof Enter as(vs&A&Lookup&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cs D Lookup)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
apply(YbRq(fun _ _=>false)(fun _ _=>false)(checked_writer_sites n)body _ addr Check).
+intros p u g xs q loc shape Visit Call Good Entry;exact(IH p u g xs q loc shape(reached_trans _ _ _ _ _ _ Inside Visit)Call Good Entry).
+intros a e st dst v Visit Bad;discriminate Bad.
+intros a e st dst Visit Bad;discriminate Bad.
Qed.
End CallTree.
End Q1q.
Module Q17.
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
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab QbP.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qah Qak Qag Qcu QcI Qaq QbP QiB Qdx Qap.
Import asm.
Import panLang.
Import Q9i.
Import Parameters.
Import QY Qbz QBH QDH QbP Qah Qaw.
Import SourceSemantics Parameters.
Import QyN QHK Q1q QbFA Qzx.
Definition hash_site(p:prog 64)(f:funname):=if bool_decide(f=strlit "keccak256")then YfVr p else true.
Definition YfW7 p f:=if bool_decide(f=strlit "memcpy")then copy_mark p else checked_writer_sites Ybpt hash_site 12 p f.
Example scoped_delegation_checked:site_writer_check(fun _ _=>false)Ybpo YfW7 YcL=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfW8 input ctxt s0 k en ev addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n addr ->(forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) -> (forall site s f args b ls rt,reached YcL en site s ->YJ site f args ->Ybps f=true ->f<>strlit "keccak256" ->QJ.entry_call s f args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr) ->YfJ YcL en addr.
Proof.
intros D start Root Ev Floor Away Data.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
pose proof(YN _ _(proj1 M)_ _ Root)as C.
apply(YbRq(fun _ _=>false)Ybpo YfW7 YcL en addr scoped_delegation_checked).
- intros site s f args b ls rt At Here Good Enter;unfold YfW7 in Good;destruct(bool_decide(f=strlit "memcpy"))eqn:Eq.
+apply bool_decide_spec in Eq;subst f;exact(Ybpr start s site args b ls rt addr M Base Floor(reached_trans _ _ _ _ _ _ Root At)Good Here Enter).
+refine(YfW6 Ybpt hash_site YcL en addr C _ 12 site s f args b ls rt At Here Good Enter).
intros p u g xs q loc sh Visit Call Class Matched Entry.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
unfold hash_site in Matched;destruct(bool_decide(g=strlit "keccak256"))eqn:Hash.
{ apply bool_decide_spec in Hash;subst g.
pose proof(Ybpp _ YfVq hash_tail start u p(proj1 hash_parents)eq_refl(proj1 M)All Matched)as ->.
destruct Call as[_ EqArgs];subst xs;exact(YfVx input ctxt s0 k u q loc sh addr D All Entry Floor). }
assert(NotHash:g<>strlit "keccak256")by(intro Yes;subst g;discriminate Hash).
unfold Ybpt in Class;repeat rewrite Bool.orb_true_iff in Class;destruct Class as[[[Fee|Acct]|Sk]|Other].
*pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _ C delegation_keeps_active Visit))as G.
exact(YUW u g xs q loc sh ev addr(YN _ _ C _ _ Visit) (eq_trans G Ev)Away Fee Entry).
*apply bool_decide_spec in Acct;subst g.
assert(G:YiN start(strlit "empty_trie_root")).
{ change(YiN s0(strlit "empty_trie_root"));eapply(Y5x _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(Ybp1 start u p xs q loc sh addr M Base G All Call Entry Floor).
*apply bool_decide_spec in Sk;subst g.
destruct(Ybop start M Base(Yboq _ _ D)p u All)as(buf&Buf&End).
destruct Entry as(vs&A&L&Tick);pose proof(YN _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(Ybos(set_locals loc(dec_clock u))buf addr Cu Buf ltac:(lia)).
*exact(Data _ _ _ _ _ _ _ Visit Call Other NotHash Entry).
- intros a e st dst v Visit Bad;discriminate Bad.
- intros a e st dst Visit Mark Dest;exact(Ybpq start st a e dst addr M Base Floor(reached_trans _ _ _ _ _ _ Root Visit)Mark Dest).
Qed.
Import Q0u QcK.
Lemma YfW9 {F} root(start:state 64 F)body en addr:reached root start body en ->YfJ root start addr ->YfJ body en addr.
Proof.
intros Path(Words&Bytes);split.
- intros a e u dst v At;exact(Words a e u dst v(reached_trans _ _ _ _ _ _ Path At)).
- intros a e u dst At;exact(Bytes a e u dst(reached_trans _ _ _ _ _ _ Path At)).
Qed.
End Q17.
Module QbFE.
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
Import QT QN QJ Qaq Qaf QG.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbEz QcI QbP QAl Qah Qak QcK.
Local Opaque guestAst Yi.
Import lemmas.
Import QY SiteTracker Qkm QjJ QDq.
Import QbFD Q1q Q17 QbFA Qzx QSm Qbz QBH QDH Qcf Qaw QyN QQ.
Definition YfWA f:=Ydz(map strlit["htab_set";"jset";"jdel"])f.
Definition nonce_cut f:=YfWA f||Ydz(map strlit["acct_new";"sk_make";"key_to_nibbles";"decode_account_from_leaf";"keccak256"])f.
Example nonce_subtrees_checked:forall site,checked_writer_sites nonce_cut hash_site 14 site(strlit "get_account")=true/\ checked_writer_sites nonce_cut hash_site 14 site(strlit "modify_state_commit")=true.
Proof. intro site;vm_compute;split;reflexivity. Qed.
Definition YfWB {F}(en:state 64 F)addr:=forall site s f args b ls rt,reached(Yh guestFn_increment_nonce)en site s ->YJ site f args ->YfWA f=true ->QJ.entry_call s f args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr.
Theorem YfWC input ctxt s0 k entry root en addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL entry ->reached YcL entry root en ->scratchStart<=w2n addr ->(forall site s f args b ls rt,reached root en site s ->YJ site f args ->YfWA f=true ->QJ.entry_call s f args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr) -> (forall site s args b ls rt,reached root en site s ->YJ site(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr) ->forall site s f args b ls rt,lreach root en site s ->YJ site f args -> (f=strlit "get_account" \/f=strlit "modify_state_commit") ->QJ.entry_call s f args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root Within High Sites Decoder site s f args b ls rt At Here Class Enter.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Within)as Origin;pose proof(YN _ _(proj1 M)_ _ Origin)as C.
refine(YfW6 nonce_cut hash_site root en addr C _ 14 site s f args b ls rt(Y8 _ _ _ _ At)Here _ Enter).
2:{ destruct Class as[->| ->];apply nonce_subtrees_checked. }
intros p u g xs body loc sh Visit Call Cut Matched Entry.
pose proof(reached_trans _ _ _ _ _ _ Origin Visit)as All.
unfold nonce_cut in Cut;apply orb_true_iff in Cut as[Journal|Other];[exact(Sites _ _ _ _ _ _ _ Visit Call Journal Entry)|].
unfold Ydz in Other;apply existsb_exists in Other as(h&In&Eq);apply bool_decide_spec in Eq;subst h.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- assert(G:YiN start(strlit "empty_trie_root"))by exact(YXh input ctxt s0 k D _(or_introl eq_refl)).
exact(Ybp1 start u p xs body loc sh addr M(Yaa _ _ _ D)G All Call Entry High).
- destruct(Ybop start M(Yaa _ _ _ D) (Yboq _ _ D)p u All)as(buf&Buf&End).
destruct Entry as(vs&A&L&Tick);pose proof(YN _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(Ybos(set_locals loc(dec_clock u))buf addr Cu Buf ltac:(lia)).
- exact(Ybq5 input ctxt s0 k entry p u xs body loc sh addr D Root(reached_trans _ _ _ _ _ _ Within Visit)Call Entry High).
- exact(Decoder _ _ _ _ _ _ Visit Call Entry).
- change(YfVr p=true)in Matched.
pose proof(Ybpp _ YfVq hash_tail start u p(proj1 hash_parents)eq_refl(proj1 M)All Matched)as ->.
destruct Call as[_ EqArgs];subst xs;exact(YfVx input ctxt s0 k u body loc sh addr D All Entry High).
Qed.
Theorem YfWD input ctxt s0 k entry en addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL entry ->reached YcL entry(Yh guestFn_increment_nonce)en ->scratchStart<=w2n addr ->YfWB en addr -> (forall site s args b ls rt,reached(Yh guestFn_increment_nonce)en site s ->YJ site(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr) ->YfW3 en addr.
Proof. exact(YfWC input ctxt s0 k entry(Yh guestFn_increment_nonce)en addr). Qed.
End QbFE.
Module QbFF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qaf QG QY Qlc Qaq QU QbEy QcI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import SiteTracker QRz.
Import extra.
Local Opaque guestAst.
Import alist.
Import Qca QbEu QAe QcI QbEy QbFE.
Lemma YfWE {F}(s:state 64 F)args b ls rt addr:code s=Yi ->QJ.entry_call s(strlit "memcpy")args b ls rt ->YfUp s(strlit "memcpy")args ->scratchStart<=w2n addr ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros C Enter(_&Copy)High;pose proof Enter as(vs&Av&_).
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some( [(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
destruct(QbEy.entry3 s _ _ _ _ _ args vs b ls rt C Fn Av Enter)as(dst&src&n& -> & -> & ->).
pose proof(Copy eq_refl dst src n Av)as Bound.
apply(YbfE _ dst(w2n n)addr).
- unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- rewrite n2w_w2n;unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- change scratchStart with 2952790016 in Bound;change(dimword 64)with 18446744073709551616;lia.
- lia.
Qed.
Theorem YfWF input ctxt s0 k g en p s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in List.In g bulkF1 ->reached QG.entry_call start(bodyof g)en ->lreach(bodyof g)en p s ->YJ p(strlit "memcpy")args ->QJ.entry_call s(strlit "memcpy")args b ls rt ->scratchStart<=w2n addr ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros D start G Origin Lex Here Enter High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C0 _ _ Origin)as C.
apply(YfWE s args b ls rt addr(Ydb _ _ _ _ C Lex)Enter);[|exact High].
refine(YfUq g en p s _ args G C _ Lex Here).
intros y sh xs tl u Alloc.
destruct(YdbO input ctxt s0 k y sh xs tl u D(reached_trans _ _ _ _ _ _ Origin(Y8 _ _ _ _ Alloc)))as(hp&Ptr&Lo&Hi&Al).
exists hp;auto.
Qed.
End QbFF.
Module QbFG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QeS QbEu QZ QT Qr7 QU QwN Qc0 QaO QaY Qix QxC Qe0 Qaq QJ QN SiteTracker Qny Qd1 QiF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition YfWG {F}(s:state 64 F)cap stride:=YyP s cap stride/\Ya s(strlit "ncap")(n2w(2*cap)).
Local Lemma YfWH {F}(s:state 64 F)key width cap w:Ya s key(n2w cap) ->eval s width=Some(ValWord(n2w w)) ->eval s(YaaM key width)=Some(ValWord(n2w((cap+1)*w))).
Proof.
intros C W;unfold YaaM;cbn[eval extra.OPT_MMAP];rewrite C,W.
change(Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*n2w w)%w)=Some(ValWord(n2w((cap+1)*w)))).
rewrite(proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w;reflexivity.
Qed.
Local Lemma YfWI {F}(s z:state 64 F)key ret cap stride:key<>strlit "nodecap" ->key<>strlit "stride" ->key<>strlit "ncap" ->YfWG s cap stride ->YfWG(set_var key ret(set_locals(locals s)z))cap stride.
Proof.
intros Nok Sok New((C&S) &N);unfold YfWG,YyP,Ya in*.
rewrite !YkJ by congruence;exact(conj(conj C S)N).
Qed.
Local Lemma YfWJ {F} root(en s caller:state 64 F)key off width tail q args cap stride step:code en=Yi ->key<>strlit "nodecap" ->key<>strlit "stride" ->key<>strlit "ncap" -> (forall z:state 64 F,YfWG z cap stride ->eval z width=Some(ValWord(n2w step))) -> (2*cap+1)*step<dimword 64 -> (forall name sh a b z,lreach root en(DecCall name sh(strlit "alloc")a b)z ->exists hp,FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->YfWG s cap stride ->lreach root en(YaaN key off width tail)s ->lreach(YaaN key off width tail)s q caller ->YJ q(strlit "memcpy")args ->YfUp caller(strlit "memcpy")args \/exists next,lreach root en tail next/\lreach tail next q caller/\YfWG next cap stride.
Proof.
intros Code Kc Ks Kn Width Fit Heap Bind Scope At Here.
pose proof(Heap _ _ _ _ _ Scope)as Ceiling.
pose proof(Ydb _ _ _ _ Code Scope)as Cs.
unfold YaaN in Scope,At.
destruct(YdO9 _ _ _ _ _ _ _ _ _ _ Scope At)as[(-> &_)|(body&ls&rt&value&last&Enter&Run&Scope1&Route1)];[notsite Here|].
assert(AllocArg:extra.OPT_MMAP(eval s)[YaaM(strlit "ncap")width]=Some[ValWord(n2w((2*cap+1)*step))]).
{ cbn[extra.OPT_MMAP];rewrite(YfWH _ _ _ _ _(proj2 Bind)(Width _ Bind));reflexivity. }
destruct(YdNB s last _ body ls rt(n2w((2*cap+1)*step))value Cs Enter AllocArg Ceiling Run)as(dst& -> &Room).
rewrite w2n_n2w,N.mod_small in Room by exact Fit.
pose proof(YfWI s last key(ValWord dst)cap stride Kc Ks Kn Bind)as B1.
set(ready:=set_var key(ValWord dst)(set_locals(locals s)last))in Scope1,Route1,B1.
unfold copy_call in Scope1,Route1.
destruct(rl_seq _ _ _ _ _ _ _ Scope1 Route1)as[(-> &_)|[Copy|(mid&Copy&Scope2&Route2)]];[notsite Here| |].
- left;apply YGb in Copy;destruct Copy as(-> & ->).
cbn[YJ]in Here;destruct Here as[_ Operands];subst args.
assert(Dst:Ya ready key dst)by(unfold ready;exact(Yrf _ _ _ _)).
split;[discriminate|].
intros _ out src size Values;cbn[extra.OPT_MMAP]in Values.
change(eval ready(Var Local key))with(FLOOKUP(locals ready)key)in Values.
rewrite Dst,(YfWH _ _ _ _ _(proj1(proj1 B1))(Width _ B1))in Values.
lazymatch type of Values with context[eval ready ?e]=>destruct(eval ready e)in Values end;try discriminate Values.
injection Values as<- _<-.
rewrite w2n_n2w,N.mod_small by nia;nia.
- right;destruct(rl_seq _ _ _ _ _ _ _ Scope2 Route2)as[(-> &_)|[Store|(next&Store&Scope3&Route3)]];[notsite Here| |].
{ pose proof(Ygi _ _ _ _ _ _ Store Here)as Impossible;now cbn[write_field allcalls]in Impossible. }
exists next;split;[exact Scope3|split;[exact Route3|]].
pose proof(Yil _ _ _ _ Copy)as L1.
pose proof(proj1(Ybr _ _ _ _ Store))as L2.
unfold YfWG,YyP,Ya in*;now rewrite L2,L1.
Qed.
Theorem YfWK {F}(en caller:state 64 F)q args cap stride:code en=Yi ->YyP en cap stride ->Ya en(strlit "ncap")(n2w(2*cap)) -> (forall w,w=stride \/w=32 \/w=8 ->(2*cap+1)*w<dimword 64) -> (forall name sh a b s,lreach YSU en(DecCall name sh(strlit "alloc")a b)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->lreach YSU en q caller ->YJ q(strlit "memcpy")args ->YfUp caller(strlit "memcpy")args.
Proof.
intros Code Loc New Fits Heap At Here.
destruct(YfWJ _ en en caller(strlit "keys")32(Var Local(strlit "stride"))_ q args cap stride stride Code ltac:(discriminate)ltac:(discriminate)ltac:(discriminate) (fun z B=>proj2(proj1 B))(Fits _(or_introl eq_refl))Heap(conj Loc New)(lr0 _ _)At Here)as[Bulk|(second&Scope2&At2&B2)];[exact Bulk|].
destruct(YfWJ _ en second caller(strlit "nodes")40(Const(n2w 32))_ q args cap stride 32 Code ltac:(discriminate)ltac:(discriminate)ltac:(discriminate) (fun z B=>eq_refl)(Fits _(or_intror(or_introl eq_refl)))Heap B2 Scope2 At2 Here)as[Bulk|(third&Scope3&At3&B3)];[exact Bulk|].
destruct(YfWJ _ en third caller(strlit "order")48(Const(n2w 8))_ q args cap stride 8 Code ltac:(discriminate)ltac:(discriminate)ltac:(discriminate) (fun z B=>eq_refl)(Fits _(or_intror(or_intror eq_refl)))Heap B3 Scope3 At3 Here)as[Bulk|(final&_&At4&_)];[exact Bulk|].
pose proof(Ygi _ _ _ _ _ _ At4 Here)as Impossible;vm_compute in Impossible;contradiction.
Qed.
Local Lemma YfWL {F} p(s:state 64 F)q u last t:lreach p s q u ->lreach q u last t ->lreach p s last t.
Proof. intros Start Tail;induction Tail;[exact Start|exact(lrs _ _ _ _ _ _ IHTail H)]. Qed.
Theorem YfWM {F}(en caller:state 64 F)q args tab cap stride:code en=Yi ->Ya en(strlit "t")tab ->Yl en tab 80=panSem.Word(n2w cap) ->Yl en tab 8=panSem.Word(n2w stride) -> (forall w,w=stride \/w=32 \/w=8 ->(cap+1)*w<=scratchStart) -> (forall name sh a b s,lreach(Yh guestFn_htab_grow)en(DecCall name sh(strlit "alloc")a b)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->lreach(Yh guestFn_htab_grow)en q caller ->YJ q(strlit "memcpy")args ->YfUp caller(strlit "memcpy")args.
Proof.
intros Code Table Capacity Stride Room Heap At Here.
pose proof(lr0(Yh guestFn_htab_grow)en)as Scope.
rewrite grow_shape in At,Scope.
destruct(rl_dec _ _ _ _ _ _ _ _ _ Scope At)as[(-> &_)|(v&ReadCap&Scope1&At1)];[notsite Here|].
pose proof(YsQ en(strlit "t")tab 80 _ v Table Capacity ReadCap)as ->.
set(s1:=set_var(strlit "nodecap")(ValWord(n2w cap))en)in Scope1,At1.
assert(C1:Ya s1(strlit "nodecap")(n2w cap)).
{ unfold s1,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(rl_dec _ _ _ _ _ _ _ _ _ Scope1 At1)as[(-> &_)|(v&Double&Scope2&At2)];[notsite Here|].
assert(EvalDouble:eval s1 YaaP=Some(ValWord(n2w(2*cap)))).
{ unfold YaaP;cbn[eval extra.OPT_MMAP];rewrite C1.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some(ValWord(n2w(2*cap)))).
now rewrite word_mul_n2w,N.mul_comm. }
rewrite EvalDouble in Double;injection Double as<-.
set(s2:=set_var(strlit "ncap")(ValWord(n2w(2*cap)))s1)in Scope2,At2.
assert(T2:Ya s2(strlit "t")tab).
{ unfold s2,s1,Ya;rewrite !Yhx by discriminate;exact Table. }
destruct(rl_dec _ _ _ _ _ _ _ _ _ Scope2 At2)as[(-> &_)|(v&ReadStride&Scope3&At3)];[notsite Here|].
pose proof(YsQ s2(strlit "t")tab 8 _ v T2 Stride ReadStride)as ->.
set(s3:=set_var(strlit "stride")(ValWord(n2w stride))s2)in Scope3,At3.
assert(Loc:YyP s3 cap stride/\Ya s3(strlit "ncap")(n2w(2*cap))).
{ unfold YyP,s3,s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(Local&New).
refine(YfWK s3 caller q args cap stride(Ydb _ _ _ _ Code Scope3)Local New _ _ At3 Here).
- intros w Kind;specialize(Room w Kind);change scratchStart with 2952790016 in Room.
change(dimword 64)with 18446744073709551616;nia.
- intros name sh a b s At4;apply(Heap name sh a b s).
exact(YfWL _ _ _ _ _ _ Scope3 At4).
Qed.
End QbFG.
Module QbFH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qaf QG QY Qlc QQ Qaq QU QaEk Qmf Qaw Qah QbEy QcI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsR SiteTracker QeS QRz QbFA.
Import extra.
Local Opaque guestAst.
Theorem YfWN input ctxt s0 k p s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start p s ->QJ.entry_call s(strlit "keccak256")args b ls rt ->forall vs nw out,extra.OPT_MMAP(eval s)args=Some vs ->nth_error vs 1=Some(ValWord nw) ->nth_error vs 2=Some(ValWord out) ->w2n nw+136<dimword 64 ->w2n out+32<=scratchStart ->scratchStart<=w2n addr ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Enter vs nw out Av N1 N2 LenFit Fit High.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yaa _ _ _ D)as Base.
assert(Range:forall key size,size<=scratchStart ->declared_literal key(n2w 0)false guestAst=true ->QbFA.YduC key size ->Yboh key size(globals s)).
{ intros key size Small Zero(Only&Observer&Callees).
exact(Yboj key size Small Only Observer Callees start M Base(Ybok key size Small Zero _ _ D)p s At). }
destruct(Range(strlit "keccak_st")200 ltac:(change(200<=2952790016);lia) (proj1 QbFA.sponge_keys_zero) (proj1 QbFA.sponge_buffers))as(st&S&St).
destruct(Range(strlit "keccak_pad")136 ltac:(change(136<=2952790016);lia) (proj2 QbFA.sponge_keys_zero) (proj2 QbFA.sponge_buffers))as(pad&P&Pd).
exact(YfV5 s args b ls rt addr st pad(YN _ _(proj1 M)_ _ At)Enter S P St Pd vs nw out Av N1 N2 LenFit Fit High).
Qed.
Theorem YfWO input ctxt s0 k en p s args b ls rt addr n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_set_code)en ->Ya en(strlit "code_len")n ->(n=n2w 0 \/n=n2w 23) ->lreach(Yh guestFn_set_code)en p s ->YJ p(strlit "keccak256")args ->QJ.entry_call s(strlit "keccak256")args b ls rt ->scratchStart<=w2n addr ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Origin Len Small Lex Here Enter High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code en=Yi)by exact(YN _ _ C0 _ _ Origin).
pose proof(reached_trans _ _ _ _ _ _ Origin(Y8 _ _ _ _ Lex))as At.
pose proof Enter as(vs&Av&_).
destruct(QbEy.entry3 s _ _ _ _ _ args vs b ls rt(Ydb _ _ _ _ C Lex)k_decls Av Enter)as(src&nw&out& -> &_&_).
refine(YfWN input ctxt s0 k p s args b ls rt addr D At Enter _ nw out Av eq_refl eq_refl _ _ High).
- pose proof(YdOQ _ _ en s p args 1(Var Local(strlit "code_len"))_(ValWord nw)Lex Here eq_refl Av eq_refl)as E.
cbn[eval]in E;rewrite(YjI(strlit "code_len") (Yh guestFn_set_code)en p s eq_refl Lex),Len in E;injection E as<-.
destruct Small as[->| ->];vm_compute;reflexivity.
- refine(YdOJ(strlit "keccak256")2(Yh guestFn_set_code)en C _ p s args eq_refl Lex Here _ out Av eq_refl).
intros y sh xs tl u Alloc.
destruct(YdbO input ctxt s0 k y sh xs tl u D(reached_trans _ _ _ _ _ _ Origin(Y8 _ _ _ _ Alloc)))as(hp&Ptr&Lo&Hi&Al).
exists hp;auto.
Qed.
End QbFH.
Module QbFI.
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
Import QU QT QN QJ Qaq Qaf QG.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbEz QcI QcK.
Local Opaque guestAst Yi.
Import lemmas.
Import QbFC QbF8 QaCr QY SiteTracker Qca Qkm QjJ QDq.
Import QbFD Q1q Q17 QyN.
Import QbFE QbFH.
Definition YfWP:=Yh guestFn_set_code.
Definition YfWQ {F}(en:state 64 F)addr:= (forall p s f args b ls rt,reached YfWP en p s ->YJ p f args ->YfWA f=true ->QJ.entry_call s f args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr) /\ (forall de dv u dst v,lreach YfWP en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words addr dst(flatten v)).
Example code_leaf_checked:forall site,checked_writer_sites(fun _=>false)(fun _ _=>true)4 site(strlit "memeq")=true/\ checked_writer_sites(fun _=>false)(fun _ _=>true)4 site(strlit "alloc")=true.
Proof. intro site;vm_compute;split;reflexivity. Qed.
Theorem YfWR input ctxt s0 k entry en n addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL entry ->reached YcL entry YfWP en ->Ya en(strlit "code_len")n ->(n=n2w 0 \/n=n2w 23) ->scratchStart<=w2n addr ->YfWQ en addr -> (forall p s xs b ls rt,reached YfWP en p s ->YJ p(strlit "decode_account_from_leaf")xs ->QJ.entry_call s(strlit "decode_account_from_leaf")xs b ls rt ->YfJ b(set_locals ls(dec_clock s))addr) ->YfJ YfWP en addr.
Proof.
intros D start Root Within Len Small High(Journal&Stores)Decoder.
pose proof(reached_trans _ _ _ _ _ _ Root Within)as Origin.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C0 _ _ Origin)as C.
apply Ybf5;intros q u Visit.
destruct(YfVk _ _ _ _ Visit)as[L|(p&s&f&xs&b&ls&rt&Lex&Here&Enter&Path)].
- destruct q;try exact Logic.I.
+intros dst v;exact(Stores _ _ _ dst v L).
+assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs YfWP)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))No _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof(Y8 _ _ _ _ Lex)as At.
assert(S:YfJ b(set_locals ls(dec_clock s))addr).
{ pose proof(YK4 _ _ _ _(lreach_sub _ _ _ _ Lex)Here)as Class.
change(List.In f(map strlit["alloc";"keccak256";"memeq";"alloc";"jset";"get_account";"acct_copy";"modify_state_commit"]))in Class.
destruct Class as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]].
all:try solve[refine(YfW6(fun _=>false)(fun _ _=>true)YfWP en addr C _ 4 p s _ xs b ls rt At Here _ Enter);[intros;discriminate|apply code_leaf_checked]].
- exact(YfWO input ctxt s0 k en p s xs b ls rt addr n D Origin Len Small Lex Here Enter High).
- exact(Journal p s _ xs b ls rt At Here eq_refl Enter).
- exact(YfWC input ctxt s0 k entry YfWP en addr D Root Within High Journal Decoder p s _ xs b ls rt Lex Here(or_introl eq_refl)Enter).
- exact(YfW2 input ctxt s0 k p s _ xs b ls rt addr D(reached_trans _ _ _ _ _ _ Origin At)Here Enter copied_account_checked High).
- exact(YfWC input ctxt s0 k entry YfWP en addr D Root Within High Journal Decoder p s _ xs b ls rt Lex Here(or_intror eq_refl)Enter). }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End QbFI.
Module QbFJ.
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
Import QU QT QN QJ.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbEz Qaa QcI QcK.
Local Opaque guestAst Yi.
Import lemmas.
Import SiteTracker Qkm QjJ Qyx QDq.
Import QbFD Q17 QyN.
Import QbFE.
Import QbFI QFt.
Import QEi QLK Qx2 QiN QC5 QaE.
Local Opaque evaluate Yi guestAst.
Lemma YfWS {F}(en u:state 64 F)fields tail slot addr de dv dst v:YeTW tail=true ->Ya en(strlit "r")slot ->w2n slot+32<=w2n addr -> (forall st:state 64 F,locals st=locals en ->forall off e,List.In(off,e)fields ->off<32/\exists w,eval st e=Some(Val w)) ->lreach(Yd2y fields tail)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
revert en;induction fields as[|[off e]fields IH];intros en Free Ptr Bound Words L Dest Value.
- exfalso;exact(YeTX _ _ _ _ _ Free L).
- change(lreach(Seq(Store(Yd2x off)e)(Yd2y fields tail))en(Store de dv)u)in L.
apply YdW in L;destruct L as[[Eq _]|[L|(st&StoreRun&L)]];[discriminate Eq| |].
+destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
destruct(Words en eq_refl off e(or_introl eq_refl))as(Small&w&E).
rewrite E in Value;injection Value as<-.
rewrite(Yd31 en slot off Ptr)in Dest;injection Dest as<-.
apply flatten_one;[eexists;reflexivity|intro A;assert(Fit:w2n slot+off<dimword 64)by(pose proof(w2n_lt addr);lia);subst addr;rewrite Yq in Bound by exact Fit;lia].
+pose proof(proj1(YeVJ _ _ _ _ StoreRun))as Loc.
apply(IH st Free);[unfold Ya;rewrite Loc;exact Ptr|exact Bound| |exact L|exact Dest|exact Value].
intros x X i a In;exact(Words x(eq_trans X Loc)i a(or_intror In)).
Qed.
Definition YfWT(del:bool):prog 64:=if del then Ye2x else Dec(strlit "r")One Yd33(Yd2y Yd2z YH1).
Lemma YfWU {F}(s u:state 64 F)del log n tab key x y addr de dv dst v:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbQ ->w2n log+YP<=w2n addr ->Ya s(strlit "t")tab ->Ya s(strlit "kc")key ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->lreach(YfWT del)s(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
intros J N Room Fit T K O L Dest Value.
destruct(YzS log n Room ltac:(pose proof(w2n_lt addr);lia))as(_&Bound).
set(slot:=YhU log n)in*.
unfold YfWT in L;destruct del;unfold Ye2x in L;apply Ymr in L;destruct L as[[Eq _]|(val&Got&Sh&L)];try discriminate Eq;rewrite(Yd35 s log n J N)in Got;injection Got as<-;set(st:=set_var(strlit "r")(ValWord slot)s)in*;lazymatch type of L with lreach(Yd2y ?fields ?tail)_ _ _=>apply(YfWS st u fields tail slot addr de dv dst v eq_refl)end;try assumption;try solve[unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia].
all:intros b Loc i e[[= <- <-]|[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]]];split;try lia;cbn[eval];rewrite ?Loc;unfold st;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;first[eexists;exact T|eexists;exact K|rewrite O;eexists;reflexivity|eexists;reflexivity].
Qed.
End QbFJ.
Module QbFK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QN QT QJ QQ Qak Qac QY Qab Qax Qb12 QaQ Qad Qae Qmv Qb1Z Qeu QU QaM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd0 Qf0 Qiv.
Definition YfWV(e:exp 64):=match e with Const w=>bool_decide(w=n2w 0)|_=>false end.
Definition YfWW p:=ordinary_with_bytes p||all_returns YfWV p.
Lemma YfWX {F} p:YfWW p=true ->forall(s t:state 64 F)ret,evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0).
Proof.
intros Pass s t ret Run;apply orb_true_iff in Pass as[Fall|Zeros].
- exfalso;exact(YfU p Fall s t _ Run).
- refine(YPp YfWV(fun v=>v=ValWord(n2w 0))_ p Zeros s t ret Run).
intros e Check u v E;destruct e;try discriminate Check;apply bool_decide_spec in Check;subst;injection E as<-;reflexivity.
Qed.
Import Qaz0 Qji.
Fixpoint nonzero_prefix(mark:prog 64->bool) (keys:list mlstring) (p:prog 64) :option(prog 64) :=if mark p then Some p else match p with|Dec k _ _ b|DecCall k _ _ _ b=>if existsb(fun x=>bool_decide(x=k))keys then None else nonzero_prefix mark keys b|Seq a b=>if YfWW a&&forallb(fun x=>tail_framed x a)keys then nonzero_prefix mark keys b else None|_=>None end.
Lemma YfWY {F} mark keys p target:nonzero_prefix mark keys p=Some target ->forall(root:prog 64) (start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret<>ValWord(n2w 0) ->exists u last,caller_path mark target u p s/\ reached root start target u/\ YCO keys s u/\ evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Q root start st t ret Reach E NZ;cbn[nonzero_prefix]in Q;match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;try solve[injection Q as<-;exists st,t;split;[apply at_mark;exact Mark|repeat split;assumption||reflexivity]];try discriminate Q.
- destruct(existsb _ keys)eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[val|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as ->_.
pose proof(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))as R.
destruct(IHp Q _ _ _ _ _ R Tail NZ)as(u&last&Path&T&Slots&Run).
exists u,last;split;[eapply after_dec;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite(Slots k H);exact(unshadowed keys m st st val Keys k H).
- destruct(_&&_)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as[No Fr].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:A.
+injection E as -> ->;exfalso;exact(NZ(YfWX p1 No _ _ _ A)).
+pose proof(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ A))as R.
destruct(IHp2 Q _ _ _ _ _ R E NZ)as(u&last&Path&T&Slots&Run).
exists u,last;split;[eapply Yxi;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite(Slots k H).
apply forallb_forall with(x:=k)in Fr;[exact(YeSr _ _ Fr _ _ _ A Logic.I)|exact H].
- destruct(existsb _ keys)eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock st=?0)eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as ->_.
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
destruct(IHp Q _ _ _ _ _ R Tail NZ)as(u&last&Path&Target&Slots&Run).
exists u,last;split;[eapply after_bind;eassumption|];split;[exact Target|];split;[|exact Run];intros k H;rewrite(Slots k H);eapply unshadowed;eassumption.
Qed.
Definition YfWZ(p:prog 64):=match p with|DecCall k One f[Const w]_=>bool_decide(k=strlit "addr")&&bool_decide(f=strlit "alloc")&&bool_decide(w=n2w 24) |_=>false end.
Definition YfWa:list(exp 64):=[Var Local(strlit "addr");increment(strlit "h")(n2w 12);Const(n2w 20)].
Definition YfWb:=Call(Some(None,None))(strlit "memcpy")YfWa.
Definition YfWc:=panLang.Return(Var Local(strlit "addr")):prog 64.
Definition YfWd:=DecCall(strlit "addr")One(strlit "alloc")[Const(n2w 24)](Seq YfWb YfWc).
Example authority_result_path:nonzero_prefix YfWZ[] (Yh guestFn_recover_authority)=Some YfWd.
Proof. vm_compute;reflexivity. Qed.
Import QG QxW Qlc Qf7 Qav Qbj QaB Qlg QcH Qau.
Example authority_output_sources:forallb(YaD YfWZ writer_family)(functions guestAst)=true/\ forallb(YaD YfWZ Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfWe {F}(gate last:state 64 F)ret hp:mapped gate ->Yn gate hp ->w2n hp<=w2n Yy ->aligned 3 hp ->evaluate(YfWd,gate)=(Some(panSem.Return ret),last) ->ret=ValWord hp/\Yn last(Yac hp(n2w 24)) /\ w2n hp+24<=w2n(Yac hp(n2w 24))<=w2n Yy/\forall a,YcI hp 20 a ->YD hp 24 a.
Proof.
intros Mg H High Al Out;unfold Yn in H.
destruct(Ybd _ _ _ _ _ _ _ _ Out)as(vs&alloc&ls&rt&val&z&fin&Args&Look&Alloc&Tail& ->).
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 Mg),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
match type of Alloc with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 24)val(proj1 Mg)eq_refl Alloc)as(dst&Ptr&Grow&Cap& -> &Mem&G)end.
change(Yn gate dst)in Ptr;unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
specialize(Grow High);change(w2n(n2w 24:word 64))with 24 in Grow.
match type of Tail with evaluate(_,?entry)=_=>set(u:=entry)in*end.
destruct(YaG YfWb YfWc u fin ret eq_refl Tail)as(mid&Copy&Ret).
assert(Mu:mapped u)by(exact(YI _ _ _ _ Alloc Mg)).
destruct(Ydh u mid None _ _ Copy)as(p&ls&rt&rv&v& (xs&Args&Look&_) &Body&Frame&Loc).
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(YOW(set_locals ls(dec_clock u))v _(proj1 Mu)Body)as Globals.
assert(Dst:Ya mid(strlit "addr")hp).
{ unfold Ya;rewrite Loc;unfold u;cbn[YFM set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(YOg _ _ _ _ Ret)as ->.
unfold YfWc in Ret;rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;rewrite Dst in Ret;destruct(_<=?_)in Ret;[injection Ret as<-|discriminate Ret].
split;[reflexivity|split].
- unfold Yn;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 24))));rewrite(f_equal(@globals _ _)Frame:globals mid=globals v),Globals.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 24))));rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|contradiction Bad;reflexivity].
- split;[exact(conj Grow Cap)|]. intros a(j&J& ->);unfold YD;rewrite(YoW hp 20 j)by(pose proof(w2n_lt(Yac hp(n2w 24)));lia).
apply aligned_w2n in Al;change(N.pow 2 3)with 8 in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(lia))as Dh;rewrite Al in Dh.
pose proof(N.div_mod(w2n hp+j)8 ltac:(lia));pose proof(N.mod_lt(w2n hp+j)8 ltac:(lia));lia.
Qed.
Theorem YfWf {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_recover_authority)s ->evaluate(Yh guestFn_recover_authority,s)=(Some(panSem.Return ret),t) ->ret<>ValWord(n2w 0) ->exists gate key,reached(Yh guestFn_recover_authority)s YfWd gate/\ret=ValWord key/\ Yn gate key/\sourceBase<=w2n key/\aligned 3 key/\Yn t(Yac key(n2w 24)) /\ w2n key+24<=w2n(Yac key(n2w 24))<=w2n Yy/\ forall a,YcI key 20 a ->YD key 24 a.
Proof.
intros M Base Root Run NZ;set(body:=Yh guestFn_recover_authority)in*.
destruct(YfWY _ _ _ _ authority_result_path body s s t ret(reached_root _ _)Run NZ)as(gate&last&Path&At&_&Out).
destruct(Ykq _ _ _ _ _ Path _ _ Out)as(done_&Whole&Same).
fold body in Whole;rewrite Run in Whole;injection Whole as<-.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site;pose proof(path_mapped _ _ _ _ M Site)as Mg.
destruct(YCP YfWZ(proj1 authority_output_sources)(proj2 authority_output_sources)eq_refl eq_refl eq_refl start gate YfWd M Base eq_refl Site)as(hp&H&Low&High&Al).
destruct(YfWe gate last ret hp Mg H High Al Out)as(Val&Top&Size&Cover).
exists gate,hp;split;[exact At|split;[exact Val|split;[exact H|split;[exact Low|split;[exact Al|split;[|exact(conj Size Cover)]]]]]].
unfold Yn;rewrite(f_equal(@globals _ _)Same:globals t=globals last);exact Top.
Qed.
End QbFK.
Module Q9z.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ.
Open Scope N_scope.
Import QaM Qac QbFK.
Import ProtectedGlobal QbB Qbl Qad QB3 Qex QU Qji Qab QQ Qaf.
Import Ast.
Import QN QT Qak Qa4 Qgh Qaex QaB Qae QJ.
Import SourceSemantics Parameters.
Import alignment.
Local Opaque evaluate Yi.
Definition Ylz:=Yh guestFn_recover_authority.
Definition YfWg:=YfK "mark".
Definition YfWh:=match nonzero_prefix YfWg[]Ylz with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition YfWi:=Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")]:prog 64.
Definition YfWj(p:prog 64):=match p with Seq(Call _ f _) (DecCall k _ _ _ _)=>bool_decide(f=strlit "heap_release")&&bool_decide(k=strlit "addr")|_=>false end.
Example recovery_capture_path:nonzero_prefix YfWg[]Ylz=Some(DecCall(strlit "mark")One(strlit "heap_mark")[]YfWh).
Proof. reflexivity. Qed.
Example recovery_release_path:nonzero_prefix YfWj[strlit "mark"]YfWh=Some(Seq YfWi YfWd).
Proof. vm_compute;reflexivity. Qed.
Example authority_capture_globals:globals_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")4)(before_mark YfWg Ylz)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfWk {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Ylz,s)=(Some(panSem.Return ret),t) ->ret<>ValWord(n2w 0) ->ret=ValWord hp/\Yn t(Yac hp(n2w 24)) /\w2n hp+24<=w2n(Yac hp(n2w 24))<=w2n Yy.
Proof.
intros M H Al Cap E NZ.
destruct(YfWY _ _ _ _ recovery_capture_path Ylz s s t ret(reached_root _ _)E NZ)as(gate&last&Path&Visit&_&Run).
pose proof(YbDU _ _(YbM _ 4)_ _ _ _ _ Path(proj1 M)authority_capture_globals)as Heap.
assert(Hg:Yn gate hp)by(unfold Yn;rewrite Heap;exact H).
destruct(Ykq _ _ _ _ _ Path _ _ Run)as(end1&E1&Frame1);rewrite E in E1;injection E1 as<-.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&b&ls&rt&val&z&fin&Args&Look&_&Mark&R&Tail& ->).
pose proof(YN _ _(proj1 M)_ _ Visit)as C;pose proof(Yal _ _ _ _ _ _ _ _ _ C YPK Look)as ->.
destruct(YmR(set_locals ls(dec_clock gate))z(Var Global(strlit "heap_ptr"))hp val Hg Mark)as(-> & ->).
match type of Tail with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(Slot:Ya entry(strlit "mark")hp)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YfWY _ _ _ _ recovery_release_path Ylz s entry fin ret R Tail NZ)as(release&end2&Path2&At2&Keep&Run2).
assert(Slot2:Ya release(strlit "mark")hp)by(unfold Ya;rewrite(Keep _(or_introl eq_refl));exact Slot).
destruct(Ykq _ _ _ _ _ Path2 _ _ Run2)as(end3&E3&Frame2);rewrite Tail in E3;injection E3 as<-.
destruct(YaG YfWi YfWd release end2 ret eq_refl Run2)as(alloc&Release&Out).
destruct(YdNe release alloc hp(YN _ _(proj1 M)_ _ At2)Slot2 Release)as(Ptr&_).
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _ Release))as Site.
destruct(YfWe alloc end2 ret hp(path_mapped _ _ _ _ M Site)Ptr Cap Al Out)as(Val&Top&Size&_).
split;[exact Val|split;[|exact Size]].
unfold Yn;rewrite(f_equal(@globals _ _)Frame1:globals t=globals fin),(f_equal(@globals _ _)Frame2:globals fin=globals end2);exact Top.
Qed.
End Q9z.
Module QbFL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ QQ QG SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qdc Qav Qbs Qmo Qu3 QG Qan QmQ QcB.
  Definition YfWl(p:prog 64):=match p with Call _ f _=>bool_decide(f=strlit "op_dispatch") |_=>false end.
Lemma YfWm:forallb(YaD YfWl YL6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfWn {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site YfWl YL6 a=true ->YfWl p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaR _ _ YfWm _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YG8 {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YfWl p=true ->reached QG.entry_call s p u ->Yb5 u YcZ YcY YG.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YfWn YgO _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YfWn YnI _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YfWn Yn3 _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(YbLQ entry a b c M Base Mem Sha Sponge p u T3).
Qed.
End QbFL.
Module QbFM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qbd QaW QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qan Qdf QcN Qbd QaW QaF Qlh.
  Theorem YQH input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n YG<=w2n bs.
Proof.
intros D start Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&K&Reach&From).
pose proof(Yc7 Yeg _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcU8 input ctxt s0 k st D Reach)as(hp&_&_& (bs&tab&B&_&Fl&_)).
pose proof(YN _ _ C _ _ Reach)as Cs.
exists bs;split;[rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ st _ s Cs(proj2 block_pointer_after_init)From));exact B|exact Fl].
Qed.
End QbFM.
Module QYS.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qgr QmN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap Qaa QZ Qgk QaG QaH QJ Qaf Qa3 FrameIterationWork QaP Qab QaA Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qfx Qap Qaa FrameIterationWork Qaj Qbc Qfa.
Import Parameters.
Import Qct Qbp Qaq QaX Qcs Qef.
Import SourceSemantics.
Local Opaque guestAst.
Import Q1E QQ QbCl QbCq QbCu QbD QbCt Qar Qbv QfW.
Import HostMemory.
Import QrV QbK Qaq QbD0 QBV Qs6.
Import lemmas.
Import Qqf QbD6 Qjy QaZ Qarr Qbv Qee.
Import Qe0 SiteTracker.
Import QbDD QbDC Qa3 Qae Qeu Qvq Qr7 Qad Qaf QbDE Qbo Qes QbI QaQ QU8.
Import QbEk QbEm QbD9 Qa4.
  Theorem mcopy_record_word {F}(en u:state 64 F)q args(ev rec mem cur cap gas height hp addr tp:word 64):mapped en ->YH ev ->YF en ev ->Yl en ev 16=Word height ->Yl en ev 24=Word mem ->Yl en ev 32=Word cur ->Yl en ev 40=Word cap ->Yl en ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->Yn en hp ->w2n hp<=scratchStart ->lreach(Yh guestFn_op_mcopy)en q u ->YJ q(strlit "memcpy")args ->Yad u ev ->Yhs u ev ->FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord tp) ->w2n tp<=w2n rec ->scratchStart<=w2n rec -> (w2n addr+8<=w2n hp \/w2n rec<=w2n addr) ->YdN8 u args addr.
Proof.
intros M Fr Ev H B L C G Gas Al Lim Hp High At Site(fp&Fp&Lo&Size&End) (base&sp&capacity&f&top&_&_&_&_&_&_&_&T&Fp' &_&Order&Upper)Tp Tr Rlo Side.
rewrite Tp in T;injection T as<-.
rewrite Fp in Fp';injection Fp' as<-.
destruct(YfUG en u q args ev mem cur cap gas height hp M Fr Ev H B L C G Gas Al Lim Hp High At Site)as(dst&sz&A&_& [ (-> &Ext) |(buf&off&len& -> &Pb&Pl&Paid)]).
- intros d src n Args;destruct(A _ _ _ Args)as(-> & ->).
destruct Fr as(Floor&Room&_);change scratchStart with 2952790016 in*;change scratchEnd with 2965299200 in*.
change(dimword 64)with 18446744073709551616;split;[lia|split;[lia|lia]].
- unfold load_table in Lo,Size,End;unfold Yl in Pb,Pl;rewrite Pb in Lo,End;rewrite Pl in Size.
cbn[theWord]in Lo,End,Size;intros d src n Args;destruct(A _ _ _ Args)as(-> & ->).
destruct Fr as(Floor&Room&_);change scratchEnd with 2965299200 in Room.
assert(Add:w2n(buf+off)%w=w2n buf+w2n off).
{ rewrite<-(n2w_w2n off)at 1;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
rewrite Add.
change(dimword 64)with 18446744073709551616;split;[lia|split;[lia|lia]].
Qed.
  Section RecordScope.
Context {F:Type} (s:state 64 F) (ev rec hp tp:word 64).
Hypothesis M:mapped s.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Tp:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord tp).
Definition mcopy_record_addr(a:word 64):=w2n a+8<=w2n hp \/w2n rec<=w2n a.
Hypothesis Avoid:forall q args x,reached YS5 s q x ->YfJy q=true ->YJ q(strlit "memcpy")args ->YjK x ev rec ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord tp) ->forall a,mcopy_record_addr a ->YdN8 x args a.
Theorem temporary_record_cell t r addr:evaluate(YS5,s)=(r,t) ->YaX r ->YjK s ev rec ->mcopy_record_addr addr ->memory t addr=memory s addr.
Proof.
intros Run Flow Live Protect.
set(P:=fun x:state 64 F=>YjK x ev rec/\(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord tp) /\memory x addr=memory s addr)).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _(Bx&Sx&Ax);split;[exact(Yt5 x y ev rec Eq Bx)|split;[rewrite(f_equal snd Eq:globals y=globals x);exact Sx|rewrite(f_equal fst Eq:memory y=memory x);exact Ax]]. }
assert(C:forall st g argv,YfJt g=true ->YJ st g argv ->YcR YS5 s P st g argv).
{ intros st g argv Built Here x b ls rt o y At(Bx&Sx&Ax)En Body Good.
pose proof(YN _ _(proj1 M)_ _ At)as Cx;destruct En as(vs&_&Found&_);rewrite Cx in Found.
split;[exact(YfJv(set_locals ls(dec_clock x))y g vs b ls rt o ev rec Built Cx Found Body Good(Yt5 x _ ev rec eq_refl Bx))|].
destruct(YfJu _ Built)as(Read&Noerr&Keys).
split;[rewrite(YbM(strlit "scratch_ptr")7 g((proj1(forallb_forall _ _))Keys(strlit "scratch_ptr")ltac:(cbn;tauto))vs b ls rt Found(set_locals ls(dec_clock x))y o Cx Body);exact Sx|].
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
- transitivity(memory x addr);[|exact Ax];exact(YdWK b(set_locals ls(dec_clock x)) (Yjx addr(memory x addr))6 Cx g vs b ls rt Read Found _ y rv(reached_root _ _)Body eq_refl).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(YkU 6 g Noerr vs b ls rt Found(set_locals ls(dec_clock x))y ex Cx Body). }
assert(Special:forall q,YfJy q=true ->Yez YS5 s P q).
{ intros q Check x o y At(Bx&Sx&Ax)Body Good;destruct(YfJz q Check)as(args&Eq);subst q.
pose proof(YN _ _(proj1 M)_ _ At)as Cx.
assert(Normal:normal_or_return o).
{ destruct o as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(Ylq _(YkU 6) (panLang.Call(Some(None,None))(strlit "memcpy")args)ltac:(vm_compute;reflexivity)x y _ Cx Body). }
destruct(YbP _ _ _ _ _ Body Normal)as(_&_&_&_&_&_&_&_&_& -> &_).
destruct(call_none _ _ _ _ Body)as(b&ls&rt&rv&out&En&Copy& ->).
assert(Keep:forall a,mcopy_record_addr a ->memory out a=memory x a).
{ intros a Region;exact(QbI.Yh0 b(set_locals ls(dec_clock x))a Cx(YdN9 x args b ls rt a Cx En(Avoid _ args x At Check(conj eq_refl eq_refl)Bx Sx a Region)) (_,set_locals ls(dec_clock x))(reached_root _ _)(QbI.checked_callee _ _ _ _ _ _ Cx En)_ out Copy). }
assert(Gm:globals out=globals x).
{ destruct En as(vs&_&Found&_).
assert(Sig:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Sig Found)as ->;exact(YOW(set_locals ls(dec_clock x))out _ Cx Copy). }
split;[|split;[change(FLOOKUP(globals out)(strlit "scratch_ptr")=Some(ValWord tp));rewrite Gm;exact Sx|exact(eq_trans(Keep addr Protect)Ax)]].
apply(YfJs x _ ev rec);[| |exact Bx].
- intros key _;destruct En as(vs&_&Found&_).
assert(Sig:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Sig Found)as ->;change(FLOOKUP(globals out)key=FLOOKUP(globals x)key);rewrite(YOW(set_locals ls(dec_clock x))out _ Cx Copy);reflexivity.
- intros off Fit;apply Keep;right;rewrite Yq by(pose proof(proj1(proj2 Fr));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia. }
exact(proj2(proj2(YCA YS5 s P T _(Yqm _ _ P T YfJt C M 5)M YfJy Special YS5 temporary_heap_effects s r t(reached_root _ _) (conj Live(conj Tp eq_refl))Run Flow))).
Qed.
End RecordScope.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import QG QT QN QQ QZ Qgk QaG QaH QJ Qaf Qa3 QaP Qab QaA Qak.
Import Qfx Qap Qaa FrameIterationWork Qaj Qbc Qfa.
Import Parameters.
Import Qct Qbp Qaq QaX Qcs Qef.
Import SourceSemantics.
Import Q1E QQ QbCl QbCq QbCu QbD QbCt Qar QfW QrV QbK Qaq QbD0 QBV Qs6 Qqf QbD6 Qjy QaZ Qarr Qbv Qee.
Import Qe0 SiteTracker.
Import QbDD QbD9 QbDC Qa3 Qae Qeu Qvq Qr7 Qad Qaf QbEk Ql5 Qhq Qmb QbDE QbEo QbEp Qqb Qb1 QmM Qgp Qfp.
Import QT QN Qa4 QbI Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal Qae Qad.
Import QZ Qaa Qfx Qak QbK Qaq Qaf Qfa Qbo Qaj Qes Qbe Qa7 QMy Qct.
Import SourceSemantics.
Import QaZ Qdx Qfx Qct Qa7 QEx Qvj Qb1 QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QG Qaf QaP Qar Qa3 QR7 QmM QbK QO8 Qfp Qkh.
Import QT QN Qa4 QbI Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby Qae Qad Qfx Qak QbK Qaq Qfa Qbo Qaj.
Import QbI ProtectedGlobal.
Import FrameIterationWork QeG.
Import QO8 Qdx Qkh Qfp QwK QMy Qmb QBV QN QT Qaa QZ Qap QQ QbD Qes Qbv Qar Qct Qa7 QaG QmM Qgp Qvj Qb1 Qbe Qa2 Qarr QJ Qaf QrV.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import QG QT QN QQ QZ Qgk QaG QaH QJ Qaf Qa3 QaP Qab QaA Qak.
Import Qfx Qap Qaa FrameIterationWork Qaj Qbc Qfa.
Import Parameters.
Import Qct Qbp Qaq QaX Qcs Qef.
Import SourceSemantics.
Import Q1E QQ QbCq QbCu QbD QbCt Qar Qbv QfW QrV QbK Qaq QbCW QBV Qqb QbCl.
Import QbD0 Qs6 Qes Qa4 ProtectedGlobal.
Import Parameters.
Import QT QN QJ Qap Qaa Qeu Qr7 QbD QaG QQ Qbv.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import QG QT QN QQ QZ Qgk QaG QaH QJ Qaf Qa3 QaP Qab QaA Qak.
Import Qfx Qap Qaa FrameIterationWork Qaj Qbc Qfa.
Import Parameters.
Import Qct Qbp Qaq QaX Qcs Qef.
Import SourceSemantics.
Import Q1E QbCl QbCq QbCu QbD QbCt QfW QrV QbK QbD0 QBV Qs6 Qqf QbD6 Qjy QaZ Qarr Qbv Qee.
Import Qe0 SiteTracker.
Import Qhq Qr7 Qeu QbDl Qqb QBh Qbu.
Import QN QT QJ Qaf QaM Qdc ProtectedGlobal.
Import QQ QaX Qae Qad Qaq QaT QG QZ Qaa Qak Qaj QhI Qan QaA Qar QbY Qab Qat QfS Qa9 Qbe Qmb.
Import SourceSemantics.
Import Qhq QbDp QXc.
Import list.
Import alist.
Import extra.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnf QCw QcB Qan.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition Y7Y {F}(s:state 64 F):=Yb5 s YcZ YcY YG/\ forall hp,Yn s hp ->w2n YG<=w2n hp.
Lemma YfWo {F}(start e y:state 64 F)ev rec a v o:panSem.code start=Yi ->reached QG.entry_call start YsX e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yna ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yad e ev ->YZ e ->Y7Y e ->cellP e ev rec a v ->evaluate(YsX,e)=(o,y) ->YaX o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Rlo Cls Ra N32 N40 Buf Arena((Ste&Pde&As&Ap&Sp&Pf) &Fl)Live Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
assert(Hlim:w2n hp0<=w2n Yy)by(change(w2n Yy)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(YfPB start e y ev rec hp0 YcZ YcY _ o Cs Root M Fr Gap Rlo(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Ptr Hf Hlim Ste Pde As Ap Sp Pf Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YD9 _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W&Ba&Old)Su Bu Au Arg Small Body.
destruct(YqL u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf1&Roof&_);change(scratchStart<=w2n ev)in Pf1;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 ->Yl z ev q=Yl u ev q).
{ intros q Q;unfold Yl;apply Hz;[rewrite Off by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Ba b0 c0 B0 C0)|rewrite(Hz a Ra N32 N40);exact Old]].
- intros x z L32 Gz Keep Sx Sz(W&Ba&Old).
assert(HLv:w2n Yy=2952790016)by reflexivity.
change scratchStart with 2952790016 in Pf0,Rlo.
assert(Fk:forall q,q<=232 ->Yl z ev q=Yl x ev q)by(intros q Q;unfold Yl;apply Keep;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by lia;exact(Ba b0 c0 B0 C0)|rewrite Keep by(right;lia);exact Old]].
Qed.
Lemma YfWp {F}(start e y:state 64 F)ev rec l o:panSem.code start=Yi ->reached QG.entry_call start YsX e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yad e ev ->YZ e ->Y7Y e ->placeP e ev rec l ->evaluate(YsX,e)=(o,y) ->YaX o ->placeP y ev rec l.
Proof.
intros Cs Root M Fr Gap Rlo Buf Arena((Ste&Pde&As&Ap&Sp&Pf) &Fl)Live Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
assert(Hlim:w2n hp0<=w2n Yy)by(change(w2n Yy)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(YfPB start e y ev rec hp0 YcZ YcY _ o Cs Root M Fr Gap Rlo(fun x z E=>placeP_data x z ev rec l E)_ _ _ Ptr Hf Hlim Ste Pde As Ap Sp Pf Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Y8o _ e ev rec l M Fr Gap site f args Se Here).
- intros u z amount rv Mu(W&Pl&L88)Su Bu Au Arg Small Body.
destruct(YqL u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf1&Roof&_);change(scratchStart<=w2n ev)in Pf1;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 \/q=88 ->Yl z ev q=Yl u ev q).
{ intros q Q;unfold Yl;apply Hz;[rewrite Off by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Pl b0 c0 B0 C0)|rewrite Fk by auto;exact L88]].
- intros x z L32 Gz Keep Sx Sz(W&Pl&L88).
assert(HLv:w2n Yy=2952790016)by reflexivity.
change scratchStart with 2952790016 in Pf0.
assert(Fk:forall q,q<=232 ->Yl z ev q=Yl x ev q)by(intros q Q;unfold Yl;apply Keep;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by lia;exact(Pl b0 c0 B0 C0)|rewrite Fk by lia;exact L88]].
Qed.
  Definition YfWq {F}(origin x:state 64 F)ev rec(hp0:word 64):=Ya9 x ev rec/\(forall k,List.In k YfMJ ->FLOOKUP(globals x)k=FLOOKUP(globals origin)k) /\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp0 ->memory x a=memory origin a.
Lemma YfWr {F}(origin x y:state 64 F)ev rec hp0:Yx y=Yx x ->YfWq origin x ev rec hp0 ->YfWq origin y ev rec hp0.
Proof.
intros D(St&Kx&W);split;[exact(YiU x y ev rec D St)|split].
- intros k In;rewrite(f_equal snd D:globals y=globals x);exact(Kx k In).
- intros a A B;rewrite(f_equal fst D:memory y=memory x);exact(W a A B).
Qed.
Lemma YfWs {F} root(st origin:state 64 F)ev rec hp0:mapped st ->YH ev ->w2n hp0<=scratchStart ->forall site f args,YcN f=true ->YJ site f args ->YcR root st(fun x=>YfWq origin x ev rec hp0)site f args.
Proof.
intros M Fr High site f args Ch Here x p ls rt o u Visit(Sx&Kx&Wx)Enter Body Flow.
destruct(YDF root st x ev rec M Fr site f args Ch Here x p ls rt o u Visit(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su&Ku&Wu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k(YfML k I))(Kx k I))(fun a A B=>eq_trans(Wu a(N.le_trans _ _ _ B High))(Wx a A B)))).
Qed.
Lemma YfWt {F}(start origin e y:state 64 F)ev rec hp0 o:panSem.code start=Yi ->reached QG.entry_call start YsX e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YaE e ev rec ->Yad e ev ->YZ e ->Yn e hp0 ->Y7Y e ->YfWq origin e ev rec hp0 ->evaluate(YsX,e)=(o,y) ->YaX o ->YfWq origin y ev rec hp0.
Proof.
intros Cs Root M Fr Gap Rlo Se Buf Arena Ptr((Ste&Pde&As&Ap&Sp&Pf) &Fl)Live Run Flow.
pose proof Arena as(hp1&fp0&sp0& (Ptr1&_&_) & (_&High&_)).
unfold Yn in Ptr;rewrite Ptr in Ptr1;injection Ptr1 as<-.
assert(Hlim:w2n hp0<=w2n Yy)by(change(w2n Yy)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
refine(YfPB start e y ev rec hp0 YcZ YcY _ o Cs Root M Fr Gap Rlo(fun x z E=>YfWr origin x z ev rec hp0 E)_ _ _ Ptr Hf Hlim Ste Pde As Ap Sp Pf Live Se Buf Arena Run Flow).
- intros site f args Sf Here;exact(YfWs _ e origin ev rec hp0 M Fr High site f args Sf Here).
- intros u z amount rv Mu(Su0&Ku0&Wu0)Su Bu Au Arg Small Body.
destruct(YqL u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&Kz&_&Lz).
exact(conj(proj1 Sz)(conj(fun k I=>eq_trans(Kz k(YfMM k I))(Ku0 k I))(fun a A B=>eq_trans(Lz a(N.le_trans _ _ _ B High))(Wu0 a A B)))).
- intros x z L32 Gz Keep Sx Sz(S0&K0&W0).
split;[exact(proj1 Sz)|split;[intros k I;rewrite Gz;exact(K0 k I)|intros a A B;rewrite Keep by(left;exact(conj A B));exact(W0 a A B)]].
Qed.
Lemma YfWu {F}(start origin e y:state 64 F)ev rec o:panSem.code start=Yi ->reached QG.entry_call start YsX e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yad e ev ->YZ e ->Y7Y e ->YdX origin e ev rec ->evaluate(YsX,e)=(o,y) ->YaX o ->YdX origin y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Buf Arena((Ste&Pde&As&Ap&Sp&Pf) &Fl)Live Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
assert(Hlim:w2n hp0<=w2n Yy)by(change(w2n Yy)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(YfPB start e y ev rec hp0 YcZ YcY _ o Cs Root M Fr Gap Rlo(fun x z E=>YsT origin x z ev rec E)_ _ _ Ptr Hf Hlim Ste Pde As Ap Sp Pf Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Yli _ e origin ev rec site f args M Fr Gap Se Here).
- intros u z amount rv Mu(Su0&Ob)Su Bu Au Arg Small Body.
destruct(YqL u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
split;[exact Sz|intros a A;rewrite(Hz a);[exact(Ob a A)|..]].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros x z L32 Gz Keep Sx Sz(S0&Ob).
assert(HLv:w2n Yy=2952790016)by reflexivity.
change scratchStart with 2952790016 in Pf0,Rlo.
split;[exact Sz|intros a A;rewrite Keep;[exact(Ob a A)|right]].
destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
End QYS.
Module Qnd.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qgr QmN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap Qaa QZ Qgk QaG QaH QJ Qaf Qa3 FrameIterationWork Qao Qay QaP Qab QaA Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qfx Qap Qaa FrameIterationWork Qaj Qbc.
Import Parameters.
Import Qct Qbp Qaq QaX Qcs Qef.
Import SourceSemantics.
Local Opaque guestAst.
Import Q1E QQ QbCl QbCq QbCu QbD QbCt Qar Qbv QfW.
Import HostMemory.
Import QrV QaV QbK Qaq Qgz QbD0 QBV Qs6.
Import lemmas.
Import Qqf QbD6 Qjy QaZ Qvx QfQ QDZ Qarr Qbv Qee.
Import Qe0 SiteTracker.
Import QbDD QbDC Qa3 Qae Qeu Qvq Qr7 Qaf QbDE Qbo Qes QbI QaQ QU8.
Import QbEk QbEm QbD9 Qa4.
  Theorem mcopy_record_word {F}(en u:state 64 F)q args(ev rec mem cur cap gas height hp addr tp:word 64):mapped en ->YH ev ->YF en ev ->Yl en ev 16=Word height ->Yl en ev 24=Word mem ->Yl en ev 32=Word cur ->Yl en ev 40=Word cap ->Yl en ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->Yn en hp ->w2n hp<=scratchStart ->lreach(Yh guestFn_op_mcopy)en q u ->YJ q(strlit "memcpy")args ->Yad u ev ->Yhs u ev ->FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord tp) ->w2n tp<=w2n rec ->scratchStart<=w2n rec -> (w2n addr+8<=w2n hp \/w2n rec<=w2n addr) ->YdN8 u args addr.
Proof.
intros M Fr Ev H B L C G Gas Al Lim Hp High At Site(fp&Fp&Lo&Size&End) (base&sp&capacity&f&top&_&_&_&_&_&_&_&T&Fp' &_&Order&Upper)Tp Tr Rlo Side.
rewrite Tp in T;injection T as<-.
rewrite Fp in Fp';injection Fp' as<-.
destruct(YfUG en u q args ev mem cur cap gas height hp M Fr Ev H B L C G Gas Al Lim Hp High At Site)as(dst&sz&A&_& [ (-> &Ext) |(buf&off&len& -> &Pb&Pl&Paid)]).
- intros d src n Args;destruct(A _ _ _ Args)as(-> & ->).
destruct Fr as(Floor&Room&_);change scratchStart with 2952790016 in*;change scratchEnd with 2965299200 in*.
change(dimword 64)with 18446744073709551616;split;[lia|split;[lia|lia]].
- unfold load_table in Lo,Size,End;unfold Yl in Pb,Pl;rewrite Pb in Lo,End;rewrite Pl in Size.
cbn[theWord]in Lo,End,Size;intros d src n Args;destruct(A _ _ _ Args)as(-> & ->).
destruct Fr as(Floor&Room&_);change scratchEnd with 2965299200 in Room.
assert(Add:w2n(buf+off)%w=w2n buf+w2n off).
{ rewrite<-(n2w_w2n off)at 1;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
rewrite Add.
change(dimword 64)with 18446744073709551616;split;[lia|split;[lia|lia]].
Qed.
  Section RecordScope.
Context {F:Type} (s:state 64 F) (ev rec hp tp:word 64).
Hypothesis M:mapped s.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Tp:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord tp).
Definition mcopy_record_addr(a:word 64):=w2n a+8<=w2n hp \/w2n rec<=w2n a.
Hypothesis Avoid:forall q args x,reached YS5 s q x ->YfJy q=true ->YJ q(strlit "memcpy")args ->YjK x ev rec ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord tp) ->forall a,mcopy_record_addr a ->YdN8 x args a.
Theorem temporary_record_cell t r addr:evaluate(YS5,s)=(r,t) ->YaX r ->YjK s ev rec ->mcopy_record_addr addr ->memory t addr=memory s addr.
Proof.
intros Run Flow Live Protect.
set(P:=fun x:state 64 F=>YjK x ev rec/\(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord tp) /\memory x addr=memory s addr)).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _(Bx&Sx&Ax);split;[exact(Yt5 x y ev rec Eq Bx)|split;[rewrite(f_equal snd Eq:globals y=globals x);exact Sx|rewrite(f_equal fst Eq:memory y=memory x);exact Ax]]. }
assert(C:forall st g argv,YfJt g=true ->YJ st g argv ->YcR YS5 s P st g argv).
{ intros st g argv Built Here x b ls rt o y At(Bx&Sx&Ax)En Body Good.
pose proof(YN _ _(proj1 M)_ _ At)as Cx;destruct En as(vs&_&Found&_);rewrite Cx in Found.
split;[exact(YfJv(set_locals ls(dec_clock x))y g vs b ls rt o ev rec Built Cx Found Body Good(Yt5 x _ ev rec eq_refl Bx))|].
destruct(YfJu _ Built)as(Read&Noerr&Keys).
split;[rewrite(YbM(strlit "scratch_ptr")7 g((proj1(forallb_forall _ _))Keys(strlit "scratch_ptr")ltac:(cbn;tauto))vs b ls rt Found(set_locals ls(dec_clock x))y o Cx Body);exact Sx|].
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
- transitivity(memory x addr);[|exact Ax];exact(YdWK b(set_locals ls(dec_clock x)) (Yjx addr(memory x addr))6 Cx g vs b ls rt Read Found _ y rv(reached_root _ _)Body eq_refl).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(YkU 6 g Noerr vs b ls rt Found(set_locals ls(dec_clock x))y ex Cx Body). }
assert(Special:forall q,YfJy q=true ->Yez YS5 s P q).
{ intros q Check x o y At(Bx&Sx&Ax)Body Good;destruct(YfJz q Check)as(args&Eq);subst q.
pose proof(YN _ _(proj1 M)_ _ At)as Cx.
assert(Normal:normal_or_return o).
{ destruct o as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(Ylq _(YkU 6) (panLang.Call(Some(None,None))(strlit "memcpy")args)ltac:(vm_compute;reflexivity)x y _ Cx Body). }
destruct(YbP _ _ _ _ _ Body Normal)as(_&_&_&_&_&_&_&_&_& -> &_).
destruct(call_none _ _ _ _ Body)as(b&ls&rt&rv&out&En&Copy& ->).
assert(Keep:forall a,mcopy_record_addr a ->memory out a=memory x a).
{ intros a Region;exact(QbI.Yh0 b(set_locals ls(dec_clock x))a Cx(YdN9 x args b ls rt a Cx En(Avoid _ args x At Check(conj eq_refl eq_refl)Bx Sx a Region)) (_,set_locals ls(dec_clock x))(reached_root _ _)(QbI.checked_callee _ _ _ _ _ _ Cx En)_ out Copy). }
assert(Gm:globals out=globals x).
{ destruct En as(vs&_&Found&_).
assert(Sig:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Sig Found)as ->;exact(YOW(set_locals ls(dec_clock x))out _ Cx Copy). }
split;[|split;[change(FLOOKUP(globals out)(strlit "scratch_ptr")=Some(ValWord tp));rewrite Gm;exact Sx|exact(eq_trans(Keep addr Protect)Ax)]].
apply(YfJs x _ ev rec);[| |exact Bx].
- intros key _;destruct En as(vs&_&Found&_).
assert(Sig:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Sig Found)as ->;change(FLOOKUP(globals out)key=FLOOKUP(globals x)key);rewrite(YOW(set_locals ls(dec_clock x))out _ Cx Copy);reflexivity.
- intros off Fit;apply Keep;right;rewrite Yq by(pose proof(proj1(proj2 Fr));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia. }
exact(proj2(proj2(YCA YS5 s P T _(Yqm _ _ P T YfJt C M 5)M YfJy Special YS5 temporary_heap_effects s r t(reached_root _ _) (conj Live(conj Tp eq_refl))Run Flow))).
Qed.
End RecordScope.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import QG QT QN QQ QZ Qgk QaG QaH QJ Qaf Qa3 Qao Qay QaP Qab QaA Qak.
Import QaF Qfx Qap Qaa FrameIterationWork Qaj Qbc.
Import Parameters.
Import Qct Qbp Qaq QaX Qcs Qef.
Import SourceSemantics.
Import Q1E QQ QbCl QbCq QbCu QbD QbCt Qar QfW QrV QaV QbK Qaq Qgz QbD0 QBV Qs6 Qqf QbD6 Qjy QaZ Qvx QfQ QDZ Qarr Qbv Qee.
Import Qe0 SiteTracker.
Import QbDD QbD9 QbDC Qa3 Qae Qeu Qvq Qr7 Qaf QbEk Ql5 Qhq Qmb QbDE QbEo QbEp Qqb Qb1 QmM Qgp Qfp.
Import QT QN Qa4 QbI Qbc QaQ Qap Qaa QZ QaG QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal Qae.
Import QZ Qaa Qfx Qak QbK Qaq QaV Qaf QgH QaF Qay Qao Qbo Qaj Qes Qbe Qa7 QtD Qct.
Import SourceSemantics.
Import QaZ Qdx Qfx QFX QdX Qct Qa7 QEx Qvj Qb1 QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QG Qaf QaP Qar Qa3 QR7 QmM Qx8 Qgz QAx QfQ Qvx QDZ QbK QOs Qfp Qkh.
Import QT QN Qa4 QbI Qbc QaQ Qap Qaa QZ QaG QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby Qae Qfx Qak QbK Qaq QaV QgH QaF Qay Qao Qbo Qaj.
Import QbI ProtectedGlobal.
Import QfQ FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QtD Qx8 QFX Qmb QBV QN QT Qaa QZ Qap QQ QbD Qes Qbv Qar Qct Qa7 QaG QmM Qgp Qvj Qb1 Qbe Qa2 Qarr QJ Qaf QrV.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import QG QT QN QQ QZ Qgk QaG QaH QJ Qaf Qa3 Qao Qay QaP Qab QaA Qak.
Import QaF Qfx Qap Qaa FrameIterationWork Qaj Qbc.
Import Parameters.
Import Qct Qbp Qaq QaX Qcs Qef.
Import SourceSemantics.
Import Q1E QQ QbCq QbCu QbD QbCt Qar Qbv QfW QrV QaV QbK Qaq QbCW QBV Qqb QbCl.
Import QbD0 Qs6 Qes Qa4 ProtectedGlobal.
Import Parameters.
Import QT QN QJ Qap Qaa Qeu Qr7 QbD QaG QQ Qbv.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import QG QT QN QQ QZ Qgk QaG QaH QJ Qaf Qa3 Qao Qay QaP Qab QaA Qak.
Import QaF Qfx Qap Qaa FrameIterationWork Qaj Qbc.
Import Parameters.
Import Qct Qbp Qaq QaX Qcs Qef.
Import SourceSemantics.
Import Q1E QbCl QbCq QbCu QbD QbCt QfW QrV QaV QbK Qgz QbD0 QBV Qs6 Qqf QbD6 Qjy QaZ Qvx QfQ QDZ Qarr Qbv Qee.
Import Qe0 SiteTracker.
Import Qhq Qr7 Qeu QbDl Qqb QAx QBh Qbu.
Import QN QT QJ Qaf QaM Qdc ProtectedGlobal.
Import QQ QaX Qae Qaq QaT QG QZ Qaa Qak Qaj QhI Qan QaA Qar QbY Qab Qat QfS Qa9 Qbe Qmb.
Import SourceSemantics.
Import Qhq QbDp QXc.
Import list.
Import alist.
Import extra.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnf QCw QYS Qan.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YfWv:FLOOKUP Yi(strlit "op_keccak")=Some([],(YsX,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YfWw:exists c,Ygr(n2w 32)dispatcher=Some(c,Some(Ykv(strlit "op_keccak"))).
Proof. vm_compute;eexists;reflexivity. Qed.
Theorem YfWx input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 32)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yna ev rec a ->Yfq ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yad s ev ->YZ s ->cellP s ev rec a(memory s a) ->Y7Y s ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Rlo Cls Hand Ra N32 N40 Buf Arena Live Rdy Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfNr input ctxt s0 k s t ev rec(n2w 32)(strlit "op_keccak")YsX a D YfWw YfWv); [|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(YfWo start _ y ev rec a(memory s a)o Cs Inside M Fr Gap Rlo Cls Ra N32 N40 Buf Arena Rdy Live Body Flow).
Qed.
Theorem YfWy input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 32)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yad s ev ->YZ s ->placeP s ev rec l ->Y7Y s ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Fetch M Fr Gap Rlo Buf Arena Live Rdy Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfNs input ctxt s0 k s t ev rec l(n2w 32)(strlit "op_keccak")YsX D YfWw YfWv); [|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Inside Body Flow;exact(YfWp start _ y ev rec l o Cs Inside M Fr Gap Rlo Buf Arena Rdy Live Body Flow).
Qed.
Theorem YfWz input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec hp0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 32)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s ->Yn s hp0 ->Y7Y s ->evaluate(Yz,s)=(None,t) ->Ya9 t ev rec/\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp0 ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Low Gap Sx Buf Arena Ptr Rdy Call;pose proof(proj1 Sx)as St;set(en:=Ya2 s(n2w 32))in*.
pose proof(Yjn _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YfWq s z ev rec hp0).
{ intros z r Run Good;destruct YfWw as(cost&R);pose proof YfWv as Fn.
pose proof(YH3 _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yx4 _ _ Fn)as Lookup.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_keccak")[]YsX FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfLA en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start YsX(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YAT en z _ _ _(fun x=>YfWq s x ev rec hp0)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YfWr s x y ev rec hp0));[|exact Run|exact Good].
intros y o Body Flow;apply(YfWt start s(set_locals FEMPTY(dec_clock en))y ev rec hp0 o Cs Inside M Fr Gap Low Sx Buf Arena Ptr Rdy(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Body);destruct o;exact Flow||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YfMJ)by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yjt)by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K0&Words);split;[exact(YiU z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YYP entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Yvn entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YiU u t ev rec(f_equal(@Yx HostMemory.HostMemory)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+intros a Fa Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
pose proof Arena as(hp1&fp1&sp1& (Ptr1&_&_) & (_&High&_));unfold Yn in Ptr;rewrite Ptr in Ptr1;injection Ptr1 as<-.
exact(eq_trans(Wu a ltac:(lia))(Words a Fa Small)).
Qed.
Theorem YfX0 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 32)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YaE s ev rec ->Yad s ev ->YZ s ->Y7Y s ->evaluate(Yz,s)=(None,t) ->YdX s t ev rec.
Proof.
intros D start Root Fetch M Fr Gap Rlo Sx Buf Arena Rdy Call;set(en:=Ya2 s(n2w 32)).
pose proof(Yjn _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(Y7D s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct YfWw as(cost&R);pose proof YfWv as Fn.
pose proof(YH3 _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yx4 _ _ Fn)as Lookup.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_keccak")[]YsX FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfLA en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start YsX(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YAT en z _ _ _(fun x=>YdX s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YsT s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfWu start s(set_locals FEMPTY(dec_clock en))y ev rec o Cs Inside M Fr Gap Rlo Buf Arena Rdy(conj Sx(fun _ _=>eq_refl))Body);destruct o;exact Flow||contradiction.
Qed.
End Qnd.
Module QbFN.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qah Qgr QmN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qot.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap Qaa QZ Qgk QaG QaH QJ Qaf Qa3 FrameIterationWork QaP Qab QaA Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qfx Qap Qaa FrameIterationWork Qaj Qbc.
Import Parameters.
Import Qbp Qaq QaX Qcs Qef.
Import SourceSemantics.
Import Qah Qaw.
Local Opaque guestAst.
Import Q1E Qah Qaw QQ QbCl QbCq QbCu QbD QbCt Qar Qbv QfW.
Import HostMemory.
Import QrV QbK Qaq QbD0 QBV Qs6.
Import lemmas.
Import Qqf QbD6 Qjy QaZ Qarr Qbv Qee.
Import Qe0 SiteTracker.
Import QbDD QbDC Qa3 Qae Qeu Qvq Qr7 Qad Qaf QbDE Qbo Qes QbI QaQ QU8.
Import QbEk QbEm QbD9 Qa4.
  Theorem mcopy_record_word {F}(en u:state 64 F)q args(ev rec mem cur cap gas height hp addr tp:word 64):mapped en ->YH ev ->YF en ev ->Yl en ev 16=Word height ->Yl en ev 24=Word mem ->Yl en ev 32=Word cur ->Yl en ev 40=Word cap ->Yl en ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->Yn en hp ->w2n hp<=scratchStart ->lreach(Yh guestFn_op_mcopy)en q u ->YJ q(strlit "memcpy")args ->Yad u ev ->Yhs u ev ->FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord tp) ->w2n tp<=w2n rec ->scratchStart<=w2n rec -> (w2n addr+8<=w2n hp \/w2n rec<=w2n addr) ->YdN8 u args addr.
Proof.
intros M Fr Ev H B L C G Gas Al Lim Hp High At Site(fp&Fp&Lo&Size&End) (base&sp&capacity&f&top&_&_&_&_&_&_&_&T&Fp' &_&Order&Upper)Tp Tr Rlo Side.
rewrite Tp in T;injection T as<-.
rewrite Fp in Fp';injection Fp' as<-.
destruct(YfUG en u q args ev mem cur cap gas height hp M Fr Ev H B L C G Gas Al Lim Hp High At Site)as(dst&sz&A&_& [ (-> &Ext) |(buf&off&len& -> &Pb&Pl&Paid)]).
- intros d src n Args;destruct(A _ _ _ Args)as(-> & ->).
destruct Fr as(Floor&Room&_);change scratchStart with 2952790016 in*;change scratchEnd with 2965299200 in*.
change(dimword 64)with 18446744073709551616;split;[lia|split;[lia|lia]].
- unfold load_table in Lo,Size,End;unfold Yl in Pb,Pl;rewrite Pb in Lo,End;rewrite Pl in Size.
cbn[theWord]in Lo,End,Size;intros d src n Args;destruct(A _ _ _ Args)as(-> & ->).
destruct Fr as(Floor&Room&_);change scratchEnd with 2965299200 in Room.
assert(Add:w2n(buf+off)%w=w2n buf+w2n off).
{ rewrite<-(n2w_w2n off)at 1;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
rewrite Add.
change(dimword 64)with 18446744073709551616;split;[lia|split;[lia|lia]].
Qed.
  Section RecordScope.
Context {F:Type} (s:state 64 F) (ev rec hp tp:word 64).
Hypothesis M:mapped s.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Tp:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord tp).
Definition mcopy_record_addr(a:word 64):=w2n a+8<=w2n hp \/w2n rec<=w2n a.
Hypothesis Avoid:forall q args x,reached YS5 s q x ->YfJy q=true ->YJ q(strlit "memcpy")args ->YjK x ev rec ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord tp) ->forall a,mcopy_record_addr a ->YdN8 x args a.
Theorem temporary_record_cell t r addr:evaluate(YS5,s)=(r,t) ->YaX r ->YjK s ev rec ->mcopy_record_addr addr ->memory t addr=memory s addr.
Proof.
intros Run Flow Live Protect.
set(P:=fun x:state 64 F=>YjK x ev rec/\(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord tp) /\memory x addr=memory s addr)).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _(Bx&Sx&Ax);split;[exact(Yt5 x y ev rec Eq Bx)|split;[rewrite(f_equal snd Eq:globals y=globals x);exact Sx|rewrite(f_equal fst Eq:memory y=memory x);exact Ax]]. }
assert(C:forall st g argv,YfJt g=true ->YJ st g argv ->YcR YS5 s P st g argv).
{ intros st g argv Built Here x b ls rt o y At(Bx&Sx&Ax)En Body Good.
pose proof(YN _ _(proj1 M)_ _ At)as Cx;destruct En as(vs&_&Found&_);rewrite Cx in Found.
split;[exact(YfJv(set_locals ls(dec_clock x))y g vs b ls rt o ev rec Built Cx Found Body Good(Yt5 x _ ev rec eq_refl Bx))|].
destruct(YfJu _ Built)as(Read&Noerr&Keys).
split;[rewrite(YbM(strlit "scratch_ptr")7 g((proj1(forallb_forall _ _))Keys(strlit "scratch_ptr")ltac:(cbn;tauto))vs b ls rt Found(set_locals ls(dec_clock x))y o Cx Body);exact Sx|].
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
- transitivity(memory x addr);[|exact Ax];exact(YdWK b(set_locals ls(dec_clock x)) (Yjx addr(memory x addr))6 Cx g vs b ls rt Read Found _ y rv(reached_root _ _)Body eq_refl).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(YkU 6 g Noerr vs b ls rt Found(set_locals ls(dec_clock x))y ex Cx Body). }
assert(Special:forall q,YfJy q=true ->Yez YS5 s P q).
{ intros q Check x o y At(Bx&Sx&Ax)Body Good;destruct(YfJz q Check)as(args&Eq);subst q.
pose proof(YN _ _(proj1 M)_ _ At)as Cx.
assert(Normal:normal_or_return o).
{ destruct o as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(Ylq _(YkU 6) (panLang.Call(Some(None,None))(strlit "memcpy")args)ltac:(vm_compute;reflexivity)x y _ Cx Body). }
destruct(YbP _ _ _ _ _ Body Normal)as(_&_&_&_&_&_&_&_&_& -> &_).
destruct(call_none _ _ _ _ Body)as(b&ls&rt&rv&out&En&Copy& ->).
assert(Keep:forall a,mcopy_record_addr a ->memory out a=memory x a).
{ intros a Region;exact(QbI.Yh0 b(set_locals ls(dec_clock x))a Cx(YdN9 x args b ls rt a Cx En(Avoid _ args x At Check(conj eq_refl eq_refl)Bx Sx a Region)) (_,set_locals ls(dec_clock x))(reached_root _ _)(QbI.checked_callee _ _ _ _ _ _ Cx En)_ out Copy). }
assert(Gm:globals out=globals x).
{ destruct En as(vs&_&Found&_).
assert(Sig:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Sig Found)as ->;exact(YOW(set_locals ls(dec_clock x))out _ Cx Copy). }
split;[|split;[change(FLOOKUP(globals out)(strlit "scratch_ptr")=Some(ValWord tp));rewrite Gm;exact Sx|exact(eq_trans(Keep addr Protect)Ax)]].
apply(YfJs x _ ev rec);[| |exact Bx].
- intros key _;destruct En as(vs&_&Found&_).
assert(Sig:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Sig Found)as ->;change(FLOOKUP(globals out)key=FLOOKUP(globals x)key);rewrite(YOW(set_locals ls(dec_clock x))out _ Cx Copy);reflexivity.
- intros off Fit;apply Keep;right;rewrite Yq by(pose proof(proj1(proj2 Fr));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia. }
exact(proj2(proj2(YCA YS5 s P T _(Yqm _ _ P T YfJt C M 5)M YfJy Special YS5 temporary_heap_effects s r t(reached_root _ _) (conj Live(conj Tp eq_refl))Run Flow))).
Qed.
End RecordScope.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qah Qgr QmN Qot.
Import QG QT QN QQ QZ Qgk QaG QaH QJ Qaf Qa3 QaP Qab QaA Qak.
Import QaF Qfx Qap Qaa FrameIterationWork Qaj Qbc.
Import Parameters.
Import Qbp Qaq QaX Qcs Qef.
Import SourceSemantics.
Import Q1E Qah Qaw QQ QbCl QbCq QbCu QbD QbCt Qar QfW QrV QbK Qaq QbD0 QBV Qs6 Qqf QbD6 Qjy QaZ Qarr Qbv Qee.
Import Qe0 SiteTracker.
Import QbDD QbD9 QbDC Qa3 Qae Qeu Qvq Qr7 Qad Qaf QbEk Ql5 Qhq Qmb QbDE QbEo QbEp Qqb Qgp Qfp QVS.
Import QT QN Qa4 QbI Qbc QaQ Qap Qaa QZ QaG QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal Qae Qad.
Import QdT QZ Qaa Qfx Qak QbK Qaq Qaf QaF Qbo Qaj Qes Qbe Qa7.
Import SourceSemantics.
Import QaZ Qdx Qfx Qa7 QEx Qvj QwK Qkz Qa2 Qbu QPT Qgp Qj5 QeY Qbp QG Qaf Qaw QaP Qah Qar Qa3 QR7 QbK Qfp Qkh.
Import QT QN Qa4 QbI Qbc QaQ Qap Qaa QZ QaG QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby Qae Qad QdT Qfx Qak QbK Qaq QaF Qbo Qaj.
Import QbI ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx QVS Qkh Qfp QwK Qmb QBV QN QT Qaa QZ Qap QQ QbD Qes Qbv Qar Qa7 QaG Qgp Qvj Qbe Qa2 Qarr QJ Qaf QrV.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qah Qgr QmN Qot.
Import QG QT QN QQ QZ Qgk QaG QaH QJ Qaf Qa3 QaP Qab QaA Qak.
Import QaF Qfx Qap Qaa FrameIterationWork Qaj Qbc.
Import Parameters.
Import Qbp Qaq QaX Qcs Qef.
Import SourceSemantics.
Import Q1E Qah Qaw QQ QbCq QbCu QbD QbCt Qar Qbv QfW QrV QbK Qaq QbCW QBV Qqb QbCl.
Import QbD0 Qs6 Qes Qa4 ProtectedGlobal.
Import Parameters.
Import QT QN QJ Qap Qaa Qeu Qr7 QbD QaG QQ Qbv.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qah Qgr QmN Qot.
Import QG QT QN QQ QZ Qgk QaG QaH QJ Qaf Qa3 QaP Qab QaA Qak.
Import QaF Qfx Qap Qaa FrameIterationWork Qaj Qbc.
Import Parameters.
Import Qbp Qaq QaX Qcs Qef.
Import SourceSemantics.
Import Q1E QbCl QbCq QbCu QbD QbCt QfW QrV QbK QbD0 QBV Qs6 Qqf QbD6 Qjy QaZ Qarr Qbv Qee.
Import Qe0 SiteTracker.
Import Qhq Qr7 Qeu QbDl Qqb QVS QBh QfB QV8 Qmi Qgb Qey QdM QeY Qbu.
Import QN QT QJ Qaf QaM Qdc ProtectedGlobal.
Import QQ QaX Qae Qad Qaq Qah QaT QG Qaw QZ Qaa Qak Qaj QhI Qan QaA Qar QbY Qab Qat QfS Qa9 Qbe Qau QaR Qmb QbDe.
Import SourceSemantics.
Import Qhq QbDp QXc.
Import list.
Import alist.
Import extra.
Local Opaque Yi guestAst evaluate dispatcher.
Import QVS QBh QfB QV8 Qmi Qgb Qey QdM QeY Qbu.
Import QN QT QJ Qaf QaM Qdc ProtectedGlobal.
Import QQ QaX Qae Qad Qaq Qah QaT QG Qaw QZ Qaa Qak Qaj QhI Qan QaA Qar QbY Qab Qat QfS Qa9 Qbe Qau QaR Qmb QbDe.
Import SourceSemantics.
Import Qhq QbEY Qnf QYS Qnd QbFL QbFM Qaw Qan.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem YfX1 input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 32)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yad a ev ->YZ a ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Root Fetch M N Live C Buf Arena Call.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YQH input ctxt s0 k a D Root)as(bsg&Bg&Fbs);rewrite Bs in Bg;injection Bg as<-.
assert(Rdy:Y7Y a).
{ split;[|intros h H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-;lia].
apply(YG8 start a Yz(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))); [unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity|vm_compute;reflexivity|exact Root]. }
destruct(YfWy input ctxt s0 k a out ev rec l D Root Fetch M Fe Gap Low Buf Arena(conj Sx(conj Pl L88))Rdy Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfWz input ctxt s0 k a out ev rec hp D Root Fetch M Fe Low Gap Sx Buf Arena Hp Rdy Call)as(_&Keys&Wint).
pose proof(proj2(YfX0 input ctxt s0 k a out ev rec D Root Fetch M Fe Gap Low Sx Buf Arena Rdy Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YvG a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->YeY a p b len ->forall x,YD b len x ->w2n bs+72<=w2n x/\w2n x+8<=w2n hp).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YEa a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YfC a ev rec Act)|exact(YfC a p r(Tl p r I))]).
destruct(YJt a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
unfold YD in Cw;split;lia. }
apply(YV8 a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YAd a ev rec hp x(YfC a ev rec Act)Fe Hp A)as[X|X].
+destruct(YLi a ev rec hp x(YfC a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x ltac:(lia)S2).
+pose proof(YVg a ev rec base(w2n cap)hp(YfC a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfM9 ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YT7 ->Ymy(w2n ev+i)8 x).
{ intros i I;unfold Ymy;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(YfWx input ctxt s0 k a out ev rec x D Root Fetch M Fe Gap Low Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj(Ba x Bm)eq_refl))Rdy Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x ltac:(lia)S2).
Qed.
Theorem YfX2 input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 32)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yad a ev ->YZ a ->evaluate(Yz,a)=(None,out) -> (exists P,Y7 a bs tx msg fence first P/\P(n2w 88)(w2n bs+80-88)) ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Ycx out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Root Fetch M N Live Buf Arena Call(P&Rp&Pfx)C.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YQH input ctxt s0 k a D Root)as(bsg&Bg&Fbs);rewrite Bs in Bg;injection Bg as<-.
assert(Rdy:Y7Y a).
{ split;[|intros h H;unfold Yn in H,Hp0;rewrite Hp0 in H;injection H as<-;lia].
apply(YG8 start a Yz(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))); [unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity|vm_compute;reflexivity|exact Root]. }
destruct(YfWz input ctxt s0 k a out ev rec hp0 D Root Fetch M Fe Low Gap Sx Buf Arena Hp0 Rdy Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
apply(YfMT a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(YfSu a out bs tx msg fence first owns P(w2n YG)Ro Rp Pfx Fbs); [apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be|].
intros hp Hp x X Y;unfold Yn in Hp,Hp0;rewrite Hp0 in Hp;injection Hp as<-;exact(Wint x X Y).
- exact(proj2(YfX0 input ctxt s0 k a out ev rec D Root Fetch M Fe Gap Low Sx Buf Arena Rdy Call)).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
assert(Out:forall i,List.In i YT7 ->Ymy(w2n ev+i)8 x).
{ intros i I;unfold Ymy;cbn in I;destruct Wx as[Wx|Wx];repeat destruct I as[<-|I];try contradiction;lia. }
exact(YfWx input ctxt s0 k a out ev rec x D Root Fetch M Fe Gap Low Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj Ba eq_refl))Rdy Call).
- exact C.
Qed.
  End QbFN.
Module Q6B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap Qaa QaG QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam Qaa QaF Qay Qao.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qkh.
Import QbS QEx Qkz QPT Qj5 QaP Qa3 QR7.
Import QT QN Qbc QaQ Qap QaG QeG QaH QJ Qab.
Import Qby ProtectedGlobal.
Import Qam Qaa QaF Qao Qa7 QwK.
Import Qbe.
Import FrameIterationWork Qcm QmM QDP.
Import Qhb QBh Qbu QdM.
Import QbEN QKN Qgp Qar QbJ Qa2 Qhh Qvj Qbp QQ Qay QCW Qey QoY.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition Yw9 {F}(start s:state 64 F)bs tx msg fence first:=Yv2 start s/\ forall ev rec tail,YaC s ev rec tail ->Ycx s bs tx msg fence first((ev,rec)::tail).
Lemma YfX3 {F}(start s:state 64 F)bs tx msg fence first:Yw9 start s bs tx msg fence first ->Yw9 start(dec_clock s)bs tx msg fence first.
Proof.
intros(P&C);split;[exact(YfRe start s P)|].
intros ev rec tail(E&R&Ch).
apply(Yib s(dec_clock s)_ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl).
exact(C ev rec tail(conj E(conj R(Yhj(dec_clock s)s ev rec _ eq_refl Ch)))).
Qed.
  Import Qcm.
    Import QDv Qhh QKN FrameIterationWork QdM Qar QmM.
  Theorem YfX4 {F}(start s t:state 64 F)k bs tx msg fence first:mapped s ->Yw9 start s bs tx msg fence first ->YZ s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k -> (YfEW s t k ->Yw9 start t bs tx msg fence first) ->Yw9 start t bs tx msg fence first.
Proof.
intros M(P&CR)Arena Run Work Rest.
split;[exact(YfRf start s t k M P Arena Run Work(fun O=>proj1(Rest O)))|].
pose proof P as(B&X).
pose proof B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(CR ev rec tail(conj Ev(conj Cur Spill)))as Cs.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YfEX s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next&Keep)];[exact(proj2(Rest Other))|].
destruct(YZa start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp&_).
destruct(Ym9 s t k(proj1 M)Run Work)as[Finish|(pc&u&b&j&Pc&Fetch&Call&Grade&End&Cost)]; [exact(proj2(Rest(or_introl Finish)))|].
destruct(YrB(w2n b))eqn:Cb;[|exact(proj2(Rest(or_intror(ex_intro _ pc(ex_intro _ b(conj Pc(conj Fetch Cb)))))))].
set(en:=Ybp(YaZ s)pc)in*.
pose proof Arena as(hp&fp&sp& (Hp&_) &_&Hi&_).
assert(Men:mapped en)by exact M.
assert(Xen:xinv ev rec tail l en)by exact(YfR s en root stack ev rec tail l Nest eq_refl eq_refl Xs).
assert(Cen:Ycx en bs tx msg fence first((ev,rec)::tail))by exact(Yib s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Cs).
pose proof(YfLG en u root stack ev rec tail l hp b bs tx msg fence first Cb Fetch Men Nest Hp Hi Xen Call Cen)as Cu.
assert(Ct:Ycx t bs tx msg fence first((ev,rec)::tail))by exact(Yib u t _ _ _ _ _ _(f_equal(@memory 64 F)End)(f_equal(@globals 64 F)End)(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)Cu).
intros ev' rec' tail'(E&R&C).
pose proof(proj1 Next)as(Et&Crt&_).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(YmQ t ev rec _ Sp _ C)as Eq;injection Eq as<-.
exact Ct.
Qed.
  Import Qfp.
  Import QDP QbEN Qgp QbEV.
  Theorem YfX5 {F}(start s t:state 64 F)ev rec tail l bs tx msg fence first:Yw9 start s bs tx msg fence first ->YaC s ev rec tail ->clock t<=clock s ->Yeu s t ev rec ->xinv ev rec tail l t ->Ycx t bs tx msg fence first((ev,rec)::tail) ->Yw9 start t bs tx msg fence first.
Proof.
intros((B&X) &CR)Cs Time Obs Xt Ct.
pose proof B as(ev0&rec0&tail0&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof Cs as(E&R&C).
destruct(proj1 Live)as(V&Cur&_);unfold YF in V;rewrite E in V;injection V as<-;rewrite R in Cur;injection Cur as<-.
pose proof(YmQ s ev rec _ Spill _ C)as Eq;injection Eq as ->.
destruct(X ev rec tail Cs)as(_&Pk).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n ev+280<=w2n a ->memory t a=memory s a)by(intros a A;apply Obs;split;[right;exact A|intro Ea;subst a;rewrite R32 in A;lia]).
destruct(YZa start s t root stack ev rec tail Nest Spill Launch Time Obs)as(Sp&La).
assert(Bt:parked_banks(memory t)tail=true)by(rewrite(YfEb s t root stack ev rec tail Nest High);exact Banks).
destruct(X ev rec tail Cs)as((l0&Xs) &_).
pose proof Xs as(_&(_&Tl&_) &_).
pose proof(YfRb s t root stack ev rec tail Nest Tl Pk High)as Pt.
pose proof Xt as(St&_).
pose proof(proj1 St)as(Et&Crt&_).
assert(Ct':YaC t ev rec tail)by exact(conj Et(conj Crt Sp)).
split;[split|].
- exists ev,rec,tail,root,stack;split;[exact St|split;[exact Nest|split;[exact Sp|split;[exact La|exact Bt]]]].
- intros ev' rec' tail'(E' &R' &C').
unfold YF in Et;rewrite Et in E';injection E' as<-;rewrite Crt in R';injection R' as<-.
pose proof(YmQ t ev rec _ Sp _ C')as Eq2;injection Eq2 as<-.
exact(conj(ex_intro _ l Xt)Pt).
- exact(YfS5 t ev rec tail bs tx msg fence first Ct Ct').
Qed.
  Import Qa3.
Definition YfX6 {F}(s t:state 64 F)k:=YbS s t k \/exists pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ YrB(w2n b)=false/\w2n b<>86/\w2n b<>87/\w2n b<>53.
  Import QbCW.
Definition YfX7:list N:=[4;5;6;7;9].
Definition YfX8 {F}(s t:state 64 F)k:=YbS s t k \/exists pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ YrB(w2n b)=false/\w2n b<>86/\w2n b<>87/\w2n b<>53/\~List.In(w2n b)YfX7.
  Import Q1E.
  Definition YfX9 {F}(s t:state 64 F)k:=YbS s t k \/exists pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ YrB(w2n b)=false/\w2n b<>86/\w2n b<>87/\w2n b<>53/\~List.In(w2n b)YfX7/\w2n b<>64/\w2n b<>92.
  Import Qar.
Definition after_mload_cases {F}(s t:state 64 F)k:=YbS s t k \/exists pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ YrB(w2n b)=false/\w2n b<>86/\w2n b<>87/\w2n b<>53/\~List.In(w2n b)YfX7/\w2n b<>64/\w2n b<>92/\w2n b<>81.
      Import QfW.
Definition YfXA {F}(rev:bool)(s:state 64 F):=exists pc,eval s(Ybc(strlit "ev")0)=Some pc/\eval(Ybp(YaZ s)pc)Yar=Some(ValWord(n2w(YN4 rev))).
  Import Ql5.
  Import QXc.
      Import SiteTracker Qab.
  End Q6B.
Module QtB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qam Qap Qab Qax QdH QZ QaK.
Import asm.
Import QaO QmZ QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qae Qad Qbe QaK QaO Qam QU Qap QZ Qa7 Qaa QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QaZ.
Import QQ Qab Q4b QaS Qac QP5.
Import SourceAllocation.
Import QE1 QfB Qs7 Qbu QV8 Qa2 QwM Qgb Qb1.
Import QT QN QU Qcf Qa4 Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QZ Qfx Qgu Qak QbK Qaq Qbk Qac QbQ Qbo QEx Qa2 Qvj QwK Qfa Qar QmC Qaa Qaj QaK QaO Qbr Qwd QV8 QfB Qgb Qs7 Qbu QwM QaS Qae Qad Qa4 Qb1 QaV QaG Qgp QBh Qkh Qey.
Open Scope N_scope.
Import Qzh Qey QfB.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.
Import QV0 Qkh QBh QX4 QdM QbK Qs7 Q4p QAB.
Local Opaque Yi guestAst evaluate.
Import ProtectedGlobal Q4p QAB.
Import Qg2 QdU Qar QdM QBh QX4 Qs7 QfB.
Import Qa4 Qcf QrV Qad Qax Qmv Qe0 Qbf QbK QQ QBV Qjy SiteTracker Qbo Qaj QO8 Qgp Qvj QeY QAb Qhq Qqb.
Import Qi9 Qaa QbD Qfx Qac Ql5 QwK Qb1.
Import SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import QoY Qgp Qab Qzh Qey.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbEC Q7k Qlk QC7 Qbv Qwd.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YfXB {F}(s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev -> (forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty";"scratch_ptr";"frame_mem_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall i,List.In i[8;16;232] ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w) -> (forall off,off<64 ->memory t(rec+n2w off)%w=memory s(rec+n2w off)%w) ->YaE s ev rec ->YaE t ev rec.
Proof.
intros(Lo&Roof&_)Gap Kg Mev Mrec((V&C&B&Stack) &Bank&Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,List.In i[8;16;232] ->Yl t ev i=Yl s ev i)by(intros i Small;unfold Yl;apply Mev;exact Small).
assert(Gev:FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev"))by(apply Kg;cbn;tauto).
assert(Gcur:FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont"))by(apply Kg;cbn;tauto).
assert(Gemp:FLOOKUP(globals t)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty"))by(apply Kg;cbn;tauto).
assert(Gsp:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr"))by(apply Kg;cbn;tauto).
assert(Gfp:FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr"))by(apply Kg;cbn;tauto).
split;[|split].
- split;[unfold YF;now rewrite Gev|split;[now rewrite Gcur|split;[unfold empty_word in*;now rewrite Gemp|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by(cbn;tauto);rewrite Gsp,Gfp;exact Facts.
- destruct Bank as(base&cap&top&Facts);exists base,cap,top;rewrite(Upper 8 ltac:(cbn;tauto)),(Upper 232 ltac:(cbn;tauto)),Gsp;exact Facts.
- destruct Packet as(ev' &rec' &E&R&Fr&Bound&G&Valid).
unfold YF in V,E;rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
exists ev,rec;unfold YF;rewrite Gev,Gcur;split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->Yl t rec off=Yl s rec off)by(intros off Small;unfold Yl;apply Mrec;exact Small).
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold load_table in*.
change(Y2n(theWord(Yl t rec 48))(theWord(Yl t rec 56))=true);now rewrite !K by lia.
Qed.
  Lemma YfXC {F}(s u:state 64 F)root stack ev rec tail bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->YvQ s ev rec tail ->globals u=globals s ->memaddrs u=memaddrs s ->be u=be s -> (forall a,w2n a+8<=scratchStart ->memory u a=memory s a) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall tab,Yl s p 136=panSem.Word tab ->memory u(p+n2w 136)%w=memory s(p+n2w 136)%w/\forall i,List.In i[32;40;48;80] ->memory u(tab+n2w i)%w=memory s(tab+n2w i)%w) ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ycx u bs tx msg fence first((ev,rec)::tail).
Proof.
intros N Ps G Dom Be Low Five(owns&Rt&Res).
pose proof Rt as(h&_&_&_&H&Ah&Hi&_).
change(w2n Yy)with scratchStart in Hi.
exists owns;split.
- apply(YHm s u bs tx msg fence first h h owns Rt H); [unfold Yn in*;rewrite G;exact H|exact Ah|change scratchStart with(w2n Yy)in Hi;lia|rewrite G;reflexivity|rewrite G;reflexivity|exact Dom|exact Be|].
intros a A;apply Low;lia.
- intros p r I b len Seg.
pose proof Ps as(Act&Tl&_).
assert(Pk:YcG s p r)by(destruct I as[E|I];[injection E as<- <-;exact Act|exact(Tl p r I)]).
destruct Pk as(tab&keys&nodes&ord&cap&size&stride&P136&_).
destruct(Five p r I tab P136)as(K136&Kh).
exact(Res p r I b len(YDb s u p tab b len P136 K136 Kh Seg)).
Qed.
Import Qcf QaK QaO QJn Qa5z Qa4 Qbr Qco Qgu Qfx QbEF QvD QsU Q4p QO8.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YfXD {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,(forall i,List.In i Ykg ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yeu o s ev rec ->xinv ev rec tail l t/\Ycx t bs tx msg fence first((ev,rec)::tail) /\Yeu o t ev rec.
Proof.
intros N Gl Dom Be Keep(Sx&Px&Plx&L88)Cs Os.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YcS s ev rec Sx)as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a).
{ intros a A;apply Keep;intros i I E;subst a.
assert(Ii:i<=216)by(cbn in I;intuition lia).
destruct A as[A|[A|(j&J&E)]];[rewrite Off in A by lia;lia|rewrite Off in A by lia;lia|].
apply(f_equal(@w2n 64))in E;rewrite !Off in E by(cbn in J;intuition lia);cbn in I,J;intuition lia. }
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Xt:xinv ev rec tail l t).
{ split;[|split].
- apply(YfXB s t ev rec Fe Gap);[intros k _;rewrite Gl;reflexivity|intros i I;apply Kp;right;right;exists i;split;[cbn in*;intuition|reflexivity]|intros off O;apply Kp;left;rewrite Ro by lia;lia|exact Sx].
- destruct(YUC s ev rec tail Px)as(hp&Hp).
pose proof Px as(Act&Tl&_).
apply(YV8 s t root stack ev rec tail hp N Px Hp Dom).
+intros low L;unfold YaJ in*;rewrite Gl;exact L.
+intros a A;apply Kp.
destruct(Yf9V s ev rec hp a(YfC s ev rec Act)Fe Hp A)as[X|[X|[->| ->]]]; [left;lia|left;exact(proj2 X)|right;right;exists 88;split;[cbn;tauto|reflexivity]|right;right;exists 136;split;[cbn;tauto|reflexivity]].
+intros a A;apply Kp;right;left;exact A.
+intros pp q b len In Rs a Cw.
destruct(YJt s pp q b len a(YfC s pp q(Tl pp q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yy)with scratchStart in Hb.
apply Kp;left;lia.
- split;[intros b0 c0 B0 C0;apply Plx;unfold Yl in*;[rewrite<-(Kp(ev+n2w 8)%w ltac:(right;right;exists 8;split;[cbn;tauto|reflexivity]));exact B0|rewrite<-(Kp(ev+n2w 232)%w ltac:(right;right;exists 232;split;[cbn;tauto|reflexivity]));exact C0]|].
unfold Yl in*;rewrite(Kp(ev+n2w 88)%w ltac:(right;right;exists 88;split;[cbn;tauto|reflexivity]));exact L88. }
split;[exact Xt|split].
- apply(YfXC s t root stack ev rec tail bs tx msg fence first N Px Gl Dom Be);[intros a A;apply Kp;left;lia| |exact Cs].
intros pp q I tab T.
destruct I as[E|I].
+injection E as E1 E2;subst pp q.
pose proof Px as(Act&_).
pose proof Act as(tab0&keys&nodes&ord&cp&size&stride&P136&_&Order&_).
rewrite T in P136;injection P136 as<-.
pose proof Order as(O1&O2&O3&O4&O5).
split;[apply Kp;right;right;exists 136;split;[cbn;tauto|reflexivity]|].
intros i Ii;apply Kp;left;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+destruct(Ymh _ _ _ _ _ N pp q I)as(Above&Frq).
pose proof Px as(_&Tl&_).
pose proof(YfC s pp q(Tl pp q I))as(tq&ok&on&oo&oc&sz&st&Q136&_&Oq&_&Rq&_).
rewrite T in Q136;injection Q136 as<-.
pose proof Oq as(Q1&Q2&Q3&Q4&Q5).
pose proof Frq as(_&Roofq&_);change scratchEnd with 2965299200 in Roofq.
split;[apply Kp;right;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;apply Kp;right;left;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
- intros a A;rewrite Kp;[exact(Os a A)|].
destruct A as([(off&L& ->)|Hi] &_);[left;rewrite Ro by lia;lia|right;left;exact Hi].
Qed.
Import Qbk.
Local Opaque Yi guestAst evaluate dispatcher.
Definition rj_inv {F}(o:state 64 F)ev rec tail l bs tx msg fence first(x:state 64 F):=xinv ev rec tail l x/\Ycx x bs tx msg fence first((ev,rec)::tail) /\Yeu o x ev rec.
Lemma YXN {F}(o x y:state 64 F)root stack ev rec tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->rj_inv o ev rec tail l bs tx msg fence first x ->rj_inv o ev rec tail l bs tx msg fence first y.
Proof.
intros N E D B(Lx&Cx&Ox);split;[exact(YfR x y root stack ev rec tail l N E D Lx)|split].
- exact(Yib x y _ _ _ _ _ _(f_equal fst E)(f_equal snd E)D B Cx).
- intros a A;rewrite(f_equal fst E:memory y=memory x);exact(Ox a A).
Qed.
Lemma YfXE {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first a e:YwN Ykg a e=true ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->evaluate(panLang.Store a e,s)=(None,t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros Safe N(Lx&Cx&Ox)Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| |]|]eqn:A,(eval s e)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YB8 _ _ _ s ev dst v Safe(proj1(proj1(proj1 Lx)))A V)as(i&scalar&In& -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YfXD s t o root stack ev rec tail l bs tx msg fence first N(proj2(Ybr _ _ _ _ Run))D B(fun addr Away=>proj2(proj2(YbT _ _ _ _ _ _ A V Run))addr(Away i In))Lx Cx Ox).
Qed.
Lemma YfXF {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first:mapped s ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->evaluate(YqQ,s)=(None,t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M N(Lx&Cx&Ox)Run;pose proof(proj1(proj1(proj1 Lx)))as Ev.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbU k _(YbM k 3)(YqQ)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(YfXD s t o root stack ev rec tail l bs tx msg fence first N Gl D B);[|exact Lx|exact Cx|exact Ox].
rewrite evaluate_eqn in Run;cbn[YqQ evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YYa s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycr s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(YayZ entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybx entry ev 64)(Ybx entry ev 72)(Ybx entry ev 192)Call)as(_&_&_&Other).
intros addr Away;apply Other;apply Away;cbn[Ykg List.In];auto 8.
Qed.
Lemma YfXG {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first r:mapped s ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->evaluate(YLr,s)=(r,t) ->YaX r ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M N Qs Run Flow.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
set(Q:=rj_inv o ev rec tail l bs tx msg fence first).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E D B;exact(YXN o x y root stack ev rec tail l bs tx msg fence first N E D B)).
assert(Calls:forall site f args,YcN f=true ->YJ site f args ->YcR YLr s Q site f args).
{ intros site f args Se Here x p ls rt r0 z At(Lx&Cx&Ox)Enter Body Fl.
destruct(YfHY YLr s root stack ev rec tail l bs tx msg fence first M N site f args Se Here x p ls rt r0 z At(conj Lx Cx)Enter Body Fl)as(Lz&Cz).
destruct(Yli YLr s o ev rec site f args M Fr Gap Se Here x p ls rt r0 z At(conj(proj1 Lx)Ox)Enter Body Fl)as(_&Oz).
exact(conj Lz(conj Cz Oz)). }
exact(YvW YLr s Q Transfer _(Yqm YLr s Q Transfer YcN Calls M 2)M YLr reject_push_effect s r t(reached_root _ _)Qs Run Flow).
Qed.
Import QaB.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YfXH {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first rv:mapped s ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->evaluate(YTn,s)=(Some(panSem.Return rv),t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M N Is Run;rewrite reject_refund_shape in Run.
destruct(YaG(Ywf 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaG(Ywf 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaG YqQ _ _ _ _ eq_refl End)as(w&Cond&Push).
pose proof(YfXE s u o root stack ev rec tail l bs tx msg fence first(YfP(strlit "ev")64)(Op Add[Ybc(strlit "ev")64;Var Local(strlit "gas")])eq_refl N Is A)as Iu.
pose proof(YfXE u v o root stack ev rec tail l bs tx msg fence first(YfP(strlit "ev")72)(Op Add[Ybc(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl N Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(YfXF v w o root stack ev rec tail l bs tx msg fence first Mv N Iv Cond)as Iw.
exact(YfXG w t o root stack ev rec tail l bs tx msg fence first _(YI _ _ _ _ Cond Mv)N Iw Push Logic.I).
Qed.
  Theorem YfXI {F}(s t:state 64 F)root stack ev rec tail l bs tx msg fence first flag:mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->flag=ValWord(n2w 0) /\rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros M N Lx Cs Run Reject.
pose proof(proj1(proj1 Lx))as(Ev&Cur& (empty&Empty) &Placed).
destruct(YfRH s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero&u&last&At&Branch&End&Gl&Mem).
split;[exact Zero|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:rj_inv s ev rec tail l bs tx msg fence first u).
{ apply(YfXD s u s root stack ev rec tail l bs tx msg fence first N Gl); [now rewrite(proj2 Mu),(proj2 M)|exact(Qbk.reached_byte_order _ _ _ _ At)| |exact Lx|exact Cs|intros a _;reflexivity].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykg List.In]in*;tauto. }
pose proof(YfXH u last s root stack ev rec tail l bs tx msg fence first flag Mu N Iu Branch)as Il.
apply(YXN s last t root stack ev rec tail l bs tx msg fence first N); [unfold Yx;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity|exact(f_equal(@memaddrs 64 F)End)|exact(f_equal(@be 64 F)End)|exact Il].
Qed.
  Lemma YuY {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first stmt fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->evaluate(stmt,s)=(r,t) ->YaX r ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros Check M N Qs Run Flow.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
set(Q:=rj_inv o ev rec tail l bs tx msg fence first).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E D B;exact(YXN o x y root stack ev rec tail l bs tx msg fence first N E D B)).
assert(Calls:forall site f args,YcN f=true ->YJ site f args ->YcR stmt s Q site f args).
{ intros site f args Se Here x p ls rt r0 z At(Lx&Cx&Ox)Enter Body Fl.
destruct(YfHY stmt s root stack ev rec tail l bs tx msg fence first M N site f args Se Here x p ls rt r0 z At(conj Lx Cx)Enter Body Fl)as(Lz&Cz).
destruct(Yli stmt s o ev rec site f args M Fr Gap Se Here x p ls rt r0 z At(conj(proj1 Lx)Ox)Enter Body Fl)as(_&Oz).
exact(conj Lz(conj Cz Oz)). }
exact(YvW stmt s Q Transfer _(Yqm stmt s Q Transfer YcN Calls M fuel)M stmt Check s r t(reached_root _ _)Qs Run Flow).
Qed.
Import QAB QdU Qar QbD QBV QjM QlI QrZ Qg0 Qli Qbf Qf2 Qmx QAb Qhq Qcf Qfx QbK QaO Qbe QrV Qi9 SiteTracker.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YfXJ {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yeu o s ev rec ->xinv ev rec tail l t/\Ycx t bs tx msg fence first((ev,rec)::tail) /\Yeu o t ev rec.
Proof.
intros N Gl Dom Be Kp(Sx&Px&Plx&L88)Cs Os.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YcS s ev rec Sx)as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Xt:xinv ev rec tail l t).
{ split;[|split].
- apply(YfXB s t ev rec Fe Gap);[intros k _;rewrite Gl;reflexivity|intros i I;apply Kp;right;right;exists i;split;[cbn in*;intuition|reflexivity]|intros off O;apply Kp;left;rewrite Ro by lia;lia|exact Sx].
- destruct(YUC s ev rec tail Px)as(hp&Hp).
pose proof Px as(Act&Tl&_).
apply(YV8 s t root stack ev rec tail hp N Px Hp Dom).
+intros low L;unfold YaJ in*;rewrite Gl;exact L.
+intros a A;apply Kp.
destruct(Yf9V s ev rec hp a(YfC s ev rec Act)Fe Hp A)as[X|[X|[->| ->]]]; [left;lia|left;exact(proj2 X)|right;right;exists 88;split;[cbn;tauto|reflexivity]|right;right;exists 136;split;[cbn;tauto|reflexivity]].
+intros a A;apply Kp;right;left;exact A.
+intros pp q b len In Rs a Cw.
destruct(YJt s pp q b len a(YfC s pp q(Tl pp q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yy)with scratchStart in Hb.
apply Kp;left;lia.
- split;[intros b0 c0 B0 C0;apply Plx;unfold Yl in*;[rewrite<-(Kp(ev+n2w 8)%w ltac:(right;right;exists 8;split;[cbn;tauto|reflexivity]));exact B0|rewrite<-(Kp(ev+n2w 232)%w ltac:(right;right;exists 232;split;[cbn;tauto|reflexivity]));exact C0]|].
unfold Yl in*;rewrite(Kp(ev+n2w 88)%w ltac:(right;right;exists 88;split;[cbn;tauto|reflexivity]));exact L88. }
split;[exact Xt|split].
- apply(YfXC s t root stack ev rec tail bs tx msg fence first N Px Gl Dom Be);[intros a A;apply Kp;left;lia| |exact Cs].
intros pp q I tab T.
destruct I as[E|I].
+injection E as E1 E2;subst pp q.
pose proof Px as(Act&_).
pose proof Act as(tab0&keys&nodes&ord&cp&size&stride&P136&_&Order&_).
rewrite T in P136;injection P136 as<-.
pose proof Order as(O1&O2&O3&O4&O5).
split;[apply Kp;right;right;exists 136;split;[cbn;tauto|reflexivity]|].
intros i Ii;apply Kp;left;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+destruct(Ymh _ _ _ _ _ N pp q I)as(Above&Frq).
pose proof Px as(_&Tl&_).
pose proof(YfC s pp q(Tl pp q I))as(tq&ok&on&oo&oc&sz&st&Q136&_&Oq&_&Rq&_).
rewrite T in Q136;injection Q136 as<-.
pose proof Oq as(Q1&Q2&Q3&Q4&Q5).
pose proof Frq as(_&Roofq&_);change scratchEnd with 2965299200 in Roofq.
split;[apply Kp;right;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;apply Kp;right;left;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
- intros a A;rewrite Kp;[exact(Os a A)|].
destruct A as([(off&L& ->)|Hi] &_);[left;rewrite Ro by lia;lia|right;left;exact Hi].
Qed.
Definition rjb {F}(o:state 64 F)ev rec tail l bs tx msg fence first(x:state 64 F):=rj_inv o ev rec tail l bs tx msg fence first x/\Yad x ev/\YZ x.
Lemma YfXK {F}(o x y:state 64 F)root stack ev rec tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->rjb o ev rec tail l bs tx msg fence first x ->rjb o ev rec tail l bs tx msg fence first y.
Proof.
intros N E D B(Ix&Bf&Ba);split;[exact(YXN o x y root stack ev rec tail l bs tx msg fence first N E D B Ix)|split].
- exact(Yem x y ev E Bf).
- unfold YZ,YaH in*;rewrite(f_equal snd E:globals y=globals x);exact Ba.
Qed.
Lemma YfXL {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->rjb o ev rec tail l bs tx msg fence first s ->rjb o ev rec tail l bs tx msg fence first t.
Proof.
intros N Gl D B Kp((Lx&Cx&Ox) &Bf&Ba).
destruct(YfXJ s t o root stack ev rec tail l bs tx msg fence first N Gl D B Kp Lx Cx Ox)as(Lt&Ct&Ot).
split;[exact(conj Lt(conj Ct Ot))|split].
- apply(YjP s t ev);[rewrite Gl;reflexivity| |exact Bf].
intros i I;unfold Yl;apply Kp;right;right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity].
- unfold YZ,YaH in*;rewrite Gl;exact Ba.
Qed.
Lemma YfXM {F}(x z o:state 64 F)root stack ev rec tail l bs tx msg fence first a e r:YwN[72;184]a e=true ->nested_frames root stack((ev,rec)::tail) ->rjb o ev rec tail l bs tx msg fence first x ->evaluate(panLang.Store a e,x)=(r,z) ->YaX r ->rjb o ev rec tail l bs tx msg fence first z.
Proof.
intros Sq N Ix Run Flow.
pose proof Ix as((Lx&_) &_);pose proof(proj1(proj1(proj1 Lx)))as Ev.
destruct(YaK _ _ _ N)as((Fe&_) &_).
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B0&_).
apply(YfXL x z o root stack ev rec tail l bs tx msg fence first N(proj2(Ybr _ _ _ _ Run))D B0);[|exact Ix].
intros addr Aw;apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j&J&E1)]]; [rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.
Lemma YfXN {F}(start x z o:state 64 F)site root stack ev rec tail l bs tx msg fence first args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->nested_frames root stack((ev,rec)::tail) ->rjb o ev rec tail l bs tx msg fence first x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjb o ev rec tail l bs tx msg fence first z.
Proof.
intros Cs Root Here Mx N((Lx&Cx&Ox) &Bf&Ba)Enter Body Fl.
destruct(YfPI start x site root stack ev rec tail l bs tx msg fence first Cs Root Mx N site args Here x p ls rt r z(reached_root _ _)(conj(conj Lx Cx)(conj Bf Ba))Enter Body Fl)as((Lz&Cz) &Bz&Az).
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u z ev rec amount rv Mu Fe Gap Ba Bf(proj1 Lx)Arg Small Body)as(_&_&_&_&Hz&_).
split;[split;[exact Lz|split;[exact Cz|]]|exact(conj Bz Az)].
intros a A;rewrite(Hz a);[exact(Ox a A)|..].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf;lia);lia|pose proof(YcS x ev rec(proj1 Lx));lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
  Definition YsO f:=YJw f||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2") ||bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "to_address_masked") ||Ydz Yh4 f.
Definition Yns(p:prog 64):=match p with panLang.Store a e=>YwN[72;184]a e|_=>false end.
Example launch_prefix_checked:Yjk Yns(effect_function YsO 5)(Ydu(Yh guestFn_op_staticcall))=true/\ Yjk Yns(effect_function YsO 5)(Ydu(Yh guestFn_op_delegatecall))=true.
Proof. vm_compute;split;reflexivity. Qed.
Example launch_readers:forallb(arithmetic_reader 5)YcOR=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem YfXO {F}(start e y o:state 64 F)f0 root stack ev rec tail l bs tx msg fence first r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->nested_frames root stack((ev,rec)::tail) -> (forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(rjb o ev rec tail l bs tx msg fence first)site f args) ->rjb o ev rec tail l bs tx msg fence first e ->evaluate(Ydu(Yh f0),e)=(r,y) ->YaX r ->rjb o ev rec tail l bs tx msg fence first y.
Proof.
intros Kind Cs Root M N Writers Ie Run Flow.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
set(Q:=rjb o ev rec tail l bs tx msg fence first).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E D B;exact(YfXK o x z root stack ev rec tail l bs tx msg fence first N E D B)).
assert(Check:Yjk Yns(effect_function YsO 5)(Ydu(Yh f0))=true)by(destruct Kind as[-> | ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
refine(YCA _ e Q T _(Yqm _ _ Q T YsO _ M 5)M Yns _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Lx&Cx&Ox) &Bf&Ba).
pose proof(proj1(proj1(proj1 Lx)))as Ev.
unfold YsO in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
destruct(YfHY _ e root stack ev rec tail l bs tx msg fence first M N site(strlit "charge_gas")args eq_refl Here x p ls rt r0 z At(conj Lx Cx)Enter Body Fl)as(Lz&Cz).
destruct(Yli _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(conj(proj1 Lx)Ox)Enter Body Fl)as(_&Oz).
destruct(YwD _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj(proj1 Lx)(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj(conj Lz(conj Cz Oz))(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(Ybx _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
destruct(YfHY _ e root stack ev rec tail l bs tx msg fence first M N site(strlit "stack_pop")args eq_refl Here x p ls rt r0 z At(conj Lx Cx)Enter Body Fl)as(Lz&Cz).
destruct(Yli _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(conj(proj1 Lx)Ox)Enter Body Fl)as(_&Oz).
destruct(YwD _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj(proj1 Lx)(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj(conj Lz(conj Cz Oz))(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(YfXL x z o root stack ev rec tail l bs tx msg fence first N Gl D B0);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args Wr Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(Yg4 YgI _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YfXN start x z o site' root stack ev rec tail l bs tx msg fence first args p ls rt r0 Cs Root' Here' Mx N Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(YfXM x z o root stack ev rec tail l bs tx msg fence first _ _ r0 Sp N Ix Body Fl).
Qed.
Import QbEJ QGj QaM Qq8.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem YfXP {F}(start e t:state 64 F)f0 root stack ev rec tail l bs tx msg fence first ret: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->nested_frames root stack((ev,rec)::tail) -> (forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(rjb e ev rec tail l bs tx msg fence first)site f args) ->xinv ev rec tail l e ->Ycx e bs tx msg fence first((ev,rec)::tail) ->Yad e ev ->YZ e ->evaluate(Yh f0,e)=(Some(panSem.Return ret),t) ->exists en mid flag,reached(Yh f0)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Ymc en/\ rjb e ev rec tail l bs tx msg fence first en/\(flag=ValWord(n2w 1) ->Yj t=Yj mid) /\ (flag<>ValWord(n2w 1) ->rj_inv e ev rec tail l bs tx msg fence first t).
Proof.
intros Kind Cs Root M N Writers Lx Cx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(Yls(Yh f0))=fst(Yls(YpE op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target YgI[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls(Yh f0)))QGj.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct(YfRT op _ e t ret Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&Inner&Call&Qg&One&Fp&Mp&Tail&End).
assert(Ie:rjb e ev rec tail l bs tx msg fence first e)by(split;[split;[exact Lx|split;[exact Cx|intros a _;reflexivity]]|exact(conj Bf Ba)]).
pose proof(YfXO start e pre e f0 root stack ev rec tail l bs tx msg fence first None Kind Cs Root M N Writers Ie Pre Logic.I)as Ipre.
assert(Ien:rjb e ev rec tail l bs tx msg fence first en).
{ apply(YfXK e pre en root stack ev rec tail l bs tx msg fence first N(eq_sym Data)); [rewrite(Qbb.YbH _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Pre));reflexivity|rewrite(Qbk.reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Pre))));reflexivity|exact Ipre]. }
exists en,mid,flag;split;[exact Inner|split;[exact Call|split;[exact Qg|split;[exact Ien|split;[exact One|]]]]].
intro Rej.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
pose proof Ien as((Len&Cen&Oen) &_).
destruct(YfXI en mid root stack ev rec tail l bs tx msg fence first flag Men N Len Cen Call Rej)as(_&Lm&Cm&Om).
assert(Im:rj_inv e ev rec tail l bs tx msg fence first mid)by(split;[exact Lm|split;[exact Cm|intros a A;rewrite(Om a A);exact(Oen a A)]]).
assert(Ipost:rj_inv e ev rec tail l bs tx msg fence first post).
{ apply(YXN e mid post root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 F)Fp)|exact(f_equal(@be 64 F)Fp)|exact Im].
unfold Yx;rewrite(f_equal(@memory 64 F)Fp:memory post=memory mid),(f_equal(@globals 64 F)Fp:globals post=globals mid);reflexivity. }
pose proof(YuY post fin e root stack ev rec tail l bs tx msg fence first QGj.after_started 1 _ started_tail_checked Mp N Ipost Tail Logic.I)as Ifin.
apply(YXN e fin t root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 F)End)|exact(f_equal(@be 64 F)End)|exact Ifin].
unfold Yx;rewrite(f_equal(@memory 64 F)End:memory t=memory fin),(f_equal(@globals 64 F)End:globals t=globals fin);reflexivity.
Qed.
Import QbEK Qey Qkh.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qf2.
Local Example refund_quiet_r:evm_free YeU YqQ=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YfXQ {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first rv:mapped s ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->evaluate(YTn,s)=(Some(Exception evm_tag rv),t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M N Is Run;rewrite reject_refund_shape in Run.
destruct(YH2(Ywf 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YH2(Ywf 72 "reservoir")_ u t rv(proj1(YI _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YH2 YqQ _ v t rv(proj1(YI _ _ _ _ B(YI _ _ _ _ A M)))refund_quiet_r End)as(w&Cond&Push).
pose proof(YfXE s u o root stack ev rec tail l bs tx msg fence first(YfP(strlit "ev")64)(Op Add[Ybc(strlit "ev")64;Var Local(strlit "gas")])eq_refl N Is A)as Iu.
pose proof(YfXE u v o root stack ev rec tail l bs tx msg fence first(YfP(strlit "ev")72)(Op Add[Ybc(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl N Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(YfXF v w o root stack ev rec tail l bs tx msg fence first Mv N Iv Cond)as Iw.
exact(YfXG w t o root stack ev rec tail l bs tx msg fence first _(YI _ _ _ _ Cond Mv)N Iw Push eq_refl).
Qed.
  Lemma YfXR {F}(x y o:state 64 F)root stack ev rec tail l bs tx msg fence first fp sp m:nested_frames root stack((ev,rec)::tail) ->YZ x ->FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n m ->w2n m<=w2n sp ->w2n sp<=w2n rec ->globals y=globals x|+ (strlit "scratch_ptr",ValWord m) ->memaddrs y=memaddrs x ->be y=be x -> (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory y a=memory x a) ->rj_inv o ev rec tail l bs tx msg fence first x ->rj_inv o ev rec tail l bs tx msg fence first y.
Proof.
intros N Ga Fp Sp Lo Hi SpR G D B Keep((Sx&Px&Pl&L88) &Cx&Ox).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Ga as(hp&fp' &sp' & (Hpg&Fpg&Spg) & (HpLo&HpHi&FpLo&FS&SpHi&_)).
rewrite Fp in Fpg;injection Fpg as<-;rewrite Sp in Spg;injection Spg as<-.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ro:forall i,i<64 ->w2n(rec+n2w i)%w=w2n rec+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hk:forall a,w2n sp<=w2n a ->memory y a=memory x a)by(intros a A;apply Keep;right;exact A).
assert(Kev:forall i,i<=232 ->memory y(ev+n2w i)%w=memory x(ev+n2w i)%w)by(intros i I;apply Hk;rewrite Off by lia;lia).
assert(Krec:forall i,i<64 ->memory y(rec+n2w i)%w=memory x(rec+n2w i)%w)by(intros i I;apply Hk;rewrite Ro by lia;lia).
assert(Gk:forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[contradiction Nk;exact(eq_sym Eq)|reflexivity]. }
assert(Sm:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord m)).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity]. }
pose proof Sx as((E&Cur&Em&Plc) &Bk&Rc).
assert(Ev':YF y ev)by(unfold YF in*;rewrite Gk by discriminate;exact E).
assert(Cur':FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gk by discriminate;exact Cur).
assert(Xs:YaE y ev rec).
{ split;[split;[exact Ev'|split;[exact Cur'|split;[unfold empty_word in*;rewrite Gk by discriminate;exact Em|]]]|split].
- destruct Plc as(b&h&c&fp2&top&Bb&H&C&Size&Limit&Floor&Fit&Top&Fpp&Lo2&Order&End).
rewrite Fp in Fpp;injection Fpp as<-.
exists b,h,c,fp,m;unfold Yl in*;rewrite !Kev by lia;rewrite(Gk(strlit "frame_mem_ptr"))by discriminate;rewrite Sm.
repeat split;try assumption;try reflexivity;lia.
- destruct Bk as(base&cap&top' &B8&C232&T&TR&Side).
exists base,cap,m;unfold Yl in*;rewrite !Kev by lia;repeat split;try assumption;lia.
- destruct Rc as(e' &r' &A&C&Fe&Lr&Gr&V).
unfold YF in A,E;rewrite E in A;injection A as<-;rewrite Cur in C;injection C as<-.
exists ev,rec;split;[exact Ev'|split;[exact Cur'|split;[exact Fe|split;[exact Lr|split;[exact Gr|]]]]].
destruct V as[V|V];[left;unfold Yl in*;rewrite Krec by lia;exact V|right;unfold load_table in*;rewrite !Krec by lia;exact V]. }
assert(Hpx:Yn x hp)by exact Hpg.
assert(Grow:forall low,YaJ low(globals x) ->YaJ low(globals y)).
{ intros low(h&H&L);exists h;split;[rewrite Gk by discriminate;exact H|exact L]. }
pose proof Px as(Act&Tl&_).
assert(Own:forall a,YeP x ev a ->memory y a=memory x a).
{ intros a A;destruct(Yf9V x ev rec hp a(YfC x ev rec Act)Fr Hpx A)as[X|[X|[-> | ->]]]; [apply Keep;left;lia|apply Hk;lia|apply Kev;lia|apply Kev;lia]. }
split;[split;[exact Xs|split;[|split]]|split].
- apply(YV8 x y root stack ev rec tail hp N Px Hpx D Grow Own).
+intros a A;apply Hk;lia.
+intros pp q b len In Rs a Cw.
destruct(YJt x pp q b len a(YfC x pp q(Tl pp q In))Rs Cw)as(h&_&Lo3&Hb).
change(w2n Yy)with scratchStart in Hb.
apply Keep;left;lia.
- intros b0 c0 B0 C0;apply Pl;unfold Yl in*;[rewrite<-(Kev 8 ltac:(lia));exact B0|rewrite<-(Kev 232 ltac:(lia));exact C0].
- unfold Yl in*;rewrite(Kev 88 ltac:(lia));exact L88.
- apply(YfHL x y bs tx msg fence first _ Cx);[|exact D|exact B| |intros a A;apply Keep;left;lia|].
+intros p r[E0|I];[injection E0 as<- <-;exact Act|exact(Tl p r I)].
+intros k I;apply Gk;intro E0;subst k;vm_compute in I;intuition discriminate.
+intros p r I a A;apply Keep.
destruct(Yf8p x p r hp(YfC x p r(ltac:(destruct I as[E0|I];[injection E0 as<- <-;exact Act|exact(Tl p r I)])))Hpx ltac:(destruct I as[E0|I];[injection E0 as<- <-;exact Fr|exact(proj2(Ymh _ _ _ _ _ N p r I))])a A)as[L3|H3];[left;lia|right].
destruct I as[E0|I];[injection E0 as E1 E2;subst p r;lia|pose proof(proj1(Ymh _ _ _ _ _ N p r I));lia].
- intros a A;rewrite Hk;[exact(Ox a A)|].
destruct A as([(off&L& ->)|Hh] &_);[rewrite Ro by lia;lia|lia].
Qed.
Import QT QN Qam QU QQ QZ Qap Qa2 Qpy QaO QaK Qa7 QaZ QsU QC7 Qlk Qtj QaM QcA Qaj QmC Qbr Qa5 Qbb Qax Qlt Qak Qt9 Qac Qar Qbv Qco Qaa QbQ Qos QG QJ QHb Qqz.
Import MessageFields QaG.
Import QSe Ql4 QBF Qf2 QbEM Qji Qbk QdU.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YfXS {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first err:mapped s ->nested_frames root stack((ev,rec)::tail) ->YZ s ->child_arena s rec ->rj_inv o ev rec tail l bs tx msg fence first s ->evaluate(snd YxW,s)=(Some(Exception evm_tag err),t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M N Ga Ar Is Run.
assert(Tr:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->rj_inv o ev rec tail l bs tx msg fence first x ->rj_inv o ev rec tail l bs tx msg fence first y)by(intros x y E D B;exact(YXN o x y root stack ev rec tail l bs tx msg fence first N E D B)).
destruct(YDG _ _ _ QHb.child_binding_cut _ _ _ _ _ _(reached_root _ s)Run)as[Early|(v&last&Path&Here&Bind)].
{ destruct(evaluate_invariants _ _ _ _ Early)as(D&_&B&_).
exact(Tr s t(YgH _(@Yd3s F)_ child_prefix_is_read_only s t _(proj1 M)Early)D B Is). }
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(w&Prefix&Data).
pose proof(YgH _(@Yd3s F)_ child_prefix_is_read_only s w None(proj1 M)Prefix)as Keep0.
pose proof(path_mapped _ _ _ _ M Here)as Mv.
assert(MGv:Yx v=Yx s)by exact(eq_trans(eq_sym Data)Keep0).
assert(Iv:rj_inv o ev rec tail l bs tx msg fence first v).
{ apply(Tr s v MGv);[rewrite(proj2 Mv),(proj2 M);reflexivity|exact(Qbk.reached_byte_order _ _ _ _ Here)|exact Is]. }
assert(Cv:code v=Yi)by(rewrite(YlT _ _ _ _ Here);exact(proj1 M)).
unfold child_msg_site,Ybn in Bind,Here;rewrite YapS in Bind,Here.
assert(Avoid:@YbOI F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(YI3 x vs p ls rt Look)as(-> &_).
exact(YjH(Yh guestFn_child_message,x)Code ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Yd6k true _ _ _ _(strlit "cm")One(strlit "child_message")YapR launch_tail err Cv Avoid Here Bind)as(vs&b&ls&rt&val&mid&fin&Args&Look&R&Body&Launch&Tail&End).
rewrite Cv in Look;destruct(YI3(dec_clock v)vs b ls rt Look)as(-> &gas&bank&Typed).
destruct Ar as(fp&sp&Fp&Sp&Ofs).
assert(Gv:globals v=globals s)by exact(f_equal snd MGv).
assert(Fpv:FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Gv;exact Fp).
assert(Spv:FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Gv;exact Sp).
destruct(YPx(set_locals ls(dec_clock v))mid fp sp val Cv Spv Fpv ltac:(lia)Body)as(m& -> &Lo&Hi&Gm).
destruct(YTT(set_locals ls(dec_clock v))mid fp sp gas bank(ValWord m)Cv Spv Fpv ltac:(lia)Typed Body)as(region&Rlo&Rhi&Outside).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in*end.
assert(Cm:Ya site(strlit "cm")m)by(unfold site,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=Yi)by(rewrite(YlT _ _ _ _ Launch);exact(proj1 M)).
pose proof(YfRY site fin m err Cs Cm Tail)as Same.
pose proof(path_mapped _ _ _ _ M Launch)as Ms.
assert(Isite:rj_inv o ev rec tail l bs tx msg fence first site).
{ apply(YfXR v site o root stack ev rec tail l bs tx msg fence first fp sp m N); [unfold YZ,YaH in*;rewrite Gv;exact Ga|exact Fpv|exact Spv|exact Lo|lia|lia|exact Gm|rewrite(proj2 Ms),(proj2 Mv);reflexivity|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body))))| |exact Iv].
intros a A;apply Outside;unfold Yym;lia. }
destruct(evaluate_invariants _ _ _ _ Tail)as(Df&_&Bf&_).
pose proof(Tr site fin Same Df Bf Isite)as Ifin.
pose proof(eq_trans Exit End)as SF.
apply(Tr fin t);[|exact(f_equal(@memaddrs 64 F)SF)|exact(f_equal(@be 64 F)SF)|exact Ifin].
unfold Yx;rewrite(f_equal(@memory 64 F)SF:memory t=memory fin),(f_equal(@globals 64 F)SF:globals t=globals fin);reflexivity.
Qed.
  Lemma YfXT {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first err:mapped s ->nested_frames root stack((ev,rec)::tail) ->YZ s ->child_arena s rec ->rj_inv o ev rec tail l bs tx msg fence first s ->evaluate(Ybn,s)=(Some(Exception evm_tag err),t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M N Ga Ar Is Run.
pose proof Is as(Lx&Cx&Ox).
pose proof(proj1(proj1 Lx))as(Ev&Cur& (empty&Empty) &_).
destruct(YfRV s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:rj_inv o ev rec tail l bs tx msg fence first u).
{ destruct(YfXD s u o root stack ev rec tail l bs tx msg fence first N Gl ltac:(now rewrite(proj2 Mu),(proj2 M)) (Qbk.reached_byte_order _ _ _ _ At)ltac:(intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykg List.In]in*;tauto)Lx Cx Ox)as(L1&C1&O1).
exact(conj L1(conj C1 O1)). }
assert(Il:rj_inv o ev rec tail l bs tx msg fence first last).
{ destruct Cases as[-> | ->].
- exact(YfXQ u last o root stack ev rec tail l bs tx msg fence first err Mu N Iu Branch).
- apply(YfXS u last o root stack ev rec tail l bs tx msg fence first err Mu N);[| |exact Iu|exact Branch].
+unfold YZ,YaH in*;rewrite Gl;exact Ga.
+unfold child_arena in*;rewrite Gl;exact Ar. }
apply(YXN o last t root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 F)End)|exact(f_equal(@be 64 F)End)|exact Il].
unfold Yx;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity.
Qed.
End QtB.
Module QbFO.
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
Import QT QQ QZ Qap Qa2 Qpy Qa7 QaZ QJ Qlk QaM Qaj QmC Qbr.
Import alignment.
Import Qaa QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj Qey Qbu Qs7 Qap.
Open Scope N_scope.
Import Qwz QiK QwM Qil QaS QjF QdI QaV QT QJ Qaq QoY QbEU Qlk QQ QmC.
  Import Qa2 QbJ QBh QfB QdM QkN QbEV Q6B Qey QZV QaG QbEN.
  Theorem YfXU {F}(start t:state 64 F)child cr old lc bs tx msg fence first:YWL start t ->YaC t child cr old ->Ycx t bs tx msg fence first((child,cr)::old) ->YcG t child cr ->YzI t old ->Yf9G t child old ->YEY t child cr lc ->Yl t child 88=panSem.Word lc ->parked_packets t old ->Yw9 start t bs tx msg fence first.
Proof.
intros B Cc Ct Fp Tf Sep Bk L88 Pk.
pose proof B as(ev0&rec0&tail0&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof Cc as(E&R&Ch).
destruct(proj1 Live)as(V&Cur&_);unfold YF in V;rewrite E in V;injection V as<-;rewrite R in Cur;injection Cur as<-.
assert(Same:forall ev rec tail,YaC t ev rec tail ->ev=child/\rec=cr/\tail=old).
{ intros ev rec tail(E' &R' &C').
rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(YmQ t child cr _ Ch _ C')as Eq;injection Eq as<-;auto. }
split;[split;[exact B|]|].
- intros ev rec tail C';destruct(Same ev rec tail C')as(-> & -> & ->).
split;[exists lc;split;[exact Live|split;[exact(conj Fp(conj Tf Sep))|exact(conj Bk L88)]]|exact Pk].
- exact(YfS5 t child cr old bs tx msg fence first Ct Cc).
Qed.
Import QbEU QtB.
  Theorem YfXV input ctxt s0 k(e t en mid:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybn en ->Ykn ev rec tail ->nested_frames root stack((ev,rec)::tail) ->rjb e ev rec tail l bs tx msg fence first en ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yj t=Yj mid ->mapped t -> (forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->YeP entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->YxS en a) -> (forall(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) -> (f=strlit "move_ether" \/f=strlit "run_precompile") ->reached prologue en site u ->YJ site f args ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yah r ->YFL u bs tx msg fence first((ev,rec)::tail) ->YFL t' bs tx msg fence first((ev,rec)::tail)) ->exists child cr,FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\w2n cr+104<=w2n child/\scratchStart<=w2n cr/\ Ycx t bs tx msg fence first((child,cr)::(ev,rec)::tail) /\ (forall p r,List.In(p,r)((ev,rec)::tail) ->YcG t p r/\w2n child+280<=w2n r+104) /\YcG t child cr/\ (forall a,YeP t child a ->scratchStart<=w2n a) /\ exists l',YEY t child cr l' /\Yl t child 88=panSem.Word l'.
Proof.
intros D start At Geo N((Lx&Cx&_) &_&Ar)Run Ft Mt P1 P2.
pose proof Lx as(Sx&Px&_).
pose proof(proj1(proj1 Sx))as Ev.
assert(Ca:child_arena en rec).
{ destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sx))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(Rp:YFL en bs tx msg fence first((ev,rec)::tail)).
{ split;[exact Cx|intros p r[E|I];[injection E as<- <-;exact(proj1 Px)|exact(proj1(proj2 Px)p r I)]]. }
destruct(YfS4 input ctxt s0 k en mid ev rec tail root stack bs tx msg fence first D At Ev Ar Ca Geo N Rp P1 P2 Run)as(final&child&cr&MG&Mf&Bf&Evf&Crf&Frc&Gc&Lc&Cf&Pkf&Pcf&Scr& (l' &Bk&L88)).
assert(MGt:Yx t=Yx final)by(rewrite<-MG;exact(f_equal(@Yx _)Ft)).
assert(Mem:memory t=memory final)by exact(f_equal fst MGt).
assert(G:globals t=globals final)by exact(f_equal snd MGt).
assert(Dom:memaddrs t=memaddrs final)by(rewrite(proj2 Mt),(proj2 Mf);reflexivity).
assert(Be:be t=be final)by(rewrite<-Bf;exact(f_equal(@be _ _)Ft)).
assert(Mono:forall low,YaJ low(globals final) ->YaJ low(globals t))by(intros low A;unfold YaJ in*;rewrite G;exact A).
assert(Keep:forall a,memory t a=memory final a)by(intro a;rewrite Mem;reflexivity).
exists child,cr;split;[rewrite G;exact Evf|split;[rewrite G;exact Crf|split;[exact Frc|split;[exact Gc|split;[exact Lc|]]]]].
split;[exact(Yib final t _ _ _ _ _ _ Mem G Dom Be Cf)|split;[|split;[|split]]].
- intros p r I;destruct(Pkf p r I)as(Pk&Lt);split;[exact(YoF final t p r Pk Dom Mono(fun a _=>Keep a))|exact Lt].
- exact(YoF final t child cr Pcf Dom Mono(fun a _=>Keep a)).
- intros a A;apply Scr.
unfold YeP,QIv.Yzu,QKh.YTO,Yl in*;rewrite Mem in A;exact A.
- exists l';split;[intros b c Bb Cc;unfold Yl in*;rewrite Mem in Bb,Cc;exact(Bk b c Bb Cc)|unfold Yl in*;rewrite Mem;exact L88].
Qed.
Import QV8 QD6 QE1 Q4b QaS Qad.
  Lemma YfXW {F}(t:state 64 F)child cr old:YcG t child cr ->YzI t old ->(forall a,YeP t child a ->scratchStart<=w2n a) ->Yf9G t child old.
Proof.
intros(tab&ok&on&oo&oc&size&stride&T136&Rdy&Ord&_)Tf Scr tab' stride' T' _ _ p r b len In Rs a Cw.
rewrite T136 in T';injection T' as<-.
pose proof(YJt t p r b len a(YfC t p r(Tf p r In))Rs Cw)as(h&H&Lo&Hi).
change(w2n Yy)with scratchStart in Hi.
destruct Rdy as(keys&nodes&ord&pos&next&root&tag&cap& (_&Head&Lay&_) &_&_&_&_&_&_&Cap&_&_&_&_&_&_&Case).
destruct Lay as(_&_&_&_&_&_&_&_&S32&S40&_&S48).
intros keys' nodes' ord' cap' K N O _ _.
rewrite(proj2 S32)in K;injection K as<-;rewrite(proj2 S40)in N;injection N as<-;rewrite(proj2 S48)in O;injection O as<-.
destruct Case as[(-> & -> & -> & -> &_)|(SB&KN&NO&Al)].
- destruct Ord as(O1&O2&O3&O4&O5);unfold Yuk;lia.
- exfalso.
destruct Al as(h2&H2&Lo2&Hi2);change(w2n Yy)with scratchStart in Hi2.
apply(YfHJ t child keys(w2n ord+(cap+1)*8-w2n keys)Scr).
exists tab,keys,nodes,ord,cap;split;[exact T136|split;[exact(proj2 S32)|split;[exact(proj2 S40)|split;[exact(proj2 S48)|]]]].
split;[exact(proj2(Head 80(n2w cap)(or_intror(or_intror(or_introl eq_refl)))))|split;[exact Cap|split;[lia|split;[reflexivity|lia]]]].
Qed.
Import Qkh.
Import Qbr QEx Qkz QPT Qj5 Qbp QG QaP Qa3 QR7 Qvr QT QaQ Qap QaG QeG QaH QJ Qab.
Import Qby ProtectedGlobal Qad.
Import QZ Qaa Qaq QaV Qaj Qa7 QwK Qvj Qbe QQ QV8 QaS.
Import QkN Qgp FrameIterationWork QbJ Qa2.
Import Qs7 QfB QBh Qmi QZV QdM QbEN Qbu.
  Lemma YfXX {F}(s t:state 64 F)root stack p r older:nested_frames root stack((p,r)::older) ->YcG s p r ->YzI s older ->Yf9G s p older -> (forall a,w2n r+104<=w2n a ->(w2n a+8<=w2n p+144 \/w2n p+224<=w2n a) ->memory t a=memory s a) ->Yf9G t p older.
Proof.
intros N Act Tl Sep High tab stride T136 T8 Sb q u b len In Rt a Cw.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
destruct(Ymh _ _ _ _ _ N q u In)as(Above&Fq).
pose proof Act as(tab0&k0&n0&o0&c0&z0&st0&P136&R0&O0&_&Rb&_).
pose proof O0 as(O1&O2&O3&O4&O5).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(E136:Yl t p 136=Yl s p 136)by(unfold Yl;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite E136,P136 in T136;injection T136 as<-.
assert(Hdr:forall i,i<88 ->Yl t tab0 i=Yl s tab0 i)by(intros i I;unfold Yl;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Hdr in T8 by lia.
pose proof(YfC s q u(Tl q u In))as(tab' &ok&on&oo&oc&size' &stride' &Q136&R' &Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fq as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall i,i<=136 ->Yl t tab' i=Yl s tab' i/\Yl t q i=Yl s q i).
{ intros i I;unfold Yl;split;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:YeY s q b len).
{ destruct Rt as(tb&k&n&o&c&R136&K32&N40&O48&C80&Cb&Low& -> &Len).
rewrite(proj2(KH 136 ltac:(lia)))in R136;rewrite Q136 in R136;injection R136 as<-.
rewrite(proj1(KH 32 ltac:(lia)))in K32;rewrite(proj1(KH 40 ltac:(lia)))in N40;rewrite(proj1(KH 48 ltac:(lia)))in O48;rewrite(proj1(KH 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(Yf91 s t tab0 stride a Hdr(Sep tab0 stride P136 T8 Sb q u b len In Rs a Cw)).
Qed.
  Lemma YfXY {F}(s t:state 64 F)root stack ev rec tail l:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->parked_packets s tail -> (forall a,w2n rec+104<=w2n a ->(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory t a=memory s a) ->parked_packets t((ev,rec)::tail).
Proof.
intros N(Sx& (Fp&Tl&Sep) &Pl&L88)Pk Keep.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec+104<=w2n a ->(w2n a+8<=w2n ev+144 \/w2n ev+224<=w2n a) ->memory t a=memory s a).
{ intros a A B;apply Keep;[exact A|intros off I E;subst a;rewrite Off in B by(cbn in I;intuition lia);cbn in I;intuition lia]. }
assert(Kp:forall i,i<=232 ->(i+8<=144 \/224<=i) ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w)by(intros i I J;apply High;rewrite Off by lia;lia).
split;[|split].
- exists l;split;[intros b c Bb Cc;unfold Yl in Bb,Cc;rewrite Kp in Bb,Cc by lia;exact(Pl b c Bb Cc)|unfold Yl;rewrite Kp by lia;exact L88].
- exact(YfXX s t root stack ev rec tail N Fp Tl Sep High).
- apply(YfRb s t root stack ev rec tail N Tl Pk);intros a A;apply High;lia.
Qed.
  Theorem YfXZ input ctxt s0 k(e t en mid:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybn en ->Ykn ev rec tail ->nested_frames root stack((ev,rec)::tail) ->rjb e ev rec tail l bs tx msg fence first en ->parked_packets en tail ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yj t=Yj mid ->mapped t -> (forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->YeP entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->YxS en a) -> (forall(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) -> (f=strlit "move_ether" \/f=strlit "run_precompile") ->reached prologue en site u ->YJ site f args ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yah r ->YFL u bs tx msg fence first((ev,rec)::tail) ->YFL t' bs tx msg fence first((ev,rec)::tail)) -> (forall a,w2n rec+104<=w2n a ->(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory t a=memory en a) -> (forall child cr,FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->YWL start t/\spill_chain t child cr((child,cr)::(ev,rec)::tail)) ->Yw9 start t bs tx msg fence first.
Proof.
intros D start At Geo N Ien Pk Run Ft Mt P1 P2 Keep Bank.
destruct(YfXV input ctxt s0 k e t en mid root stack ev rec tail l bs tx msg fence first D At Geo N Ien Run Ft Mt P1 P2)as(child&cr&Evc&Crc&Frc&Gc&Lc&Cc&Pkc&Pcc&Scr& (lc&Bk&L88)).
destruct(Bank child cr Evc Crc)as(B&Sp).
pose proof Ien as((Lx&_&_) &_).
apply(YfXU start t child cr((ev,rec)::tail)lc bs tx msg fence first B(conj Evc(conj Crc Sp))Cc Pcc).
- intros p r I;exact(proj1(Pkc p r I)).
- exact(YfXW t child cr((ev,rec)::tail)Pcc(fun p r I=>proj1(Pkc p r I))Scr).
- exact Bk.
- exact L88.
- exact(YfXY en t root stack ev rec tail l N Lx Pk Keep).
Qed.
End QbFO.
Module QbFP.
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
Import QIY.
Definition child_arena {F} (s:state 64 F) (e:word 64):=exists fp sp,FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) /\ w2n fp<=w2n sp<=w2n e.
Import QmC.
End QbFP.
Module Q8R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qak Qdx QbK Qaj QdI QZZ QG QJ Qaf QN QT QY Qbo Qf5 QVF QlX Qap Qag Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition dispatch_cell_callee f:=YbTD f||bool_decide(f=strlit "run_precompile").
Example dispatch_cell_checked:Yfm(YmY YbTD)dispatch_cell_callee Yly=true.
Proof. vm_compute;reflexivity. Qed.
Import QQi.
Theorem YfXa input ctxt initial k mid ev a r last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)Yly mid ->FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YeRV ev a ->evaluate(Yly,mid)=(r,last) ->YaX r ->memory last a=memory mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YN _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memory s a=memory mid a).
assert(Same:forall s t,Yx t=Yx s ->P s ->P t).
{ intros s t E;unfold P;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:Yez Yly mid P Yly).
{ refine(YAr _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(YgH _ YbTF p Q s t rr(YN _ _ C _ _ At)E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=YN _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+destruct Enter as(vs&_&L&_);rewrite Cs in L;apply(Same s t);[|exact H].
exact(YbTF _ Read _ _ _ _ L(set_locals ls(dec_clock s))t rr Cs Body).
+apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(Yia,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Lookup&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:QJ.entry_call s(strlit "run_precompile")args Yia ls rt)by(exists vs;auto).
split.
*pose proof(YCw _ _(proj1 active_writer_table)_ _ _ _ _ _ Cs Enter(eq_refl:YnL(strlit "run_precompile")=true))as B.
rewrite(Yao _ _(proj1 active_writer_table) (_,set_locals ls(dec_clock s))Cs B rr t Body);exact(proj1 H).
*rewrite(YfGc input ctxt initial k p s args ls rt ev a rr t D(reached_trans _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record Floor Outside(Y5R a Floor)Body Good).
exact(proj2 H). }
exact(proj2(Keep mid r last(reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.
End Q8R.
Module QmD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdx QdI QG QJ Qaf QN QT QY QaV QVF Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qam QiX QZ Q8R.
Local Opaque guestAst.
Import QQi.
Theorem YfXb input ctxt initial k en ev msg a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)prologue en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YeRV ev a ->Yl en ev 112=panSem.Word msg ->YiP en msg ->evaluate(prologue,en)=(r,t) ->Yah r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YN _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(Yd8k en t ev msg r C Active Ptr Quiet Good Run)as[(_&Same)|(mid&last&Prefix&Msg&Same&Dispatch&End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(YazM en t ev msg r Active Ptr Run Good)as(Domain&_).
pose proof(Y0w en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ybc(strlit "ev")112)(Seq Ywq Yly):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq Ywq Yly)(YFh en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached QG.entry_call(set_clock k initial)Yly mid).
{ eapply reached_trans;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(YfXa input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow||contradiction.
Qed.
Theorem YfXc input ctxt initial k en ev msg a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)prologue en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->(w2n a<w2n ev \/w2n ev+280<=w2n a) ->Yl en ev 112=panSem.Word msg ->YiP en msg ->evaluate(prologue,en)=(r,t) ->Yah r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
exact(YfXb input ctxt initial k en ev msg a r t D Site Active Record Floor(or_introl Outside)Ptr Quiet Run Flow).
Qed.
End QmD.
