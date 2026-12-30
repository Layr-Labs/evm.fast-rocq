From Candidate Require Import ProofBatch0077 ProofBatch0035 ProofBatch0003 ProofBatch0021 ProofBatch0037 ProofBatch0040 ProofBatch0036 ProofBatch0007 ProofBatch0000 ProofBatch0057 ProofBatch0070 ProofBatch0074 ProofBatch0011 ProofBatch0051 ProofBatch0002 ProofBatch0024 ProofBatch0001 ProofBatch0087 ProofBatch0055 ProofBatch0025 ProofBatch0065 ProofBatch0026 ProofBatch0056 ProofBatch0023 ProofBatch0034 ProofBatch0078 ProofBatch0028 ProofBatch0054 ProofBatch0076 ProofBatch0075 ProofBatch0047 ProofBatch0006 ProofBatch0012 ProofBatch0013 ProofBatch0039 ProofBatch0014 ProofBatch0018 ProofBatch0062 ProofBatch0041 ProofBatch0064 ProofBatch0058 ProofBatch0045 ProofBatch0029 ProofBatch0044 ProofBatch0046 ProofBatch0053 ProofBatch0049 ProofBatch0010 ProofBatch0005 ProofBatch0022 ProofBatch0009 ProofBatch0004 ProofBatch0042 ProofBatch0067 ProofBatch0020 ProofBatch0068 ProofBatch0071 ProofBatch0066 ProofBatch0069 ProofBatch0059 ProofBatch0086 ProofBatch0063 ProofBatch0079 ProofBatch0038 ProofBatch0080 ProofBatch0032 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0081 ProofBatch0073 ProofBatch0072 ProofBatch0008 ProofBatch0030 ProofBatch0061 ProofBatch0031 ProofBatch0033 ProofBatch0019 ProofBatch0084 ProofBatch0060 ProofBatch0082 ProofBatch0083.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.
Module QbJw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QaU Qau Qa5t QaAa QaEx Qkx QwG QqJ Qaw QJ QQ QdN QaR Qic QfJ Qaq Qn1 QeJ QfG Qad Qae QbA Qa9 QZ QU QbX Qab Qaj QN QT QQ7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma Yfpo {F}(x z:state 64 F)args body ls rt r:mapped x ->Y8 x ->QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
(forall k,List.In k(strlit "heap_ptr"::dispatch_names) ->FLOOKUP(globals z)k=FLOOKUP(globals call)k) /\
forall a,w2n a+8<=scratchStart ->memory z a=memory call a.
Proof.
intros M(h&fp&sp& (_&Fp&Sp) &_&_&Floor&Range&_)Enter call Eval Flow.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
exfalso;exact(Ynd 6 _ bitmap_no_error _ _ _ _ Look call z ex(proj1 M)Eval). }
destruct(YbUw x z args body ls rt v M Enter Eval)as(len& -> &N&Fit).
destruct(Y2X call z len fp sp v(proj1 M)N Fit Fp Sp Range Eval)as(bm&_&Base&End&G&Keep).
split;[|intros a Bound;apply Keep;left;lia].
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Yfpp {F}(x z:state 64 F)args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:mapped x ->Y8 x ->QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA s msg in
scan call ->owns fence(w2n first-w2n fence) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->scan z/\forall a,Yiy pl bo a ->memory z a=memory call a.
Proof.
intros M A Enter call Eval Flow scan(Gr&Ix)Region Pl Bo.
destruct(Yfpo x z args body ls rt r M A Enter Eval Flow)as(Keys&Words).
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&Fit&End&_).
assert(Top:Yo z h)by(unfold Yo;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&Byte&_).
split.
- refine(Yep1 call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns h h 48 ltac:(lia)ltac:(lia)ltac:(lia)M Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max) (fun k I=>Keys k(or_intror I))Dom Byte _).
change(w2n h<=scratchStart)in Max;intros;apply Words;lia.
- intros a[L|[_ Bound]];apply Words;change(w2n h<=scratchStart)in Max;[|lia].
destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
End QbJw.
Module QQN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qb3C Qwu Qn3 QyM QqG QQB Qao QcR Qcc QbX QJh QPb QtA QbY Qbl Qav QoD Qn1 QeJ QfG QBZ QaI QiG QcN QiL QaR QIG QbJl Qic QaA QbF Qar QgF QfJ Qaq Qe2 QdL Qky Qbo Qae QY QZ Qad QXv QD9 Qg2 Qjz Qabv Qeg QaF Qb4 QaN Qdj Qaa Qac Qah QaV QJ Qaf QG QQ QN QT Qab QaK Qe9 QU Qaj Qai Qbg Qbf Qcb ProtectedGlobal Qag Qa2.
Import QzP QEF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section RegisteredTail.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo/\ len=Yc6 bo arr)).
End RegisteredTail.
End QQN.
Module QbJx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qn3 QqG Qao Qcc QbX QbY Qbl Qav Qe2 QZ QY Qdj Qb4 QaN Qaa QJ Qaf QG QQ QN QT Qab Qe9 QU Qaj Qai Qbf Qa2 Qah Qac QaK QaiL QNd Qi0 QXw QKd QaF3 Qno QjM.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QyM QacO Q9h QgI Qbe QcD.
Example delegation_prefix_check:reached_prefix_check Yd3c Y5Z Ylr(fun _=>false)YaY=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfpq {F}(en u:state 64 F)q args:code en=Yh ->reached YaY en q u ->YN q(strlit "set_delegation")args ->Yy u=Yy en.
Proof.
intros C At Here.
refine(reached_prefix_sound Yd3c Y5Z Ylr(fun _=>false)YaY en(fun s=>Yy s=Yy en)_ _ _ nested_delegation_excluded _ delegation_prefix_check
en q u C(reached_root _ _)eq_refl At _).
- intros s t E H;exact(eq_trans E H).
- intros p Pure x o y Visit E Run _;exact(eq_trans(Ydq _(@Yhb _)p Pure x y o(YP _ _ C _ _ Visit)Run)E).
- discriminate.
- destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
Qed.
End QbJx.
Module QbJy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import QN QT Qae Qad QQ Qah Qac QJ QQW Q2A Qoy Qcp Qas Qaq Qnq QaB Qhv QY QU QZ Qlx.
Local Opaque Yh guestAst evaluate.
Import QHU QaA8 Qax Qt4 Qga QIw QaU Qfb Qaf Qaa.
Open Scope N_scope.
Import QaO Qbw Qbj.
Import alist.
Fixpoint scoped_discard key(mark:prog 64->bool)allow(p:prog 64):bool:=match p with|Seq a b=>framed key a&&scoped_discard key mark allow a&&scoped_discard key mark allow b|If _ a b=>scoped_discard key mark allow a&&scoped_discard key mark allow b|Dec k _ _ b=>negb(bool_decide(key=k)) &&scoped_discard key mark allow b|DecCall k _ f _ b=>allow f&&negb(bool_decide(key=k)) &&scoped_discard key mark allow b|Call(Some(None,None))f _=>allow f|Store _ _=>true|_=>excludes_site mark allow p end.
Lemma Yfpr {F} key mark allow(closed:forallb(YaG mark allow)(functions guestAst)=true)p:scoped_discard key mark allow p=true ->forall(s t:state 64 F)q,code s=Yh ->reached p s q t ->mark q=true ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
induction p;intro Check;intros st t q C At Q;try solve[exfalso;pose proof(YaU mark allow closed _ _ _ _ C Check At);congruence];destruct(Ya2 _ _ _ _ At)as[(_& ->)|(a&u&Step&More)];try reflexivity;pose proof(Yfi _ _ _ _ C Step)as Cu;cbn[scoped_discard]in Check;repeat rewrite andb_true_iff in Check.
- destruct Check as(D&Ok);inversion Step;subst;rewrite(IHp Ok _ _ _ Cu More Q);apply Y2o,D.
- inversion Step.
- destruct Check as((Fr&L) &R);inversion Step;subst.
+exact(IHp1 L _ _ _ Cu More Q).
+rewrite(IHp2 R _ _ _ Cu More Q);eapply Ybi;[exact Fr|eassumption|exact Logic.I].
- destruct Check as(L&R);inversion Step;subst.
match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst handler]|];try destruct dst;try destruct handler;try solve[exfalso;pose proof(YaU mark allow closed _ _ _ _ C Check At);congruence].
inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer mark allow closed _ _ _ _ _ _ C H Check)as Safe end.
exfalso;pose proof(YaU mark allow closed _ _ _ _ Cu Safe More);congruence.
- destruct Check as((Allowed&D) &Ok);inversion Step;subst.
+match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer mark allow closed _ _ _ _ _ _ C H Allowed)as Safe end.
exfalso;pose proof(YaU mark allow closed _ _ _ _ Cu Safe More);congruence.
+rewrite(IHp Ok _ _ _ Cu More Q);apply Y2o,D.
Qed.
Example copied_warm_key_scope:forallb(YaG Yeq3 Yob)(functions guestAst)=true/\
scoped_discard(strlit "daddr")Yeq3 Yob Ykt=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yfps {F}(mid u y:state 64 F)q key frame p ls rt o:code mid=Yh ->Ya mid(strlit "daddr")key ->reached Ykt mid q u ->Yeq3 q=true ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "daddr")]p ls rt ->let call:=set_locals ls(dec_clock u)in FLOOKUP(globals call)(strlit "ev")=Some(ValWord frame) ->evaluate(p,call)=(o,y) ->Yaf o ->exists en fin tab ret,Yj call frame 168=Word tab/\
reached p call(Yi guestFn_htab_set)en/\Yl en=Yl call/\Ya en(strlit "t")tab/\Ya en(strlit "key")key/\
Ya en(strlit "value")(n2w 1) /\evaluate(Yi guestFn_htab_set,en)=(Some(panSem.Return ret),fin) /\
Yl y=Yl fin/\clock y=clock fin.
Proof.
intros C Word At Mark Enter call Ev Run Flow.
pose proof(YP _ _ C _ _ At)as Cu.
assert(K:Ya u(strlit "daddr")key).
{ unfold Ya;rewrite(Yfpr(strlit "daddr")Yeq3 Yob(proj1 copied_warm_key_scope)Ykt(proj2 copied_warm_key_scope)mid u q C At Mark);exact Word. }
destruct(Ydl u _ _ p ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "daddr"))Cu Enter warm_address_lookup eq_refl eq_refl)as(w& -> &Arg&Bound).
change(Ya u(strlit "daddr")w)in Arg;unfold Ya in Arg,K;rewrite K in Arg;injection Arg as<-.
destruct o as[[| | | |v|tag v|]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YjE(Yi guestFn_warm_address,call)Cu ltac:(vm_compute;reflexivity)_ _ Run v eq_refl). }
destruct warm_address_facts as[Bd Lookup];rewrite Bd in Run.
pose proof(fun Fall=>YaD _ _ call y v Fall Run)as Steps;destruct(Steps eq_refl)as(st&Ins&Exit).
destruct(call_none _ _ call st Ins)as(b&ll&sh&ret&fin&En&Body& ->).
destruct(Ydl call _ _ b ll sh _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]))Cu En Lookup eq_refl eq_refl)as(tab& -> &ReadSlot&T).
destruct(Ydl call _ _ _ ll sh _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))Cu En Lookup eq_refl eq_refl)as(kw&_&Kw&Key).
change(Ya call(strlit "addr")kw)in Kw;unfold Ya in Kw,Bound;change(FLOOKUP(locals call)(strlit "addr")=Some(ValWord key))in Bound;rewrite Bound in Kw;injection Kw as<-.
destruct(Ydl call _ _ _ ll sh _ _ _ 2%nat(strlit "value")(Const(n2w 1))Cu En Lookup eq_refl eq_refl)as(vw&_&Val&V);cbn[eval]in Val;injection Val as<-.
assert(EndFrame:Yl y=Yl fin/\clock y=clock fin).
{ rewrite evaluate_eqn in Exit;cbn[evaluate_body eval]in Exit;destruct(_<=?_)in Exit;injection Exit as _<-;split;reflexivity. }
assert(Reached:reached(Yi guestFn_warm_address)call(Yi guestFn_htab_set)(set_locals ll(dec_clock call))).
{ rewrite Bd;eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact En]. }
exists(set_locals ll(dec_clock call)),fin,tab,ret.
exact(conj(YeeL call _ frame 168 tab Ev ReadSlot)(conj Reached(conj eq_refl(conj T(conj Key(conj V(conj Body EndFrame))))))).
Qed.
Import Qab.
Theorem Yfpt {F}(mid u y:state 64 F)q key frame p ls rt o lower(P:state 64 F->Prop)(saved:word 64->Prop):code mid=Yh ->Ya mid(strlit "daddr")key ->reached Ykt mid q u ->Yeq3 q=true ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "daddr")]p ls rt ->let call:=set_locals ls(dec_clock u)in FLOOKUP(globals call)(strlit "ev")=Some(ValWord frame) ->evaluate(p,call)=(o,y) ->Yaf o ->lower<=clock y ->P call ->
(forall s t,mapped s ->Yl t=Yl s ->P s ->P t) ->mapped call ->
(forall en fin tab ret,reached p call(Yi guestFn_htab_set)en ->Yl en=Yl call ->Yj en frame 168=Word tab ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->Ya en(strlit "value")(n2w 1) ->evaluate(Yi guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->P en ->P fin/\forall a,saved a ->memory fin a=memory en a) ->P y/\forall a,saved a ->memory y a=memory call a.
Proof.
intros C Key At Mark Enter call Ev Run Good Cut Init Move Mc Insert.
destruct(Yfps mid u y q key frame p ls rt o C Key At Mark Enter Ev Run Good)as(en&fin&tab&ret&Slot&Reach&Before&T&K&V&Exec&After&Time).
assert(SlotE:Yj en frame 168=Word tab).
{ unfold Yj in*;rewrite(f_equal(@memory _ _)Before:memory en=memory call);exact Slot. }
destruct(Insert en fin tab ret Reach Before SlotE T K V Exec ltac:(lia)(Move call en Mc Before Init))as(Post&Keep).
split;[apply(Move fin y(YQ _ _ _ _ Exec(path_mapped _ _ _ _ Mc Reach))After Post)|].
intros a S;rewrite(f_equal(@memory _ _)After:memory y=memory fin), (Keep a S),(f_equal(@memory _ _)Before:memory en=memory call);reflexivity.
Qed.
End QbJy.
Module QbJz.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac QZ8 Qt4 QCe Qbm Qa0 Qad Qae Qpm Qbb QdI Qabx QaH QcQ Qih Qbe Qak Qah.
Import QHU QbJy Qga Qbj Qax QaA8 Qbw Qam Qabx Qih Qac Qao QWJ.
Local Opaque Yh evaluate.
Example warm_prefix_plan:excludes_site Yeq3 Yob(Yd8L 100)=true/\
excludes_site Yeq3 Yob(Yd8L 3000)=true/\
excludes_site Yeq3 Yob Yjm=true/\
Yob(strlit "warm_address")=true/\Yob(strlit "is_warm_address")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfpu {F}(copied paid:state 64 F)q frame:code copied=Yh ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord frame) ->reached Ykt copied q paid ->Yeq3 q=true ->globals paid=globals copied/\forall a,a<>(frame+n2w 64)%w ->a<>(frame+n2w 184)%w ->memory paid a=memory copied a.
Proof.
intros C Ev At Mark.
destruct warm_prefix_plan as(Hot&Cold&Later&WarmFn&TestFn).
pose proof(proj1 copied_warm_key_scope)as Closed.
assert(Avoid:forall p(s:state 64 F),code s=Yh ->excludes_site Yeq3 Yob p=true ->reached p s q paid ->False).
{ intros p s Cs Check R;pose proof(YaU _ _ Closed _ _ _ _ Cs Check R);congruence. }
rewrite(proj1 cold_access_shape)in At.
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(p&st&Step&R)];[discriminate Mark|].
inversion Step;subst.
- exfalso;eapply Avoid;[| |exact R];[exact C|eapply Yer;[exact Closed|exact C|eassumption|exact TestFn]].
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&Look&_)end.
assert(Fn:FLOOKUP Yh(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yi guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as BodyEq;rewrite BodyEq in*.
match goal with E:evaluate(Yi guestFn_is_warm_address,?x)=(_,?z) |- _=>pose proof(Yd8J x z _ C E)as Data end.
lazymatch type of R with reached _ ?x _ _=>set(mid:=x)in*end.
assert(Mem:memory mid=memory copied)by exact(f_equal fst Data).
assert(Glob:globals mid=globals copied)by exact(f_equal snd Data).
assert(Cm:code mid=Yh)by exact(Yfi _ _ _ _ C Step).
rewrite(proj2 cold_access_shape)in R.
destruct(Ya2 _ _ _ _ R)as[(<- &_)|(p1&s1&SeqEdge&R1)];[discriminate Mark|].
inversion SeqEdge;subst.
2:{ exfalso;eapply Avoid;[exact(Yfi _ _ _ _ Cm SeqEdge)|exact Later|exact R1]. }
destruct(Ya2 _ _ _ _ R1)as[(<- &_)|(p2&s2&Choice&R2)];[discriminate Mark|].
inversion Choice;subst;match type of R2 with reached(if ?b then _ else _)_ _ _=>destruct b end.
{ exfalso;exact(Avoid _ _ Cm Hot R2). }
destruct(Ya2 _ _ _ _ R2)as[(<- &_)|(p3&s3&Pay&R3)];[discriminate Mark|].
inversion Pay;subst.
{ exfalso;exact(Avoid _ _ Cm Cold R3). }
destruct(Ya2 _ _ _ _ R3)as[(_& <-)|(p4&s4&Warm&R4)].
2:{ inversion Warm;subst;exfalso;eapply Avoid;[exact(Yfi _ _ _ _(Yfi _ _ _ _ Cm Pay)Warm)|eapply Yer;[exact Closed|exact(Yfi _ _ _ _ Cm Pay)|eassumption|exact WarmFn]|exact R4]. }
match goal with E:evaluate(Yd8L 3000,_)=(None,?z) |- _=>destruct(Yc5 mid z None _ _ E)as(pc&l&sh&rv&done_& (vals&_&L&_) &Call&Fr&Names)end.
assert(Fee:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cm Fee L)as BodyEq2;rewrite BodyEq2 in Call.
assert(Evm:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord frame))by(now rewrite Glob).
destruct(YID(set_locals l(dec_clock mid))done_ frame rv Evm Call)as(G&Word).
split;[change(globals(Yl s3)=globals copied);rewrite Fr;exact(eq_trans G Glob)|].
intros a A B;change(memory(Yl s3)a=memory copied a);rewrite Fr;exact(eq_trans(Word a A B)(f_equal(fun m=>m a)Mem)).
Qed.
Import QEF Qap QZ QY.
Import Parameters.
Definition Yfpv {F}(s:state 64 F)frame msg:=exists tab,Yj s frame 168=Word tab/\Yys s msg tab/\
w2n msg+176<=scratchStart/\w2n tab+88<=scratchStart.
Theorem Yfpw {F}(mid u en:state 64 F)q frame msg tab:code mid=Yh ->FLOOKUP(globals mid)(strlit "ev")=Some(ValWord frame) ->YH frame ->reached Ykt mid q u ->Yeq3 q=true ->Yl en=Yl u ->Yfpv mid frame msg ->Yj en frame 168=Word tab ->Yys en msg tab.
Proof.
intros C Ev(Lo&Hi&Al)At Mark Same(w&Handle& (Slot&Head) &Msg&Tab)Seen.
pose proof(proj2(Yfpu mid u q frame C Ev At Mark))as Keep.
assert(Dim:w2n frame+280<=dimword 64)by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(WordFrame:forall base off,w2n base+off+8<=dimword 64 ->w2n base+off<>w2n frame+64 ->w2n base+off<>w2n frame+184 ->Yj en base off=Yj mid base off).
{ intros base off Limit A B;unfold Yj;rewrite(f_equal(@memory _ _)Same:memory en=memory u);apply Keep;intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
rewrite(WordFrame frame 168 ltac:(lia)ltac:(lia)ltac:(lia)),Handle in Seen;injection Seen as<-.
split;[rewrite(WordFrame msg 152 ltac:(lia)ltac:(lia)ltac:(lia));exact Slot|rewrite(WordFrame w 72 ltac:(lia)ltac:(lia)ltac:(lia));exact Head].
Qed.
End QbJz.
Module QLF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbo QY QZ.
Open Scope N_scope.
Import QFE QaI Qas Qfh Qa3 Qaq Qae QaA Qbq QbQ Qad QaR Qbh QEF QbJz Qbb Qap.
Definition Yfpx {F}(s:state 64 F)frame msg:=exists tab,Yj s frame 168=Word tab/\Yys s msg tab.
Theorem Yfpy {F}(gate mid:state 64 F)frame msg bs tx fence first key owns:Y7 gate bs tx msg fence first owns ->Yo gate key ->YH frame ->YdH gate mid(w2n key)20 ->w2n key+24<=scratchStart ->Yfpx gate frame msg ->Yfpv mid frame msg.
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Ptr(Lo&Hi&Al)Keep Room(tab&Slot& (Field&Head)).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
inversion Warm as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_&S) &Bytes&_);change(Yj gate msg 152=Word(Yx item))in S.
rewrite Field in S;injection S as ->.
destruct(proj1(proj1 Gr item(in_or_app(os++fs) (item::rest)item(or_intror(or_introl eq_refl)))))as(L&Width&Wide&Live).
pose proof(Ycw _ _ _ _ _ _ Live L Wide(Yx item)88(or_introl(conj eq_refl eq_refl)))as Size.
assert(FrameEnd:w2n frame+280<=dimword 64)by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
exists(Yx item);unfold Yys,Yj in*;split.
- rewrite Keep;[exact Slot|right;rewrite Yq by lia;lia].
- split;[split|lia];rewrite Keep;try assumption;left;rewrite Yq by(pose proof(w2n_lt key);lia);lia.
Qed.
End QLF.
Module QbK0.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaO Qax Qbj Qbw Qds Qbu QacN QdN Qah Qao Qa4 Qb3G.
Section Prefix.
Variables(mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee:prog 64->funname->bool).
Fixpoint site_prefix_check(p:prog 64):bool:=if excludes_site mark allow p then true else match p with|Dec _ _ _ b=>site_prefix_check b|Seq a b=>site_prefix_check a&&site_prefix_check b&&(excludes_site mark allow b||site_invariant_check leaf callee a)
|If _ a b=>site_prefix_check a&&site_prefix_check b|While _ b=>site_prefix_check b&&ordinary_with_bytes b&&site_invariant_check leaf callee b|DecCall _ _ f _ b=>allow f&&(excludes_site mark allow b||callee p f) &&site_prefix_check b|Call(Some(_,None))f _=>allow f|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yy t=Yy s ->P s ->P t.
Hypothesis leaves:forall p,leaf p=true ->Yd0 root start P p.
Hypothesis calls:forall p f args,callee p f=true ->YN p f args ->YcF root start P p f args.
Hypothesis closed:forallb(YaG mark allow)(functions guestAst)=true.
Theorem Yfpz p:site_prefix_check p=true ->forall s q t,code s=Yh ->reached root start p s ->P s ->reached p s q t ->mark q=true ->P t.
Proof.
induction p;intros Check st site fin C Root Init At Mark;cbn[site_prefix_check]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaU mark allow closed _ _ _ _ C Safe At);congruence];try discriminate Check;destruct(Ya2 _ _ _ _ At)as[(_& ->)|(x&u&Edge&Tail)];try exact Init;pose proof(Yfi _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(same st(set_var m val st)eq_refl Init)|exact Tail|exact Mark].
- destruct Check as((L&R) &Prefix);inversion Edge;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|exact Cu|exact Next| |exact Tail|exact Mark].
apply orb_true_iff in Prefix as[Bad|Good];[pose proof(YaU mark allow closed _ _ _ _ Cu Bad Tail);congruence|].
eapply(Yepe root start P same leaf callee leaves calls _ Good);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|eassumption|exact Logic.I].
- destruct Check as(L&R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct Check as((Prefix&Ordinary) &Body).
destruct(Yd9L root start P e p same Ordinary(Yepe root start P same leaf callee leaves calls _ Body)st site fin Root Init At)as(head&AtHead&Live& [(_& ->)|(BodyAt&BodyLive&InBody)]).
+exact Live.
+assert(StartCode:code start=Yh)by(rewrite<-(Ylt _ _ _ _ Root);exact C).
exact(IHp Prefix _ _ _(YP _ _ StartCode _ _ BodyAt)BodyAt BodyLive InBody Mark).
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(YaU mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed&Effect) &Rest);inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(YaU mark allow closed _ _ _ _ Cu Off Tail);congruence.
+apply orb_true_iff in Effect as[Excluded|Paid].
{ pose proof(YaU mark allow closed _ _ _ _ Cu Excluded Tail);congruence. }
eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>lazymatch goal with|-P ?endp=>apply(same z endp eq_refl)end;eapply(calls(DecCall m(shape_of val)m0 l x)m0 l Paid(conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End Prefix.
End QbK0.
Module QbK1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import QG QJ Qaf QQ Qao Qak Qab QT QN Qay Qfb QaU Qbn Qda.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qgg Qyd Q0O QMS Qeb QbC QbE QaNd Q5O Qaa QU Qam Qag ProtectedGlobal Qa2 Qbc.
Import Qbj Qkr QbB QC0 Qbr QcY QzP Qga QMr Qaad QAH Qxj QaA8 Qax QVq QaO Qbw QZ QaL QY QjM QFj QaF Qb3H.
Definition Yfq0(q:prog 64):=match q with|DecCall _ _ name _ _=>bool_decide(name=strlit "get_pre_state_account")
|_=>false end.
Definition Yfq1:=Dec(strlit "recipient")One Yd47 Yepj.
Example noncreation_read_exclusion:forallb(YaG Yfq0 Yob)(functions guestAst)=true/\
excludes_site Yfq0 Yob Yfq1=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yfq2 {F}(en u:state 64 F)ev msg bs q f args:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->YrP en msg bs ->reached YaI en q u ->YN q f args ->Yfq0 q=false.
Proof.
intros C Ev D Link(ptr&Low&High&Target&Dest)Visit Here.
rewrite dispatch_reads_message in Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- &_)|(p&t&First&Tail)];[contradiction|].
inversion First;subst;pose proof(YeI en ev 112 msg Ev D Link)as Read.
match goal with E:eval en _=Some _|- _=>rewrite Read in E;injection E as<- end.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(M:Ya s(strlit "msg")msg)by(unfold s;apply YaS).
assert(Zero:forall w,eval s YLm=Some(ValWord w) ->w=n2w 0).
{ intros w G;change(eval s(Cmp Equal YZT(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s YZT)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YIK s _ 24 v V)as(m&Ptr&T);unfold Ya in Ptr,M;rewrite M in Ptr;injection Ptr as<-.
change(Yj en msg 24=Word v)in T;rewrite Target in T;injection T as<-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(sourceBase<=0)in Low;unfold sourceBase in Low;lia|now injection G]. }
rewrite recipient_prefix in Tail.
destruct(ProofBatch0055.QMr.Yd4A _ _ _ _ _ _ _ _ Zero Here Tail)as(R1&_).
exact(YaU Yfq0 Yob(proj1 noncreation_read_exclusion)Yfq1 s q u C(proj2 noncreation_read_exclusion)R1).
Qed.
End QbK1.
Module QbK2.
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
Import QacP QacS Qt4 QBc QrE Qga QacO Qao QdN Qbu QJ Qaf Qax QQ7 QgI Qbe QcD QbX QbY Qbt Qag Qcc.
Open Scope N_scope.
Import QN QY QZ Qap QLF QbJz QEF Qky.
Import Parameters.
Local Opaque evaluate Yh guestAst.
Import QbK0 Qb3H QbK1.
Definition Yfq3 q:=Yfq0 q||YYz q.
Definition Yfq4 q f:=YbRK f||Yo4 f||Yfq3 q.
Example allocation_prefix_check:forallb(YaG YU6 Yob)(functions guestAst)=true/\
site_prefix_check YU6 Yob Ylr Yfq4 YaI=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Y85(frame msg tab addr:word 64):=addr=(frame+n2w 168)%w \/addr=(msg+n2w 152)%w \/addr=(tab+n2w 72)%w.
End QbK2.
Module QbK3.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd Q9h QqG QbK2 QFj Qcl QaT QaEz Qac.
Lemma Yfq5 {F}(en:state 64 F)ev msg addr:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdT ev ->Yj en ev 112=panSem.Word msg ->w2n addr+8<=w2n ev+192 ->addr<>(msg+n2w 48)%w ->
(forall p s args b ls rt r t,reached YaY en p s ->YN p(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->memory t addr=memory s addr) ->Yboa en addr depth_authorizations.
Proof.
intros M Ev Cells Value Below Apart Delegate initial final At Run.
set(P:=fun s:state 64 F=>memory s addr=memory initial addr).
assert(Same:forall s t:state 64 F,Yy t=Yy s ->P s ->P t).
{ intros s t Eq;unfold P;rewrite(f_equal fst Eq:memory t=memory s);auto. }
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity).
assert(Act:Yd0 YaY en P depth_authorizations).
{ refine(Yyp YaY en P Same YZh Ybof _ _ _ authorization_plan).
- intros p Q s r t Visit Prior E Flow;unfold YZh in Q;apply orb_true_iff in Q as[Pure|Q].
+exact(Same _ _(Ydq _(@Yhb F)p Pure s t r(YP _ _(proj1 M)_ _ Visit)E)Prior).
+pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 M)depth_keeps_active Visit))as Global.
assert(Active:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact(eq_trans Global Ev).
destruct(YbQb p Q)as[Eq|[Eq|Eq]];subst p;pose proof(YKn _ _ _ _ _ E Flow)as ->;unfold P in*.
*rewrite(Yr6 _ _ _ _ _(w2n ev+200)Ms(YdC s _ ev 200 Active)ltac:(rewrite Yq by(pose proof(proj1 Cells);lia);lia)E);
[exact Prior|lia].
*rewrite(Yr6 _ _ _ _ _(w2n ev+192)Ms(YdC s _ ev 192 Active)ltac:(rewrite Yq by(pose proof(proj1 Cells);lia);lia)E);
[exact Prior|lia].
*pose proof(YboX en s ev msg(proj1 M)Ev Dom Value Visit)as Local.
destruct(Yj s ev 72)as[w]eqn:W.
assert(D:memaddrs s(ev+n2w 72)%w)by(rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity).
destruct(YbK s t _ _ _ _(Ybe s _ msg(n2w 48)Local) (YeI s ev 72 w Active D W)E)as(_&_&Keep).
rewrite Keep;[exact Prior|exact Apart].
- intros p f args Q Here s b ls rt r t Visit Prior Enter E Flow;unfold Ybof in Q;apply orb_true_iff in Q as[H|H];apply bool_decide_spec in H;subst f;pose proof(YP _ _(proj1 M)_ _ Visit)as C;pose proof Enter as(vs&_&L&_).
+unfold P in*;rewrite(Delegate p s args b ls rt r t Visit Here Enter E Flow);exact Prior.
+assert(Fn:FLOOKUP Yh(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yi guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
exact(Same _ _(Ydq _(@Yhb F) (Yi guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))t r C E)Prior). }
exact(Act initial None final At eq_refl Run Logic.I).
Qed.
Theorem Yfq6 {F}(en call:state 64 F)ev msg addr:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdT ev ->Yj en ev 112=panSem.Word msg ->w2n addr+8<=w2n ev+192 ->addr<>(msg+n2w 48)%w ->
(forall p s args b ls rt r t,reached YaY en p s ->YN p(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->memory t addr=memory s addr) ->reached YaY en YaI call ->memory call addr=memory en addr.
Proof.
intros M Ev Cells Link Lo Apart Del At.
destruct dispatch_call_origin as(D&Parents).
destruct(Yf2 _ _ _ D Parents YaY en call YaI(proj1 M)eq_refl eq_refl At dispatch_body_marked)as(site&s&R&_& [Bad|(f&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold Yd41 in Name;apply bool_decide_spec in Name;subst f.
apply(Yboc en addr YaY(Ybod en addr(Yfq5 en ev msg addr M Ev Cells Link Lo Apart Del))en site s(proj1 M)(reached_root _ _)R).
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
Qed.
End QbK3.
Module QYQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qn3 QqG Qao Qcc QbX QbY Qbl Qav Qe2 QZ QY Qdj Qb4 QaN Qaa QJ Qaf QG QQ QN QT Qab Qe9 QU Qaj Qai Qbf Qa2 Qah Qac QaK QaiL QNd Qi0 QXw QKd QaF3 Qno QjM.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaF Qga QzP QbK3 QEF QbJz QbK2 Qap.
Definition Yig ev msg tab a:=Y85 ev msg tab a \/a=(msg+n2w 24)%w \/a=(msg+n2w 32)%w.
Theorem Yfq7 {F}(en call:state 64 F)ev msg bs tab:mapped en ->YF en ev ->YdT ev ->YH ev ->Yj en ev 112=Word msg ->YrP en msg bs ->Yj en ev 168=Word tab ->Yys en msg tab ->w2n msg+176<=w2n tab ->w2n tab+88<=scratchStart ->
(forall p s args b ls rt r t,reached YaY en p s ->YN p(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->forall a,Yig ev msg tab a ->memory t a=memory s a) ->reached YaY en YaI call ->YrP call msg bs/\Yj call ev 168=Word tab/\Yys call msg tab.
Proof.
intros M Ev Cells(Lo&Hi&Al)Link(ptr&Low&High&Src&Dest)Handle(Slot&Head)Floor Bound Del To.
assert(Dim:w2n ev+280<=dimword 64)by exact(proj1 Cells).
assert(Frame:forall a,Yig ev msg tab a ->memory call a=memory en a).
{ intros a Member;refine(Yfq6 en call ev msg a M Ev Cells Link _ _ _ To).
- destruct Member as[[Eq|[Eq|Eq]]|[Eq|Eq]];subst a;rewrite Yq by lia;lia.
- intros E;apply(f_equal w2n)in E;destruct Member as[[Eq|[Eq|Eq]]|[Eq|Eq]];subst a;rewrite !Yq in E by lia;lia.
- intros p s args b ls rt r t At H Enter Run Flow;exact(Del p s args b ls rt r t At H Enter Run Flow a Member). }
unfold Yys,YrP,Yj in*.
split;[exists ptr;split;[exact Low|split;[exact High|split]]|split;[|split]];rewrite Frame by(unfold Yig,Y85;tauto);assumption.
Qed.
End QYQ.
Module QbK4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import QG QJ Qaf QQ Qao Qak Qab QT QN Qay Qfb QaU Qbn Qda.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qgg Qyd Q0O QMS Qeb QbC QbE QaNd Q5O Qaa QU Qam Qag ProtectedGlobal Qa2 Qbc.
Import Qbj Qkr QbB QC0 Qbr QcY QzP Qga QMr Qaad QAH Qxj QaA8 Qax QVq QaO Qbw QZ QaL QY QjM QFj QaF Qb3H Qb3I QbJs QHU QBc QrE.
Lemma Yfq8 q f args:YYz q=true ->YN q f args ->YxM f=true/\f<>strlit "memcpy" /\Y1h q f=true.
Proof.
intros Primary Here.
assert(Outer:Y1h q f=true).
{ unfold Y1h;rewrite Primary;destruct(negb _),(bool_decide _);reflexivity. }
split;[|split;[|exact Outer]];clear Outer;destruct q;cbn[YYz]in Primary;try discriminate;destruct Here as[<- <-];repeat match type of Primary with context[match ?v with _=>_ end]=>destruct v;try discriminate Primary end;apply andb_true_iff in Primary as[_ FQ];apply orb_true_iff in FQ as[FQ|FQ];apply bool_decide_spec in FQ;subst;first[reflexivity|discriminate].
Qed.
End QbK4.
Module QbK5.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbu QDU Qah QJ Qaf Qao QN QT Qds Qir QQ QG Qaa Qac Qab QQw QbK0 Qax.
Theorem Yfq9 {F} root(start:state 64 F)(P:state 64 F->Prop)mark allowed leaf allow p:mapped start ->
(forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->Yd0 root start P q) ->
(forall site f args,allow site f=true ->YN site f args ->YcF root start P site f args) ->forallb(YaG mark allowed)(functions guestAst)=true ->site_prefix_check mark allowed leaf allow p=true ->forall st site fin,reached root start p st ->P st ->reached p st site fin ->mark site=true ->P fin.
Proof.
intros M Move Leaves Calls Closed Check.
set(Live:=fun x:state 64 F=>exists u,mapped u/\P u/\memaddrs u=memaddrs start/\be u=be start/\Yy x=Yy u).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->Live x ->Live y).
{ intros x y G(u&Mu&Pu&Du&Bu&Gu);exists u;exact(conj Mu(conj Pu(conj Du(conj Bu(eq_trans G Gu))))). }
assert(Get:forall q x,reached root start q x ->Live x ->P x).
{ intros q x At(u&Mu&Pu&Du&Bu&Eq).
refine(Move u x Mu Eq _ _ Pu);[rewrite Du,(proj2 M),(proj2(path_mapped _ _ _ _ M At));reflexivity|rewrite Bu;exact(reached_byte_order _ _ _ _ At)]. }
assert(Pack:forall x,mapped x ->be x=be start ->P x ->Live x).
{ intros x Mx B Px;exists x;split;[exact Mx|split;[exact Px|split;[rewrite(proj2 Mx),(proj2 M);reflexivity|auto]]]. }
assert(Run:forall st site fin,code st=Yh ->reached root start p st ->Live st ->reached p st site fin ->mark site=true ->Live fin).
{ refine(Yfpz mark allowed leaf allow root start Live Same _ _ Closed p Check).
- intros q Leaf x r t At Prior E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t(YQ _ _ _ _ E Mx)).
+exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+exact(Leaves q Leaf x r t At(Get q x At Prior)E Flow).
- intros q f args Test Here x b ls rt r t At Prior Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t(YQ _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))).
+exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+exact(Calls q f args Test Here x b ls rt r t At(Get q x At Prior)Enter E Flow). }
intros st site fin At Prior To Mark.
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(Get site fin(Yn _ _ _ _ _ _ At To)).
exact(Run st site fin(proj1 Ms)At(Pack st Ms(reached_byte_order _ _ _ _ At)Prior)To Mark).
Qed.
End QbK5.
Module QbK6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QYO Qbg QZ QaF Qac Qaa Qad QQB QaU Q9h QqG QgI Qbe Qah QcD Qdj Qn3 QdN Qbu QQ7 Qbn QbY Qap Qd5 QaG QaL Qak QY QU Qcc Qag QJ Qao Qaf Qab QQ Qbt QG QN QT QbX Qdd QcY Qam.
Open Scope N_scope.
Local Opaque evaluate.
Import Qb3C QOv Qn1 QeJ QfG QaR Qic QfJ Qaq Qga QBc QrE QVq Qb3E QcR QdT Qb0I Qjn QbP Qg2 Qa2 Qae QbA Qa9 QJs QJx Qt4 Qb3F QHU QbK5 QbK0 QbK2 Qb3H QbK1 QacS.
Definition YfqA q f:=if Yfq3 q then true else if Yo4 f then true else arithmetic_reader 8 f.
Example allocation_scan_checked:site_prefix_check YU6 Yob Ylr YfqA YaI=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfqB {F}(en gate:state 64 F)ev msg tab bs pl rows n bo arr tx log buf ws dir floor packet bytes fence first owns:let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA s msg in
let words:=fun s:state 64 F=>forall a,Y85 ev msg tab a ->memory s a=memory en a in
mapped en ->YF en ev ->YH ev ->YdT ev ->w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->owns fence(w2n first-w2n fence) ->scan en ->
(forall q f args,Yfq3 q=true ->YN q f args ->YcF YaI en(fun s=>scan s/\ words s)q f args) ->reached YaI en Yy8 gate ->scan gate/\words gate.
Proof.
intros scan words M Ev Rec Cells Msg Tab Region Seed Data AtGate.
assert(Same:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->scan s/\words s ->scan t/\words t).
{ intros s t Ms Eq D B(Gr&Keep);split.
- exact(Yyd s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ms(f_equal fst Eq)(f_equal snd Eq)D B Region Gr).
- intros a Member;rewrite(f_equal fst Eq:memory t=memory s);now apply Keep. }
refine(Yfq9 YaI en(fun s=>scan s/\words s)YU6 Yob
Ylr YfqA YaI M Same _ _(proj1 allocation_prefix_check)allocation_scan_checked
en Yy8 gate(reached_root _ _) (conj Seed(fun a _=>eq_refl))AtGate eq_refl).
- intros q Pure x o y At Prior Run Flow;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(path_mapped _ _ _ _ M At)as Mx.
exact(Same x y Mx(Ydq no_reads Yhb q Pure x y o(proj1 Mx)Run)D B Prior).
- intros q f args Test Here;unfold YfqA in Test.
destruct(Yfq3 q)eqn:Query;[exact(Data q f args Query Here)|].
destruct(Yo4 f)eqn:Fee.
+intros x p ls rt o y At(Gr&Keep)Enter Run Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 Gr))as(hp&os&fs&warm&Ptr&Al&Max&_).
pose proof(Yeq1 x y _ _ _ _ _ _(proj1 Mx)Fee Enter Run)as G.
assert(Top:Yo y hp)by(unfold Yo;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Cur:YF x ev)by(unfold YF;rewrite(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Ev).
assert(Outside:forall a,(forall i,List.In i[64;72;184;192] ->a<>(ev+n2w i)%w) ->memory y a=memory x a).
{ intros a Sep;exact(Yg3 p(set_locals ls(dec_clock x))a(proj1 Mx)
(Yd9R x f args p ls rt ev a(proj1 Mx)Cur Cells Sep Fee Enter)
(_,_) (reached_root _ _)(Qbt.checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run). }
pose proof(proj1 Rec)as Lo;pose proof(proj1 Cells)as Hi;change(w2n hp<=scratchStart)in Max.
split.
*refine(Yep1 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp hp 48
ltac:(lia)ltac:(lia)ltac:(lia)Mx(proj1 Gr)(proj2 Gr)Region Ptr Top Al(conj(N.le_refl _)Max)
(fun k I=>G k(or_intror I))D B _).
intros a Fit _;apply Outside;intros i I E;apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in E by lia;lia.
*intros a Member;rewrite Outside;[now apply Keep|].
intros i I E;apply(f_equal w2n)in E;destruct Member as[Eq|[Eq|Eq]];subst a;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in E by lia;lia.
+intros x p ls rt o y At Prior(vs&Args&Look&Tick)Run Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
rewrite(proj1 Mx)in Look;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Same x y Mx(YbV 8 f Test vs p ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)D B Prior).
Qed.
End QbK6.
Module QLi.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QU Qam Qt4 Qb3I QJ Qaf Qyd Qgg QaA8 Qax QN QT QbF QdB QacH Qga Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qao Qb3H QHU QrE Qb3J.
Definition YfqC f:=Yob f&&negb(bool_decide(f=strlit "warm_address")).
Example warm_set_exclusion:forallb(YaG(Yepg warm_addresses)YfqC)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfqD {F}(x a:state 64 F)f args body ls rt:code x=Yh ->YxM f=true ->QJ.entry_call x f args body ls rt ->reached body(set_locals ls(dec_clock x))(YkA warm_addresses)a ->f=strlit "warm_address".
Proof.
intros C W En At;destruct(decide(f=strlit "warm_address"))as[E|N];[exact E|].
assert(Out:YfqC f=true).
{ unfold YxM in W;apply existsb_exists in W as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
pose proof(Yer _ _ warm_set_exclusion _ _ _ _ _ _ C En Out)as Safe.
pose proof(YaU _ _ warm_set_exclusion body(set_locals ls(dec_clock x))_ _ C Safe At)as Bad;discriminate Bad.
Qed.
Lemma YfqE q f args:Yeq3 q=true ->YN q f args ->f=strlit "warm_address" /\ args=[Var Local(strlit "daddr")].
Proof.
destruct q;cbn[Yeq3];try discriminate;intros Test[<- <-].
repeat match type of Test with context[match ?v with _=>_ end]=>destruct v;try discriminate Test end.
apply andb_true_iff in Test as[A B];apply bool_decide_spec in A,B;subst;auto.
Qed.
Lemma YfqF q f args:Yepv q=true ->YN q f args ->f=strlit "ext_code_of" /\ args=[Var Local(strlit "daddr")].
Proof.
destruct q;cbn[Yepv];try discriminate;intros Test[<- <-].
repeat match type of Test with context[match ?v with _=>_ end]=>destruct v;try discriminate Test end.
apply andb_true_iff in Test as[A B];apply bool_decide_spec in A,B;subst;auto.
Qed.
Theorem YfqG {F}(mid u a:state 64 F)q f args p ls rt key top owns tab:code mid=Yh ->aligned 3 key ->w2n key+24<=w2n top ->Ya mid(strlit "daddr")key ->reached Ykt mid q u ->YxM f=true ->YMz q f=true ->YN q f args ->QJ.entry_call u f args p ls rt ->reached p(set_locals ls(dec_clock u))(YkA tab)a ->
(tab=Ysw \/tab=block_reads) ->Ya a(strlit "addr")key/\Yb6 20(Yah owns key top)key.
Proof.
intros C Al Size Word At W Mark Here En Inside Read.
unfold YMz in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Delegated|Warm].
- destruct(YfqF q f args Delegated Here)as[-> ->].
exact(Yepx mid u a q p ls rt tab key top owns C Word Al Size At Delegated En Inside Read).
- destruct(YfqE q f args Warm Here)as[-> ->].
pose proof(YP _ _ C _ _ At)as Cu.
pose proof(Yer _ _ read_helpers_closed _ _ _ _ _ _ Cu En eq_refl)as Safe.
pose proof(YaU _ _ read_helpers_closed p(set_locals ls(dec_clock u))_ _ Cu Safe Inside)as Bad.
destruct Read as[->| ->];discriminate Bad.
Qed.
Lemma YfqH q f args:YxM f=true ->Y1h q f=true ->YN q f args ->f<>strlit "warm_address".
Proof.
intros W Test H ->.
unfold Y1h in Test;rewrite W in Test.
change((YYz q||Yeq2 q)=true)in Test.
apply orb_true_iff in Test as[T|T].
- destruct q;cbn[YYz]in T;try discriminate T.
destruct H as[->_];repeat match type of T with context[match ?v with _=>_ end]=>destruct v;try discriminate T end.
apply andb_true_iff in T as[_ Bad];discriminate Bad.
- destruct q;cbn[Yeq2]in T;try discriminate T;destruct H as[->_];discriminate T.
Qed.
End QLi.
Module QbK7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb31 QeJ QZa Q1i QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qob QbT Qaz QxR QE3 Qew QdR QAR Qjw Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body:= (Yi guestFn_get_code).
Import QaH Qaap Qar QaA QaI Qbh Qas2 Qc6 Qgg Qb34 Qoy Qaq Qas QaW Qa9 QbA Qb9 Qae QY Qa3 QZ QaQ QU QbF Ql5 Qbq QbQ QaP.
Import lemmas.
Import Qn0 Qbh Qoy Qf6 Qbd Qw5 QA7 Qbs QbK2 Qap Qad.
Lemma YfqI {F}(s:state 64 F)bs tx msg fence first owns frame tab:Y7 s bs tx msg fence first owns ->Yj s msg 152=Word tab ->YH frame ->w2n msg<=w2n tab ->exists hp,Yo s hp/\w2n hp<=w2n Yz/\forall a,Y85 frame msg tab a ->
(a=(frame+n2w 168)%w/\w2n a=w2n frame+168/\scratchStart<=w2n a) \/
(w2n msg<=w2n a/\w2n a+8<=w2n hp).
Proof.
intros(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot(Lo&Hi&Al)Floor.
inversion Warm as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_&S) &Bytes&Stride);change(Yj s msg 152=Word(Yx item))in S.
rewrite Slot in S;injection S as ->.
destruct(proj1(proj1 Gr item(in_or_app(os++fs) (item::rest)item(or_intror(or_introl eq_refl)))))as(L&Width&Wide&Live).
pose proof(Ycw _ _ _ _ _ _ Live L Wide(Yx item)88(or_introl(conj eq_refl eq_refl)))as Size.
exists hp;split;[exact H|split;[exact Max|]].
intros a[E|[E|E]];subst a.
- left;split;[reflexivity|];rewrite Yq by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QbK7.
Module QbK8.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzv QbG Qav Qew QgG Qfc Qbt Qab QQ Qaj Qaf QJ Qao QG Qaa Qac QeD QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Local Example optional_decl:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example empty_decl:FLOOKUP Yh(strlit "acct_empty")=Some([],(Yi guestFn_acct_empty,One)).
Proof. vm_compute;reflexivity. Qed.
Local Definition YfqJ f:=bool_decide(f=strlit "get_account_optional")||bool_decide(f=strlit "acct_empty").
Local Example read_account_checked:checked_frame_control(fun _=>false)YfqJ(Yi guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfqK input ctxt initial k s t ret a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)(Yi guestFn_acct_empty)s ->scratchStart<=w2n a ->evaluate(Yi guestFn_acct_empty,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Decls Visit Above Run.
set(start:=set_clock k initial)in*.
assert(Map:mapped start).
{ split.
- change(code initial=Yh);exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(YR guestAst _ initial Decls). }
pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Make&Rest&Tail&Frame&Tick).
lazymatch type of Args with extra.OPT_MMAP _ ?es=_=>set(operands:=es)in*end.
assert(Here:YN(Yi guestFn_acct_empty)(strlit "acct_new")operands)by(split;reflexivity).
assert(Entry:QJ.entry_call s(strlit "acct_new")operands body ls rt).
{ exists vs;split;[exact Args|split;[exact Lookup|eapply Yao3;exact Run]]. }
assert(Root:YhR start(strlit "empty_trie_root")).
{ change(YhR initial(strlit "empty_trie_root")).
eapply(Y1A _ guestAst _ initial false);[discriminate|exact Decls|vm_compute;reflexivity]. }
pose proof(Ybo9 start s _ _ body ls rt a Map(Qav.Yae _ _ _ Decls)Root Visit Here Entry Above)as Writes.
pose proof(Yg3 body(set_locals ls(dec_clock s))a Code Writes(body,set_locals ls(dec_clock s))(reached_root _ _)
(Qbt.checked_callee _ _ _ _ _ _ Code Entry)_ _ Make)as Keep.
change(memory(Yl t)a=memory s a).
rewrite Frame,(YjL _ _ _ _ Tail);exact Keep.
Qed.
Definition YfqL {F} root(start:state 64 F)a:Prop:=forall s t value,reached root start(Yi guestFn_get_account_optional)s ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return value),t) ->memory t a=memory s a.
Theorem YfqM input ctxt initial k root scope s t ret a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start root scope ->YfqL root scope a ->reached root scope(Yi guestFn_get_account)s ->scratchStart<=w2n a ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Decls start Root Optional Visit Above Run.
assert(Code:code start=Yh).
{ change(code initial=Yh);exact(evaluate_decls_functions _ guestAst initial Decls). }
pose proof(YP QG.entry_call start Code _ _ Root)as ScopeCode.
set(P:=fun u:state 64 HostMemory.HostMemory=>memory u a=memory s a).
assert(Calls:Yxj root scope P YfqJ).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold YfqJ in Allowed;apply orb_true_iff in Allowed as[Name|Name];apply bool_decide_spec in Name;subst f.
- unfold lookup_code in Lookup;rewrite optional_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
unfold P in*;change(memory v a=memory s a).
rewrite(Optional u v value At Eval);exact Before.
- unfold lookup_code in Lookup;rewrite empty_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
unfold P in*;change(memory v a=memory s a).
rewrite(YfqK input ctxt initial k u v value a Decls(Yn _ _ _ _ _ _ Root At)Above Eval);exact Before. }
exact(YLL root scope P ScopeCode(fun _=>false)YfqJ
Calls ltac:(intros p No;discriminate No)_ read_account_checked s t _ Visit Run Logic.I eq_refl).
Qed.
End QbK8.
Module QbK9.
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
Import Qya Qcy Qag QaMn Qvr Qav Qaj QaP QaMu Qvu QQ QQ7 Qcz Qai Qaqa Qaf QfZ Qao QJ Qaa QN Qae QaU QaMo QG Qam Qgc QaYX Qaqb Qad Qgn.
Open Scope N_scope.
Local Opaque guestAst Yh evaluate.
Import QT QbK2 QbK7 QaR Qap QZ QY QxK QbK8 QdI QZ9 Qan.
Theorem YfqN input ctxt s0 k en last rv nib frame msg tab bs tx fence first owns sp lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->Y7 en bs tx msg fence first owns ->Yj en msg 152=Word tab ->YH frame ->w2n msg<=w2n tab ->w2n msg+176<=scratchStart ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n frame+168 ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n msg ->w2n YG<=w2n msg ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall a,Y85 frame msg tab a ->memory last a=memory en a.
Proof.
intros D start At Gr Slot Rec Order Room Sp Cap Nib NBound Sponge U P Run Time a Member.
destruct(YfqI en bs tx msg fence first owns frame tab Gr Slot Rec Order)as(hp&H&Max&Bounds).
destruct(Bounds a Member)as[(_&Off&High)|(Lo&End)].
- exact(Ye0g input ctxt s0 k en last rv nib a hp sp lower D At High H Max Sp ltac:(lia)U P Time Nib ltac:(lia)Run).
- refine(YjW en last a rv(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yh)_ _ At)_ Run).
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max End Nib ltac:(lia)ltac:(lia)U P Run Time).
Qed.
Theorem YfqO input ctxt s0 k en last rv frame msg tab bs tx fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_acct_empty)en ->mapped en ->Y7 en bs tx msg fence first owns ->Yj en msg 152=Word tab ->YH frame ->w2n msg<=w2n tab ->evaluate(Yi guestFn_acct_empty,en)=(Some(panSem.Return rv),last) ->forall a,Y85 frame msg tab a ->memory last a=memory en a.
Proof.
intros D start At M Gr Slot Rec Order Run a Member.
destruct(YfqI en bs tx msg fence first owns frame tab Gr Slot Rec Order)as(hp&H&Max&Bounds).
destruct(Bounds a Member)as[(_&_&High)|(Lo&End)].
- exact(YfqK input ctxt s0 k en last rv a D At High Run).
- exact(YWv en last hp rv M H Max Run a ltac:(lia)).
Qed.
Theorem YfqP {F}(en last:state 64 F)rv buf frame msg tab bs tx fence first owns:code en=Yh ->Y7 en bs tx msg fence first owns ->Yj en msg 152=Word tab ->YH frame ->w2n msg<=w2n tab ->w2n msg+176<=scratchStart ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n msg ->evaluate(Yi guestFn_sk_make,en)=(Some(panSem.Return rv),last) ->forall a,Y85 frame msg tab a ->memory last a=memory en a.
Proof.
intros C Gr Slot Rec Order Room Buf Before Run a Member.
destruct(YfqI en bs tx msg fence first owns frame tab Gr Slot Rec Order)as(hp&H&Max&Bounds).
apply(proj2(Yjw en last buf rv C Buf ltac:(pose proof(w2n_lt msg);lia)Run));right.
destruct(Bounds a Member)as[(_&_&High)|(Lo&End)];lia.
Qed.
End QbK9.
Module QbKA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb31 QeJ QZa Q1i QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qob QbT Qaz QxR QE3 Qew QdR QAR Qjw Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body:= (Yi guestFn_get_code).
Import QaH Qaap Qar QaA QaI Qbh Qas2 Qc6 Qgg Qb34 Qoy Qaq Qas QaW Qa9 QbA Qb9 Qae QY Qa3 QZ QaQ QU QbF Ql5 Qbq QbQ QaP.
Import lemmas.
Import Qn0 Qbh Qoy Qf6 Qbd Qw5 QA7 Qbs.
Definition warm_peer_frame {F}(s t:state 64 F)msg:=forall h ws,List.Forall2(YaR s msg)message_access_rows ws ->
(forall r,List.In r ws ->Ybd s h r) ->forall r,List.In r ws ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a.
Theorem YfqQ {F}(s t:state 64 F)bs tx msg fence first owns tab:Y7 s bs tx msg fence first owns ->Yj s msg 152=Word tab ->
(forall a,YB fence(w2n first-w2n fence)a ->memory t a=memory s a) ->warm_peer_frame s t msg ->Yj t msg 152=Yj s msg 152/\Yj t tab 72=Yj s tab 72.
Proof.
intros(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Words Peers.
inversion Warm as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_&S) &Bytes&Stride);change(Yj s msg 152=Word(Yx item))in S.
rewrite Slot in S;injection S as ->.
assert(Ready:forall r,List.In r(item::rest) ->Ybd s hp r).
{ intros r InR;exact(proj1(proj1 Gr r(in_or_app(os++fs) (item::rest)r(or_intror InR)))). }
destruct(Ready item(or_introl eq_refl))as(L&Width&Wide&Live).
pose proof(Ycw _ _ _ _ _ _ Live L Wide(Yx item)88(or_introl(conj eq_refl eq_refl)))as Size.
unfold Yj;split.
- apply Words;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- refine(Peers hp(item::rest)Warm Ready item(or_introl eq_refl) (Yx item)88 _(or_introl(conj eq_refl eq_refl))_).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import QzI Qap Qad.
Theorem YfqR {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:Y7 s bs tx msg fence first owns ->
((List.In spec(block_rows++[YaF]) /\Yj s bs(record_offset spec)=Word dst) \/
(List.In spec tx_rows/\Yj s tx(record_offset spec)=Word dst)) ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Choice M D K V Run a Hi.
assert(Bound:exists r,List.In r((os++fs)++ws) /\Yx r=dst).
{ destruct Choice as[(InS&Slot)|(InS&Slot)].
- destruct(Ybn s bs _ _ spec Block InS)as(pre&r&post& -> & ((_&S) &_)).
exists r;split;[apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;now left|rewrite Slot in S;congruence].
- destruct(Ybn s tx _ _ spec Tx InS)as(pre&r&post& -> & ((_&S) &_)).
exists r;split;[apply in_or_app;left;apply in_or_app;right;apply in_or_app;right;now left|rewrite Slot in S;congruence]. }
destruct Bound as(r&InR& <-).
exact(YLl s t hp r key value ret(proj1(proj1 Gr r InR))H Max M D K V Run a Hi).
Qed.
End QbKA.
Module QbKB.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QawE Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QG8 Qj7 Qn0 Qep Qez QDs QSn Qb3j.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QeJ Qb3k QtL Qb3l Qb3 QbKA QZX QSn QbK2 Qap.
Import Parameters.
Theorem YfqS {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)owns frame tab spec dst key value ret:owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->YH frame ->Yj s msg 152=Word tab ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
((List.In spec(block_rows++[YaF]) /\Yj s bs(record_offset spec)=Word dst/\Yeoc s tx spec owns key) \/
(List.In spec tx_rows/\Yj s tx(record_offset spec)=Word dst/\List.In(record_offset spec)[8;24;40;56] /\
w2n key+record_key_size spec<=dimword 64/\
(forall x,Ycz key(record_key_size spec)x ->exists b len,owns b len/\YB b len x))) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->forall a,Y85 frame msg tab a ->memory t a=memory s a.
Proof.
intros Bs Tx Fence M Rec Tab Scan Choice D K V Run a Member.
destruct(Y0j s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan)as(Runtime&Cat).
destruct Member as[->|Low].
- refine(YfqR s t bs tx msg fence first owns spec dst key value ret Runtime _ M D K V Run _ _).
+tauto.
+destruct Rec as(Lo&Hi&_);change(w2n Yz)with scratchStart;rewrite Yq by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Frame:(forall x,YB fence(w2n first-w2n fence)x ->memory t x=memory s x) /\warm_peer_frame s t msg).
{ destruct Choice as[(Bin&BSlot&Query)|(Tin&TSlot&Mark&Fit&Query)].
- destruct(Yeoe s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec dst key value ret owns Bs Tx Fence M Runtime Cat Bin BSlot Query D K V Run)as(_&Words).
split;[exact(fun x=>Words fence _ x Fence)|exact(YerC s t bs tx msg fence first owns spec dst key value ret Runtime Bin BSlot M D K V Run)].
- destruct(Yeoj s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec dst key value ret owns Bs Tx Fence M Runtime Cat Tin Mark TSlot Fit Query D K V Run)as(_&Words&Peers).
exact(conj(fun x=>Words fence _ x Fence)Peers). }
destruct(YfqQ s t bs tx msg fence first owns tab Runtime Tab(proj1 Frame)(proj2 Frame))as(MsgWord&TabWord).
destruct Low as[->| ->];assumption.
Qed.
End QbKB.
Module QbKC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import Qc6 QaQ Qas QbJr QbJu Qgg Qyd Qb3 Qcm QaW Qbd QcK Qbq QaH QoX Qak Qbv Qag.
Local Abbreviation row:=(Build_record_table 40 52 56 8).
Import QdB QbJs QbJv QbKA QbKB QbK2 Qap.
Theorem YfqT {F}(start x z:state 64 F)body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab(owns:word 64->N->Prop):let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in(forall b len,Yah base packet stop b len ->owns b len) ->mapped start ->reached QG.entry_call start(YkA transaction_code)x ->installed_key_address x ->QJ.entry_call x(strlit "htab_set")(Ym8 transaction_code)body ls rt ->evaluate(body,call)=(r,z) ->Yaf r ->scan call ->YH frame ->Yj call msg 152=Word tab ->forall a,Y85 frame msg tab a ->memory z a=memory call a.
Proof.
intros base call scan Sub M At(bs0&Bs0&Sk)En Eval Flow(Gr&Ix)Rec Handle.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set") (Ym8 transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
set(key:=YE bs).
pose proof(proj1 Gr)as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as<-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yfpj start x key(proj1 M)At Sk ltac:(lia))as K.
assert(Tin:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(YAl x transaction_code body ls rt(proj1 Mx)En)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
assert(BsO:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Sub;left;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(YfqS call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns frame tab row dst key(n2w 1)v BsO TxO FenceO Mx Rec Handle Gr _ Dst Key Val Eval).
right;split;[exact Tin|split;[exact Slot|split;[cbn;tauto|split;[change(w2n key+52<=dimword 64);lia|]]]].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YB;rewrite(YnA key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.
Theorem YfqU {F}(x z:state 64 F)field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab(owns:word 64->N->Prop):let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in(forall b len,Yah base packet stop b len ->owns b len) ->mapped x ->(field=Ysw \/field=block_reads) ->(exists key,Ya x(strlit "addr")key/\Yb6 20 owns key) ->QJ.entry_call x(strlit "htab_set")(Ym8 field)body ls rt ->evaluate(body,call)=(r,z) ->Yaf r ->scan call ->YH frame ->Yj call msg 152=Word tab ->forall a,Y85 frame msg tab a ->memory z a=memory call a.
Proof.
intros base call scan Sub M Cases(key&Named&Query)En Eval Flow(Gr&Ix)Rec Handle.
destruct(YcD x z(strlit "htab_set") (Ym8 field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
destruct(YAl x field body ls rt(proj1 M)En)as(-> &holder&dst&actual&Fields&Actual).
pose proof(proj1 Gr)as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&Fence&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
assert(BsO:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Sub;left;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
destruct Cases as[->| ->];destruct Fields as(Hg&Dom&Slot&D&K&V);change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Named;rewrite Named in Actual;injection Actual as<-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
refine(YfqS call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns frame tab(Build_record_table 8 20 24 32)dst key(n2w 1)v BsO TxO FenceO M Rec Handle Gr _ D K V Eval).
right;split;[left;reflexivity|split;[exact Slot|split;[left;reflexivity|exact Query]]].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
refine(YfqS call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns frame tab YaF dst key(n2w 1)v BsO TxO FenceO M Rec Handle Gr _ D K V Eval).
left;split;[apply in_or_app;right;now left|exact(conj Slot(or_introl Query))].
Qed.
End QbKC.
Module QbKD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qb3C Qwu Qn3 QyM QqG QQB Qao QcR Qcc QbX QJh QPb QtA QbY Qbl Qav QoD Qn1 QeJ QfG QBZ QaI QiG QcN QiL QaR QIG QbJl Qic QaA QbF Qar QgF QfJ Qaq Qe2 QdL Qky Qbo Qae QY QZ Qad QXv QD9 Qg2 Qjz Qabv Qeg QaF Qb4 QaN Qdj Qaa Qac Qah QaV QJ Qaf QG QQ QN QT Qab QaK Qe9 QU Qaj Qai Qbg Qbf Qcb ProtectedGlobal Qag Qa2.
Import QzP Qb3H QbJt QFj QEF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbJs QbJv Qgg Qyd Qb3R QdX Qan QgK Qcy QDD Qaz QaF QbJw QacF QQN QHU Qi0 Qam Qga QrE QBc QJs QJx QbK4 QbK6 QbK2 QacP QQ7 Qbu QLF QbJz QbJy QbK1 QLi Qt4 Qb3I QbF QdT Qbs Qbn Qcz Qb7 Qap QbK9 QbKC Qb3i Q9l QTE Qc6 QvB QdB QC0.
Theorem YfqV input ctxt s0 k x z lower site fn argv body ls rt r frame tab bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first key:let start:=set_clock k s0 in let en:=set_locals ls(dec_clock x)in
let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yah(fun b len=>base b len \/(b=bo/\len=Yc6 bo arr))packet stop in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->mapped start ->reached QG.entry_call start body en ->mapped x ->YYz site=true ->YN site fn argv ->QJ.entry_call x fn argv body ls rt ->Ya en(strlit "addr")key ->sourceBase<=w2n key ->w2n key+20<=w2n bs ->YH frame ->Yj en msg 152=Word tab ->w2n msg<=w2n tab ->w2n msg+176<=scratchStart ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall q u,reached body en q u ->installed_key_address u) ->
(forall u,reached body en after_block_read u ->exists nib,FLOOKUP(globals u)YaH=Some(ValWord nib) /\w2n nib+64<=w2n pl) ->
(forall u o t,reached body en after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->exists sp,FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n frame+168) ->evaluate(body,en)=(r,z) ->Yaf r ->lower<=clock z ->scan en ->forall a,Y85 frame msg tab a ->memory z a=memory en a.
Proof.
intros start en base owns scan D M Global Mx Primary Here Enter Key Low High Rec Slot Order Room
Sponge PlBs BsBo BoArr Floor Before Buf Pl Bo KeyBo KeyArr ArrTx U P KeyAt NibAt SpAt Eval Flow Cut Init.
pose proof(Yfq8 site fn argv Primary Here)as(Writer&NC&_).
assert(Names:fn=strlit "is_account_alive" \/fn=strlit "ext_code_of").
{ destruct site;cbn[YYz]in Primary;try discriminate;destruct Here as[<- <-].
repeat match type of Primary with context[match ?v with _=>_ end]=>destruct v;try discriminate Primary end.
apply andb_true_iff in Primary as[_ Pass];apply orb_true_iff in Pass as[Eq|Eq];apply bool_decide_spec in Eq;auto. }
assert(Non:account_leaf fn=false)by(destruct Names as[->| ->];reflexivity).
assert(NB:fn<>strlit "compute_jumpdests")by(destruct Names as[->| ->];discriminate).
assert(Reg:owns fence(w2n first-w2n fence))by(left;left;right;auto).
assert(Sub:forall b len,Yah base packet stop b len ->owns b len)by(intros b len[I|I];[left;now left|now right]).
set(W:=fun u:state 64 HostMemory.HostMemory=>forall a,Y85 frame msg tab a ->memory u a=memory en a).
assert(HSlot:forall u,W u ->Yj u msg 152=Word tab).
{ intros u Keep;unfold Yj;rewrite Keep;[exact Slot|right;now left]. }
assert(Move:forall u t,mapped u ->Yy t=Yy u ->memaddrs t=memaddrs u ->be t=be u ->scan u/\W u ->scan t/\W t).
{ intros u t Mu E Dom B(Gr&Old);split.
- exact(Yyd u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu(f_equal fst E)(f_equal snd E)Dom B Reg Gr).
- intros a Member;rewrite(f_equal fst E:memory t=memory u);exact(Old a Member). }
assert(Tree:scan z/\W z).
{ refine(Yequ x z fn argv body ls rt r(fun s=>scan s/\W s)lower Ytm account_leaf 5
Mx Move _ _ Non(Yeqw fn Writer NC NB)Enter Eval Flow Cut(conj Init(fun a _=>eq_refl))).
- intros q u o t Mark At Run Out Time(Gr&Old).
pose proof(path_mapped _ _ _ _(Mx:mapped en)At)as Mu.
apply orb_true_iff in Mark as[Witness|SetterMark].
+apply Y0S in Witness;subst q.
destruct(NibAt u At)as(nib&Nw&Below).
destruct(SpAt u o t At Run Out Time)as(sp&SPtr&Cap).
pose proof(Yn _ _ _ _ _ _ Global At)as All.
split;[exact(proj1(YeqT input ctxt s0 k u t lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib o D All Nw Below Sponge PlBs BsBo BoArr Floor Before Buf Pl Bo U P Run Out Time Gr))|].
destruct(Y2B u t o(proj1 Mu)Run Out)as[v ->].
intros a InA;rewrite(YfqN input ctxt s0 k u t v nib frame msg tab bs tx fence first owns sp lower D All(proj1(proj1 Gr)) (HSlot u Old)Rec Order Room SPtr Cap Nw ltac:(lia)ltac:(lia)U P Run Time a InA);exact(Old a InA).
+destruct(Y9L q SetterMark)as[field ->].
destruct(YQG field u t o(proj1 Mu)Run Out)as(pc&l&sh&v&fin&En&SetRun& ->).
set(sub:=set_locals l(dec_clock u))in*.
destruct(Move u sub Mu eq_refl eq_refl eq_refl(conj Gr Old))as(SG&WO).
assert(Post:scan fin/\W fin).
{ assert(Keep: (scan fin/\forall a,Yiy pl bo a ->memory fin a=memory sub a) /\
(forall a,Y85 frame msg tab a ->memory fin a=memory sub a)).
{ destruct(decide(field=transaction_code))as[->|Other].
- pose proof(Yn _ _ _ _ _ _ Global At)as All;pose proof(KeyAt _ _ At)as Addr.
split;[exact(Yfpl start u fin pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first M All Addr En SetRun I SG)|].
exact(YfqT start u fin pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab owns Sub M All Addr En SetRun I SG Rec(HSlot sub WO)).
- assert(Cases:field=Qgg.Ysw \/field=block_reads).
{ destruct field;try tauto;exfalso;pose proof(YfqD x u fn argv body ls rt(proj1 Mx)Writer Enter At);destruct Names as[->| ->];congruence. }
destruct(Yfpg site fn argv Primary Here)as(Read&Args).
destruct(Yepq fn Read)as(p0&sh0&Look&Check).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Look Found)as ->.
assert(Local:Ya u(strlit "addr")key).
{ apply(Yepu p0 en key(proj1 Mx)Check Key _ u At);destruct Cases as[->| ->];reflexivity. }
assert(Lo:88<=w2n key)by(unfold sourceBase in Low;lia).
split;[exact(Yfpf u fin field pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first Mu Cases(ex_intro _ key(conj Local(conj Lo High)))En SetRun I SG)|].
refine(YfqU u fin field pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab owns Sub Mu Cases _ En SetRun I SG Rec(HSlot sub WO)).
exists key;split;[exact Local|apply(Yfpd bs key owns);try assumption].
left;left;left;left;unfold Ybq;right;right;right;right;right;auto. }
split;[exact(proj1(proj1 Keep))|intros a InA;exact(eq_trans(proj2 Keep a InA)(WO a InA))]. }
exact(Move fin(set_locals(locals u)fin) (YQ _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl Post).
- intros q g xs u pc l sh o t Leaf At H En sub Run Out Time(Gr&Old).
pose proof(path_mapped _ _ _ _(Mx:mapped en)At)as Mu.
pose proof(YbN body en q u g xs pc l sh At H En)as Into;fold sub in Into.
unfold account_leaf in Leaf;apply existsb_exists in Leaf as(g0&Member&Eq);apply bool_decide_spec in Eq;subst g0.
cbn[List.map List.In]in Member;destruct Member as[<-|[<-|[]]].
+pose proof(KeyAt _ _ At)as Addr.
split;[exact(proj1(Yfpn u t xs pc l sh o bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first Mu Addr PlBs KeyBo KeyArr ArrTx En Run Out Gr))|].
destruct(YcD u t(strlit "sk_make")xs pc l sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
destruct En as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->;destruct Addr as(bs0&Bs0&Sk).
pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&_).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as<-.
intros a InA;rewrite(YfqP sub t v(YE bs)frame msg tab bs tx fence first owns(proj1 Mu)(proj1(proj1 Gr))(HSlot sub Old)Rec Order Room Sk ltac:(lia)Run a InA);exact(Old a InA).
+split;[exact(proj1(Yeqx u t xs pc l sh o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mu En Run Out Gr Reg Pl Bo))|].
destruct(YcD u t(strlit "acct_empty")xs pc l sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
destruct En as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "acct_empty")=Some([],(Yi guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
intros a InA;rewrite(YfqO input ctxt s0 k sub t v frame msg tab bs tx fence first owns D(Yn _ _ _ _ _ _ Global Into)Mu(proj1(proj1 Gr))(HSlot sub Old)Rec Order Run a InA);exact(Old a InA). }
exact(proj2 Tree).
Qed.
End QbKD.
Module QOe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qb3C Qwu Qn3 QyM QqG QQB Qao QcR Qcc QbX QJh QPb QtA QbY Qbl Qav QoD Qn1 QeJ QfG QBZ QaI QiG QcN QiL QaR QIG QbJl Qic QaA QbF Qar QgF QfJ Qaq Qe2 QdL Qky Qbo Qae QY QZ Qad QXv QD9 Qg2 Qjz Qabv Qeg QaF Qb4 QaN Qdj Qaa Qac Qah QaV QJ Qaf QG QQ QN QT Qab QaK Qe9 QU Qaj Qai Qbg Qbf Qcb ProtectedGlobal Qag Qa2.
Import QzP Qb3H QbJt QFj QEF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbJs QbJv Qgg Qyd Qb3R QdX Qan QgK Qcy QDD Qaz QTE QaF QbJw QacF QQN QHU Qi0 Qam Qga QrE QBc QJs QJx QbJx QYQ QbKD QbI0 QbK4 QbK6 QbK2 QacP QQ7 Qbu QLF QbJz QbJy QbK1 QLi Qt4 Qb3I QbF Qap QO0 QGM Q6O QVw QtK QbQ Qjn Qjz Qbn QcY.
Lemma Y2P(frame msg tab written pl bo a:word 64):YH frame ->w2n msg+176<=w2n written ->w2n tab+88<=w2n written ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->Yiy pl bo a \/Yig frame msg tab a ->w2n a+8<=w2n written \/w2n Yz<=w2n a.
Proof.
intros(Lo&Hi&Al)Msg Tab Pl Bo WordAt;pose proof(w2n_lt written)as Wd;change(w2n Yz)with scratchStart.
destruct WordAt as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early as[<-|[<-|[<-|[<-|[]]]]];left;rewrite Yq by lia;lia.
- destruct Inside;left;lia.
- subst a;right;rewrite Yq by(pose proof(w2n_lt frame);unfold scratchEnd,scratchStart in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;left;rewrite Yq by lia;lia.
- subst a;left;rewrite Yq by lia;lia.
- subst a;left;rewrite Yq by lia;lia.
- subst a;left;rewrite Yq by lia;lia.
Qed.
End QOe.
Module QbKE.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QeJ QtL QRu Qd6 Ql7 QbF QHb Qb5D QL8 QfG Qb3L.
Definition Y5X {F}(s:state 64 F)hp(X:word 64->N->Prop):=forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->forall b len,YZ ix b len ->X b len.
Theorem YfqW {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp top(owns X:word 64->N->Prop):mapped s ->YwY s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->YbA s msg ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->Yjy s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->forall b n,YZ ix b n ->X b n) ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->YB b n a ->memory t a=memory s a) ->YwY t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\YbA t msg/\
Yjy t bs tx msg owns X/\Y5X t top X.
Proof.
intros M Scan IxSep H Stop Al Span Cover IxCover G Dom Byte Keep.
split;[exact(Yeyf s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X M Scan H Stop Al Span Cover IxCover G Dom Byte Keep)|].
destruct Scan as(Tables&h&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Rest).
unfold Yo in H0,H;rewrite H in H0;injection H0 as<-.
pose proof Tables as(h&os&fs&ws&Ptr&_&Max&Bl&Tr&Fence&Msg&Bound&_).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Yzp s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(Read:forall a,Yh8 bs tx msg((os0++fs0)++ws0)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os0 fs0 ws0 H Block Tx Warm Gr a C)as(b&k&Owned&Inside);exact(Keep b k a Owned Inside). }
assert(NewName:FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx index)))by(rewrite G by(cbn;tauto);exact Name).
assert(NewReady:YaB t top index).
{ destruct Ready as(L&W&S0&Ct);split;[exact L|split;[exact W|split;[exact S0|]]].
apply(YfL s t hp top _ _ _(table_lanes index)_ Ct(proj1 Span)W eq_refl Dom Byte).
intros b k a Seg C;exact(Keep b k a(IxCover index Name(conj L(conj W(conj S0 Ct)))b k Seg)C). }
assert(NewIndex:Y5X t top X).
{ intros ix Ni Ri;rewrite NewName in Ni;injection Ni as Addr.
pose proof(Ya8 t top top index ix(YaQ _ _ _ NewReady)
(YaQ _ _ _ Ri)Addr)as ->;exact(IxCover ix Name Ready). }
split;[|split;[|exact NewIndex]].
2:{ apply(Yevk s t bs tx msg fence first hp top owns X Tables H(proj1 Span)Dom Byte Cover).
intros os1 fs1 ws1 B0 T0 W0 G0 a C;destruct(Cover hp os1 fs1 ws1 H B0 T0 W0 G0 a C)as(b&k&Owned&Inside);exact(Keep b k a Owned Inside). }
refine(Yeq6 s t msg hp top index ws0 IxSep H ltac:(lia) (proj1 Span)Name(G(Yag false)ltac:(cbn;tauto))Ready Warm _ Dom Byte _ _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I)))).
- intros a C;apply Read;right;right;left;exact C.
- intros b k a Seg C;exact(Keep b k a(IxCover index Name Ready b k Seg)C).
- intros r I b k a Seg C;apply Read;right;right;right;exists r,b,k;split;[apply in_or_app;right;exact I|auto].
Qed.
End QbKE.
Module QbKF.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QeJ QtL QRu Qd6 Ql7 QbF QHb QL8 QfG Qb3L QbKE QCc QGM Qjn Qb5D Qfh Q6O Q7g.
Definition YfqX(written base:word 64)(len:N):=88<=w2n base/\24<=len/\w2n base+len<=w2n written.
Lemma YfqY {F}(s:state 64 F)bs tx msg fence first written owns:Y7 s bs tx msg fence first owns ->Yo s written ->88<=w2n bs ->Yjy s bs tx msg owns(YfqX written).
Proof.
intros(h&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Rest)H Bs.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
intros hp os fs ws Ptr B T W Gr a Cell.
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct Cell as[C|[C|[C|(r&b&len&I&Seg&C)]]].
- exists bs,80;split;[unfold YfqX;lia|exact C].
- exists tx,72;split;[unfold YfqX;lia|exact C].
- exists msg,176;split;[unfold YfqX;lia|exact C].
- destruct(proj1(proj1 Gr r I))as(Base&Width&Stride&Live).
exists b,len;split;[exact(Ycw s written _ _ _ _ Live Base Stride b len Seg)|exact C].
Qed.
Lemma YfqZ {F}(s:state 64 F)written second:Yip s written second ->exists hp a b,Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz/\
YdQ s hp(YfqX written)[auth_row written a;auth_row second b].
Proof.
intros(hp&a&b&H&A&Cap&Rows&Peers);exists hp,a,b;split;[exact H|split;[exact A|split;[exact Cap|]]].
split;[|exact Peers];intros row I;destruct(Rows row I)as(Ready&Sep);split;[exact Ready|].
intros base len ptr k(Low&Size&End)Seg.
pose proof(Sep Yml(w2n written-w2n Yml)ptr k(conj eq_refl eq_refl)Seg)as Apart.
unfold YV in*;change(w2n Yml)with 88 in Apart;lia.
Qed.
Theorem Yfqa {F}(s head:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first written top owns:mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->88<=w2n bs ->Yo s written ->YRL s head written ->Yo head top ->aligned 3 top ->w2n top<=w2n Yz ->let X:=YfqX written in
YwY head bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\
YbA head msg/\Yjy head bs tx msg owns X/\Y5X head top X.
Proof.
intros M Scan Sep Bs H(Names&Dom&Byte& (old&new&Old&New&Span) &Frame)Top Al Cap X.
unfold Yo in Old,New,H,Top;rewrite H in Old;injection Old as<-;rewrite Top in New;injection New as<-.
pose proof(YfqY s bs tx msg fence first written owns(proj1 Scan)H Bs)as Cover.
assert(Keep:forall b len a,X b len ->YB b len a ->memory head a=memory s a).
{ intros b k a(_&_&Bound)In;apply Frame;left;unfold YB in In;lia. }
assert(IndexCover:forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s written ix ->forall b k,YZ ix b k ->X b k).
{ intros ix Name(Base&Width&Stride&Live)b k Seg.
exact(Yhi s written _ _ _ _ Live Base Stride b k Seg). }
exact(YfqW s head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first written top owns X M(Yeye s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X written Scan H(fun p r z D=>Ynk s written dir p r z D))Sep H Top Al(conj Span Cap)Cover IndexCover Names Dom Byte Keep).
Qed.
End QbKF.
Module QM3.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QeJ QtL QRu Qd6 Ql7 QbF QHb QjH QL8 QfG Qb3L.
Import QbIf QbId QbKF Q7g Q1u QbIe QCc QbIc QGM Qao SiteTracker QO0 QvB QaU Qa2 QqE Qly Qh0 Qbt Qb3 Qb8P QG Qag ProtectedGlobal Qbr Qam Qiw Qjn Q3G QcQ QJ Qa3 Qaw Qas QbKE.
Import panLang.
Local Opaque evaluate Yh guestAst.
Definition Yfqb:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].
Example setter_scan_names_checked:forallb(fun k=>call_global_check k(preserves_key k 8)(Yi guestFn_htab_set))Yfqb=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfqc {F}(s t:state 64 F)hp tab ar key rv:YaB s hp(auth_row tab ar) ->Yo s hp ->w2n hp<=w2n Yz ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros(_&Width&_&Ct)H Cap M T K V Body a High.
change(YYS s hp tab 20 24 ar)in Ct.
destruct Ct as(Min&Ak&An&Ao&End& [(Lay&Head&Empty)|(pos&next&Ready&Range&Count)]).
- apply(YbcM s t tab(n2w 1)20 24(array_keys ar) (array_nodes ar) (array_order ar) (n2w 0) (YcX ar) (Word(n2w 1))rv M T V Empty Head ltac:(change(1<=2*array_half ar);lia)ltac:(change(0<2*array_half ar);lia)Lay Body);unfold Y1U;lia.
- pose proof Ready as(((Ranges&_) &_) &_);destruct Ranges as(Lo&Mid&Hi).
exact(YcPS s t tab hp _ _ _ pos 20 24 _ next(Word(n2w 1))key rv Ready(proj1 Range)(proj2 Range)ltac:(lia)ltac:(change(2<=2*array_half ar);lia)H ltac:(lia)Cap M T V K Width Body a High).
Qed.
Section Insert.
Context {F:Type}(head u t:state 64 F) (ls:fmap mlstring(panSem.v 64)) (written second:word 64).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(packet stop msg fence first:word 64)
(owns:word 64->N->Prop).
Local Definition scan(s:state 64 F):=registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg.
Local Definition entry:=set_locals ls(dec_clock u).
Definition Yk2(s:state 64 F)(extra:word 64->N->Prop):=exists hp a b(X:word 64->N->Prop),Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz/\
YdQ s hp(fun b len=>X b len \/extra b len)[auth_row written a;auth_row second b] /\
(forall base len,X base len ->88<=w2n base/\24<=len/\w2n base+len<=w2n hp) /\
X Yml(w2n written-w2n Yml) /\
Yjy s bs tx msg owns X/\
YwY s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->forall b k,YZ ix b k ->X b k).
Definition Yfqd(s:state 64 F)key:=Yk2 s(fun b len=>b=key/\ len=24).
Lemma Yfqe(s:state 64 F)extra:Yk2 s extra ->Yk2 s(fun _ _=>False).
Proof.
intros(hp&a&b&X&H&A&Cap&Group&Rest);exists hp,a,b,X.
split;[exact H|split;[exact A|split;[exact Cap|split;[|exact Rest]]]].
split;[|exact(proj2 Group)];intros row I;destruct(proj1 Group row I)as(R&Sep);split;[exact R|].
intros p k c m[O|[]]S;exact(Sep p k c m(or_introl O)S).
Qed.
Lemma Yfqf(s:state 64 F)top:sourceBase<=w2n written ->Yip s written second ->Yo s top ->let X:=YfqX written in
YwY s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yjy s bs tx msg owns X ->Y5X s top X ->Yk2 s(fun _ _=>False).
Proof.
intros Low Pair H X Dir Lookup Index.
destruct(YfqZ s written second Pair)as(hp&a&b&Ptr&A&Cap&Group&Peers).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
exists top,a,b,X;split;[exact H|split;[exact A|split;[exact Cap|]]].
split.
- split;[|exact Peers];intros row I;destruct(Group row I)as(R&Apart);split;[exact R|].
intros q k p m[O|[]]S;exact(Apart q k p m O S).
- pose proof(Yuv s written second top Pair H)as Floor.
split;[intros q k(L&Size&End);split;[exact L|split;[exact Size|lia]]|].
assert(P:X Yml(w2n written-w2n Yml))by(unfold X,YfqX;change(w2n Yml)with 88;unfold sourceBase in Low;lia).
exact(conj P(conj Lookup(conj Dir Index))).
Qed.
Lemma YPn(s z:state 64 F)hp top extra:Yk2 s extra ->YbA s msg ->mapped s ->Yo s hp ->Yo z top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->YfiM s z ->memaddrs z=memaddrs s ->be z=be s ->
(forall c,w2n c+8<=w2n hp ->memory z c=memory s c) ->Yk2 z extra.
Proof.
intros(h&a&b&X&H&A&Cap&Gr&Bound&Prefix&Cover&Dir&Index)Sep M Ptr Top Al Span Names Dom Byte Mem.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Keep:forall p k c,X p k ->YB p k c ->memory z c=memory s c)by(intros p k c O C;apply Mem;destruct(Bound p k O)as(_&_&End);unfold YB in C;lia).
destruct(YfqW s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X M Dir Sep Ptr Top Al Span Cover Index Names Dom Byte Keep)as(Dz&_&Cz&Iz).
exists top,a,b,X;split;[exact Top|split;[exact Al|split;[exact(proj2 Span)|]]].
split.
- refine(YczK s z hp top _ _ Gr(proj1 Span)Dom Byte _);intros c Fit _;exact(Mem c Fit).
- split;[intros p k O;destruct(Bound p k O)as(L&Size&End);split;[exact L|split;[exact Size|lia]]|].
exact(conj Prefix(conj Cz(conj Dz Iz))).
Qed.
Definition Yfqg(s:state 64 F)key:=forall hp row,Yo s hp ->YaB s hp row ->
(Yx row=written \/Yx row=second) ->forall b len,YZ row b len ->YV key 24 b len.
Lemma Yfqh(s:state 64 F)key:Yk2 s(fun _ _=>False) ->Yfqg s key ->Yfqd s key.
Proof.
intros(hp&a&b&X&H&A&Cap&Group&Rest)Query.
exists hp,a,b,X;split;[exact H|split;[exact A|split;[exact Cap|split;[|exact Rest]]]].
split;[|exact(proj2 Group)];intros row I;destruct(proj1 Group row I)as(R&Sep);split;[exact R|].
intros p k c m[O|(-> & ->)]S;[exact(Sep p k c m(or_introl O)S)|].
apply(Query hp row H R);[destruct I as[<-|[<-|[]]];cbn;auto|exact S].
Qed.
End Insert.
End QM3.
Module QbKG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QYO Qbu QdN Qah Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.
Import QOv QgI Qbe QcD QN QT QaV Qbn QaU QcR Qbg Qam.
Local Opaque evaluate Yh guestAst.
Import QtK QO0.
Import SourceSemantics Parameters.
Import QCc Q9n QbIZ QbIY QeJ Qn1 QfG Qjn QGM QbQ QZ Qae Qad Qbg.
Import QpQ SiteTracker QM3 Q7g.
Section loop.
Context {F:Type}(start head:state 64 F) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout(s:state 64 F):=Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s(fun _ _=>False).
Local Definition scan(u:state 64 F):=registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA u msg.
Definition authorization_invariant u:=layout u/\scan u/\Yip u written second/\forall a,watch a ->memory u a=memory head a.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a.
Lemma authorization_same_data s t:mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->authorization_invariant s ->authorization_invariant t.
Proof.
intros M E D B(Layout&Gr&Pair&Words);pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
pose proof Pair as(h0&a0&b0&Ptr&Al&Max&_).
assert(Top:Yo t h0)by(unfold Yo;rewrite Gl;exact Ptr).
split;[|split;[exact(Yyd s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
- refine(YPn written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s t h0 h0 _ Layout(proj2 Gr)M Ptr Top Al(conj(N.le_refl _)Max)_ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
- pose proof Pair as(hp&a&b&H&A&Cap&_);assert(T:Yo t hp)by(unfold Yo;rewrite Gl;exact H).
exact(YuJ s t written second hp hp Pair H T A ltac:(lia)D B(fun c _ _=>f_equal(fun m=>m c)Mem)ltac:(lia)).
- intros;rewrite Mem;auto.
Qed.
End loop.
End QbKG.
Module QbKH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qcp QbQ QaU Qnm Q0h Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qae Qad QQ Qah Qac QJ QQW Q2A Qoy Qcp Qas Qaq Qnq QaB Qhv QY QU QZ Qlx QiN QjS QeQ QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
Import words.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq QhF Qap Qb9f Qb9 Qb5 QdE Qk3 QbJ5 QIw QiK.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
 
Theorem Yfqi {F}(s t:state 64 F)child warm hp key written second a b ret:let pair:=[auth_row written a;auth_row second b]in
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 168=Word(Yx warm) ->Ya s(strlit "addr")key ->YaP s hp warm ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Yau warm<=24 ->aligned 3 key ->w2n key+24<=w2n hp ->Yaw(fun c k=>c=key/\k=24)warm ->YdQ s hp(YsS Yml written)pair ->
(forall row,List.In row pair ->Yaw(YZ row)warm) ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists stop moved,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
Yx moved=Yx warm/\Yau moved=Yau warm/\table_stride moved=table_stride warm/\
YaP t stop moved/\YdQ t stop(YsS Yml written)pair/\
(forall row,List.In row pair ->Yaw(YZ row)moved) /\
(forall X,Yaw X warm ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yaw X moved) /\
(forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yaw(fun c k=>c=base/\k=bytes)warm ->YB base bytes cell ->memory t cell=memory s cell) /\
memaddrs t=memaddrs s/\be t=be s.
Proof.
intros pair M Ev Slot Key T H Al Lim W Ak Kh Ap G Apart Run.
destruct(Yfmy s t child warm hp key written second a b(Some(panSem.Return ret))M Ev Slot Key T H Al Lim W Ak Kh Ap G Apart Run Logic.I)as(stop1&m1&H1&A1&S1&Ad1&T1&G1&P1).
destruct(YeeM s t child warm hp key ret M Ev Slot Key T H Al Lim W Ak Kh Ap Run)as(stop2&m2&H2&A2&S2&Ad2&By2&St2&T2&Tr2&Keep2&D2&B2).
assert(E:stop1=stop2)by(unfold Yo in H1,H2;rewrite H1 in H2;injection H2 as ->;reflexivity);subst stop2.
assert(Em:m1=m2)by exact(Ya8 t stop1 stop1 m1 m2(proj1 T1)(proj1 T2)(eq_trans Ad1(eq_sym Ad2))).
subst m2.
exists stop1,m1;split;[exact H1|split;[exact A1|split;[exact S1|split;[exact Ad1|split;[exact By2|split;[exact St2|split;[exact T1|split;[exact G1|split;[exact P1|split;[exact Tr2|split;[exact Keep2|split;[exact D2|exact B2]]]]]]]]]]]].
Qed.
End QbKH.
Module QYR.
Import QcK Qbd.
Import alignment.
Import Qbs QbQ Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC Qem.
Import lemmas.
Import Qav QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm QCB Qa9 Qb1.
Import Qc0 Qaq QaI Qfh Ql7 Qbo Qbh Qbq QaH QbF QaA QY QZ.
Open Scope N_scope.
Lemma Yfqj(m:word 64)o:w2n m+o<dimword 64 ->w2n(m+n2w o)%w=w2n m+o.
Proof. intro B;exact(Yq m o B). Qed.
 
Lemma Yfqk {F}(s t:state 64 F)msg items:List.Forall2(YaR s msg)message_access_rows items ->memaddrs t=memaddrs s ->memory t(msg+n2w 152)%w=memory s(msg+n2w 152)%w ->memory t(msg+n2w 160)%w=memory s(msg+n2w 160)%w ->List.Forall2(YaR t msg)message_access_rows items.
Proof.
intros W D G1 G2.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yj s msg 152=Word(Yx a))in Sa;change(Yj s msg 160=Word(Yx b))in Sb.
constructor;[|constructor;[|constructor]].
- split;[split;[rewrite D;exact Da|change(Yj t msg 152=Word(Yx a));unfold Yj in*;rewrite G1;exact Sa]|exact(conj Wa Ta)].
- split;[split;[rewrite D;exact Db|change(Yj t msg 160=Word(Yx b));unfold Yj in*;rewrite G2;exact Sb]|exact(conj Wb Tb)].
Qed.
 
Lemma Yfql {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a) ->Yao t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(M48:w2n(msg+n2w 48)%w=w2n msg+48)by(rewrite Yfqj by(pose proof(w2n_lt hp);lia);reflexivity).
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;[lia|intros Ex;subst x;lia]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;[lia|intros Ex;subst x;lia]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(Yfqk s t msg warm Warm Dom);unfold Yj;apply Keep;
(rewrite Yfqj by(pose proof(w2n_lt hp);lia);lia)||(intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite !Yfqj in Ex by(pose proof(w2n_lt hp);lia);lia).
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YkI s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&Limit);apply Keep;[lia|].
pose proof(proj2(proj1 Gr r I)(fence)(w2n first-w2n fence)b len(or_intror(conj eq_refl eq_refl))Seg)as Ap.
intros Ex;subst a;unfold YV in Ap;lia.
Qed.
Import QiK QeQ Qcp QiN Qb5 Qby Qap.
 
Lemma Yfqm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->YbW s msg 152 ->YbW s msg 160 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a) ->YbW t msg 152/\YbW t msg 160.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&W&G&Unique&Bounds)Ptr L1 L2 Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(M48:w2n(msg+n2w 48)%w=w2n msg+48)by(apply Yq;pose proof(w2n_lt hp);lia).
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yj s msg 152=Word(Yx a))in Sa;change(Yj s msg 160=Word(Yx b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Move:forall r,List.In r((old++fresh)++[a;b]) ->forall off,Yj s msg off=Word(Yx r) ->(off=152 \/off=160) ->YbW s msg off ->YbW t msg off).
{ intros r I off Sr Off Lr.
destruct(proj1 G r I)as(Ready&Ap).
pose proof(conj Ready(Yf8D s msg off hp r Lr Sr Ready))as T.
exists hp,r;split.
- unfold Yj in*;rewrite Keep;[exact Sr|rewrite Yq by(pose proof(w2n_lt hp);lia);destruct Off as[-> | ->];lia|].
intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite Yq in Ex by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);rewrite M48 in Ex;destruct Off as[-> | ->];lia.
- apply(Yeq s t hp r T Dom Byte).
intros b0 len cell Seg(C1&C2);pose proof(YiS s hp r b0 len T Seg)as Hb.
pose proof(Ap fence(w2n first-w2n fence)b0 len(or_intror(conj eq_refl eq_refl))Seg)as Sep.
apply Keep;[lia|intros Ex;subst cell;unfold YV in Sep;lia]. }
exact(conj(Move a Ia 152 Sa(or_introl eq_refl)L1)(Move b Ib 160 Sb(or_intror eq_refl)L2)).
Qed.
 
Definition Yup {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev:=Yao s bs pl rows n bo arr tx log builder msg fence first/\Ybg s ev msg/\
YbW s msg 152/\YbW s msg 160.
Lemma Yfqn {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev:YH ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->Yup s bs pl rows n bo arr tx log builder msg fence first ev ->Yup t bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros Fr Gl Dom Byte Keep(G& (C1&C2) &L1&L2).
pose proof G as(hp&old&fresh&warm&H&Al&Lim&_&_&_&Msg&Top&_).
pose proof(proj1 Fr)as Low;change(w2n Yz<=w2n ev)in Low.
pose proof(proj1(proj2 Fr))as Upr;change(w2n ev+280<=2965299200)in Upr.
assert(M48:w2n(msg+n2w 48)%w=w2n msg+48)by(apply Yq;pose proof(w2n_lt hp);lia).
assert(Kh:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a)by(intros a A N;apply Keep;[exact N|change(w2n Yz)with 2952790016 in Lim,Low;lia]).
assert(Ht:Yo t hp)by(unfold Yo;rewrite Gl;exact H).
split;[apply(Yfql s t bs pl rows n bo arr tx log builder msg fence first hp hp G H Ht Al(conj(N.le_refl _)Lim));
[rewrite Gl;reflexivity|rewrite Gl;reflexivity|exact Dom|exact Byte|exact Kh]|].
assert(Cell:forall off,(off=168 \/off=176) ->memory t(ev+n2w off)%w=memory s(ev+n2w off)%w).
{ intros off Off;apply Keep.
- intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite M48,Yq in Ex by(destruct Off as[-> | ->];change(dimword 64)with 18446744073709551616;lia);change(w2n Yz)with 2952790016 in Lim,Low;lia.
- rewrite Yq by(destruct Off as[-> | ->];change(dimword 64)with 18446744073709551616;lia);destruct Off as[-> | ->];lia. }
assert(MsgCell:forall off,(off=152 \/off=160) ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Off;apply Kh.
- rewrite Yq by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia.
- intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite M48,Yq in Ex by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia. }
split;[unfold Ybg,Yaa in*;split;[rewrite(Cell 168),(MsgCell 152)by auto;exact C1|rewrite(Cell 176),(MsgCell 160)by auto;exact C2]|].
exact(Yfqm s t bs pl rows n bo arr tx log builder msg fence first hp G H L1 L2 Dom Byte Kh).
Qed.
End QYR.
Module QbKI.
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
Import lemmas.
Import option.
Import asm.
Import list.
Import alist.
Import ffi.
Import QaA QbA Qb3 QbI QcX Qdr Qkg Qzj QY QT Qag QU Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QZ QcA QdU Qc4 Qdx QcG QaM Qh3 Qds Qcd QaH QaN QQ Qaw Q5h Qa9 Qeu Qab QaC QdB Qv6 QnD Qa0 QbJ QJ QbQ Qgh Qa4 Qaa QN Qdd Qfp Qc1 Qae Qam QiB Qrj Qb1o QFE QiY Qamr Qad Qjn Qb2v Qcp QeQ Qay QaI Qas Qac Qfh Qa3 Qiv QcQ Qo0 Qaq Qdy Ql7 Qbh QarY QiK.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
 
Definition linked_companion {F}(s:state 64 F)(lo tab:word 64)size lanes:=exists hp r,Yo s hp/\Yx r=tab/\Yau r=size/\table_lanes r=lanes/\
YaP s hp r/\Yaw(YsS lo tab)r.
Section InsertLinked.
Context {F:Type}(u t:state 64 F)(x:varname)(key:exp 64)(lo tab kv:word 64)(size stride lanes:N).
Hypothesis Mu:mapped u.
Hypothesis Run:evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t).
Hypothesis Lx:FLOOKUP(locals u)x=Some(ValWord tab).
Hypothesis Ek:eval u key=Some(ValWord kv).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Fit:w2n kv+size<=dimword 64.
Hypothesis Cover:forall a,Ycz kv size a ->YB lo(w2n tab-w2n lo)a.
Hypothesis State:YOi u lo tab size stride.
Hypothesis Comp:linked_companion u lo tab size lanes.
Theorem table_insert_linked:linked_companion t lo tab size lanes.
Proof.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&v&z&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:Ya e(strlit "t")tab)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:Ya e(strlit "key")kv)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:Ya e(strlit "value")(n2w 1))by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Comp as(hp&r&H&At&Bt&Lt&Tr&Ap).
destruct State as(hp' &a&H' &Al&Lim&Contents&_).
assert(Eh:hp'=hp)by(unfold Yo in H,H';rewrite H in H';injection H' as ->;reflexivity);subst hp'.
assert(Owns:forall b len,YsS lo tab b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len(-> & ->).
pose proof(Yhi u hp tab size stride a Contents Base Str8)as Segs.
pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia. }
assert(Te:YaP e hp r)by(apply(Yib u e hp r);[reflexivity|exact Tr]).
assert(He:Yo e hp)by exact H.
assert(G:Yc1 e hp(YsS lo tab)[r]).
{ split;[intros r0[<-|[]];exact(conj(proj1 Te)Ap)|intros r0 q[<-|[]][<-|[]]N;contradiction]. }
assert(Cv:forall cell,Ycz kv(Yau r)cell ->exists b n,Ym0(YsS lo tab)[]b n/\YB b n cell).
{ intros cell Q;rewrite Bt in Q;exists lo,(w2n tab-w2n lo);split;[left;split;reflexivity|exact(Cover cell Q)]. }
assert(Ft:w2n kv+Yau r<=dimword 64)by(rewrite Bt;exact Fit).
assert(Tt:Ya e(strlit "t")(Yx r))by(rewrite At;exact Ht).
destruct(YeoL e z hp(YsS lo tab)r[]kv(n2w 1)v Te G(fun q I=>match I with end)Owns Cv Ft He Al Lim Me Tt Hk Hv Body)as(stop&new&Hz&Alz&Span&_&Tz&Gz&_).
exists stop,(YdD r new);split;[exact Hz|split;[exact At|split;[exact Bt|split;[exact Lt|split]]]].
- apply(Yib z _ stop _);[reflexivity|exact Tz].
- exact(proj2(proj1 Gz _(or_introl eq_refl))).
Qed.
End InsertLinked.
Lemma companion_frame {F}(s t:state 64 F)lo tab size lanes:Yl t=Yl s ->linked_companion s lo tab size lanes ->linked_companion t lo tab size lanes.
Proof.
intros E(hp&r&H&A&B&L&T&Ap);exists hp,r.
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)E).
split;[unfold Yo;rewrite G;exact H|split;[exact A|split;[exact B|split;[exact L|split;[exact(Yib s t hp r E T)|exact Ap]]]]].
Qed.
 
Section PrecompilesL.
Context {F:Type}(lo tab base:word 64).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Cover:forall j a,j<18 ->Ycz(base+n2w(j*20))%w 20 a ->YB lo(w2n tab-w2n lo)a.
Hypothesis Room:w2n base+360<=w2n tab.
End PrecompilesL.
Section WarmLoopL.
Context {F:Type}(x i:varname)(key g:exp 64)(lo tab:word 64)(size stride lanes bound:N)(s0:state 64 F).
Hypothesis Xi:x<>i.
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:YkF size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Bytes:ordinary_with_bytes(warm_body x i key)=true.
Hypothesis Bound:bound<dimword 64.
 
Definition warm_frameL(s:state 64 F):=
(forall y,y<>i ->FLOOKUP(locals s)y=FLOOKUP(locals s0)y) /\
(forall a,YB lo(w2n tab-w2n lo)a ->memory s a=memory s0 a) /\memaddrs s=memaddrs s0/\
FLOOKUP(globals s)YDA=FLOOKUP(globals s0)YDA.
Hypothesis Guard:forall(s:state 64 F)j w,warm_frameL s ->Ya s i(n2w j) ->j<=bound ->eval s g=Some(ValWord w) ->w<>n2w 0 ->j<bound.
Hypothesis Key:forall(s:state 64 F)j,warm_frameL s ->Ya s i(n2w j) ->j<bound ->exists kv,eval s key=Some(ValWord kv) /\w2n kv+size<=dimword 64/\
forall a,Ycz kv size a ->YB lo(w2n tab-w2n lo)a.
Lemma warm_body_stepL(s t:state 64 F)j:mapped s ->Ya s x tab ->j<bound ->warm_frameL s ->YOi s lo tab size stride ->linked_companion s lo tab size lanes ->Ya s i(n2w j) ->evaluate(warm_body x i key,s)=(None,t) ->Ya t i(n2w(j+1)) /\warm_frameL t/\YOi t lo tab size stride/\linked_companion t lo tab size lanes/\Yeke lo tab s t.
Proof.
intros M Ax J Fr Ts Lc I Run;rewrite evaluate_eqn in Run;cbn[warm_body evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],s))as[[r|]u]eqn:Insert in Run;[discriminate|].
destruct(Key s j Fr I J)as(kv&Ek&Fit&Cov).
destruct(Yekd s u x key lo tab kv size stride lanes M Insert Ax Ek Base Width Str Str8 Lo88 Gap Fit Cov Ts)as(Tu&Keep&Grow&Loc&Dom&Byte&Code&Keys).
pose proof(table_insert_linked s u x key lo tab kv size stride lanes M Insert Ax Ek Base Str8 Lo88 Gap Fit Cov Ts Lc)as Lu.
assert(Iu:Ya u i(n2w j))by(unfold Ya;rewrite Loc;exact I).
pose proof(Yar _ _ protected_precompiles(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],s)(proj1 M)eq_refl _ _ Insert)as Pk.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybe u i _(n2w 1)Iu)in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
rewrite word_add_n2w;split;[apply YaS|split;[split;[|split;[|split]]|split;[exact Tu|split;[(apply(companion_frame u);[reflexivity|exact Lu])|]]]].
- intros y Ny;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|rewrite Loc;exact(proj1 Fr y Ny)].
- intros a C;cbn[set_var set_locals memory];rewrite(Keep a C);exact(proj1(proj2 Fr)a C).
- cbn[set_var set_locals memaddrs];rewrite Dom;exact(proj1(proj2(proj2 Fr))).
- cbn[set_var set_locals globals];rewrite Pk;exact(proj2(proj2(proj2 Fr))).
- split;[exact Keep|split;[exact Grow|split;[exact Dom|split;[exact Byte|split;[exact Code|exact Keys]]]]].
Qed.
Theorem warm_loop_stateL(s t:state 64 F)j:mapped s ->Ya s x tab ->j<=bound ->warm_frameL s ->YOi s lo tab size stride ->linked_companion s lo tab size lanes ->Ya s i(n2w j) ->evaluate(While g(warm_body x i key),s)=(None,t) ->Ya t x tab/\warm_frameL t/\YOi t lo tab size stride/\linked_companion t lo tab size lanes/\Yeke lo tab s t.
Proof.
remember(bound-j)as left;revert j s Heqleft;induction left as[left IH]using(well_founded_induction N.lt_wf_0).
intros j s ->M Ax Range Fr Ts Lc I Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| | ]|]eqn:Gd in Run;try discriminate.
destruct(negb _)eqn:On in Run.
2:{ injection Run as<-;split;[exact Ax|split;[exact Fr|split;[exact Ts|split;[exact Lc|]]]].
split;[intros;reflexivity|split;[pose proof Ts as(hp&_&H&_);exists hp,hp;split;[exact H|split;[exact H|lia]]|split;[reflexivity|split;[reflexivity|split;[reflexivity|intros;reflexivity]]]]]. }
assert(J:j<bound).
{ apply(Guard s j w Fr I Range Gd);intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in On;discriminate On. }
destruct(clock s=?0)eqn:Tick in Run;[discriminate|].
destruct(evaluate(warm_body x i key,dec_clock s))as[[r|]u]eqn:Step in Run.
{ pose proof(YfT _ Bytes(dec_clock s)u _ Step)as Ex;destruct r;try discriminate;contradiction. }
destruct(warm_body_stepL(dec_clock s)u j M Ax J Fr Ts(companion_frame s(dec_clock s)_ _ _ _ eq_refl Lc)I Step)as(Iu&Fu&Tu&Lu&Eff).
assert(Au:Ya u x tab)by(unfold Ya;rewrite(proj1 Fu x Xi);rewrite<-(proj1 Fr x Xi);exact Ax).
destruct(IH(bound-(j+1))ltac:(lia)(j+1)u eq_refl(YQ _ _ _ _ Step M)Au ltac:(lia)Fu Tu Lu Iu Run)as(At&Ft&Tt&Lt&Eff2).
split;[exact At|split;[exact Ft|split;[exact Tt|split;[exact Lt|exact(Yekf lo tab s u t Eff Eff2)]]]].
Qed.
End WarmLoopL.
 
Lemma companion_of_empty {F}(s:state 64 F)lo tab size lanes:sourceBase<=w2n tab ->YkF size ->8<=8*lanes ->YOi s lo tab size(8*lanes) ->Yd7 s tab ->linked_companion s lo tab size lanes.
Proof.
intros Base Wid Str8(hp&a&H&Al&Lim&Contents&Out)Root.
exists hp,(Build_table_instance tab size lanes a);split;[exact H|split;[reflexivity|split;[reflexivity|split;[reflexivity|split]]]].
- split;[split;[exact Base|split;[exact Wid|split;[exact Str8|exact(YJz s hp tab size(8*lanes)a Contents)]]]|left;exact Root].
- intros b n c k(-> & ->)Seg.
unfold YZ,YJ8,YtA in Seg;cbn[Yx table_stride table_arrays_at table_lanes]in Seg.
destruct Out as(O1&O2&O3&O4).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
Qed.
 
Local Abbreviation lo:=(n2w 88:word 64).
Theorem level2_walkL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s1 tab stop site(root:prog 64)(st0:state 64 F){result:Prop}:mapped m ->Yo m h0 ->w2n h0<=w2n Yz ->YkJ bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->FLOOKUP(locals s1)(strlit "aa")=Some(ValWord tab) ->YxJ s1 tab stop 20 24 ->w2n h0<=w2n tab ->aligned 3 tab=true ->mapped s1 ->be s1=be m ->frozen bo arr pl rows n bs cells m h0 s1 ->
(exists kv,FLOOKUP(locals s1)(strlit "sender")=Some(ValWord kv) /\w2n lo<=w2n kv/\w2n kv+20<=w2n tab) ->
(exists base,FLOOKUP(globals s1)YDA=Some(ValWord base) /\w2n lo<=w2n base/\w2n base+360<=w2n tab) ->
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall a,YB lo(w2n tab-w2n lo)a ->memory s a=memory s1 a) ->memaddrs s=memaddrs s1 ->Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->exists kv,eval s address_key=Some(ValWord kv) /\w2n lo<=w2n kv/\w2n kv+20<=w2n tab) ->
(forall s3,YOi s3 lo tab 20 24 ->linked_companion s3 lo tab 20 3 ->mapped s3 ->be s3=be m ->frozen bo arr pl rows n bs cells m h0 s3 ->
(forall y,y<>strlit "i" ->FLOOKUP(locals s3)y=FLOOKUP(locals s1)y) ->
(forall a,YB lo(w2n tab-w2n lo)a ->memory s3 a=memory s1 a) ->memaddrs s3=memaddrs s1 ->reached root st0 Yekl s3 ->caller_path Ym6 YcP site Yekl s3 ->result) ->reached root st0 YKI s1 ->caller_path Ym6 YcP site YKI s1 ->result.
Proof.
intros Mm H0 Lh Im Cells Sp La Created Tlo At M1 B1 P1(kv&Ls&Kl&Kh)(base&Bp&Bl&Bh)(nalv&Ln&Nb&KA)L3 Q R.
pose proof(Yekn m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Lo88:88<=w2n lo)by(vm_compute;discriminate).
assert(Wlo:w2n lo=88)by reflexivity.
assert(Gap:w2n lo+24<=w2n tab)by(rewrite Wlo;change(w2n YG)with 2701132496 in G80;lia).
assert(Sp88:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n lo<=w2n a)by(intros c a Hc Rd;rewrite Wlo;pose proof(Sp c a Hc Rd);change(w2n YG)with 2701132496 in*;lia).
assert(Base:sourceBase<=w2n tab)by(change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia).
assert(Xi:strlit "aa"<>strlit "i")by discriminate.
pose proof(w2n_lt tab)as Tt.
rewrite aa_cont_shape in R,Q.
 
destruct(YvJ _ _ _ _ _ _ _ _ Q R eq_refl)as(x0&E0&R0&Q0);apply skip_run in E0;subst x0.
 
destruct(YvJ _ _ _ _ _ _ _ _ Q0 R0 eq_refl)as(x1&E1&R1&Q1).
destruct(Yekd s1 x1(strlit "aa")(Var Local(strlit "sender"))lo tab kv 20 24 3 M1 E1 La ltac:(cbn[eval];exact Ls)Base
ltac:(left;left;reflexivity)eq_refl ltac:(lia)Lo88 Gap ltac:(lia)(YYp lo tab kv 20 Yekq At Kl Kh)
(created_state s1 lo tab stop 20 24 Created Gap))as(T1&Keep1&Grow1&Loc1&Dom1&Byte1&Code1&Keys1).
assert(Cm0:linked_companion s1 lo tab 20 3).
{ apply(companion_of_empty s1 lo tab 20 3 Base ltac:(left;left;reflexivity)ltac:(lia)(created_state s1 lo tab stop 20 24 Created Gap)).
destruct Created as(_&_&_&ks&ns&od&hf&_&_&Rt&_);exact Rt. }
pose proof(table_insert_linked s1 x1(strlit "aa")(Var Local(strlit "sender"))lo tab kv 20 24 3 M1 E1 La ltac:(cbn[eval];exact Ls)Base
ltac:(lia)Lo88 Gap ltac:(lia)(YYp lo tab kv 20 Yekq At Kl Kh)(created_state s1 lo tab stop 20 24 Created Gap)Cm0)as Cm1.
pose proof(YQ _ _ _ _ E1 M1)as Mx1.
assert(Eff1:Yeke lo tab s1 x1)by exact(conj Keep1(conj Grow1(conj Dom1(conj Byte1(conj Code1 Keys1))))).
pose proof(Yekp m h0 bo arr pl rows n bs cells lo tab s1 x1 H0 Im Sp88 Tlo P1 M1 B1 Eff1 Mx1
ltac:(destruct T1 as(hq&_&Hq&_&Lq&_);exists hq;split;[exact Hq|exact Lq]))as Px1.
assert(Bx1:be x1=be m)by(rewrite Byte1;exact B1).
pose proof(Yar _ _ protected_precompiles(Yeki,s1)(proj1 M1)eq_refl _ _ E1)as Pk1.
 
destruct(YvJ _ _ _ _ _ _ _ _ Q1 R1 eq_refl)as(x2&E2&R2&Q2);apply skip_run in E2;subst x2.
 
destruct(YvJ _ _ _ _ _ _ _ _ Q2 R2 eq_refl)as(x3&E3&R3&Q3).
destruct(YcY _ _ _ _ E3)as(v3&Ev3& ->);cbn[eval]in Ev3;injection Ev3 as<-.
set(x3:=set_var(strlit "i")(ValWord(n2w 0))x1)in*.
assert(L3a:FLOOKUP(locals x3)(strlit "aa")=Some(ValWord tab))by(unfold x3;rewrite YgA by discriminate;rewrite Loc1;exact La).
 
destruct(YvJ _ _ _ _ _ _ _ _ Q3 R3 eq_refl)as(x4&E4&R4&Q4).
rewrite warm_loop_body in E4.
assert(Ptr3:FLOOKUP(globals x3)YDA=Some(ValWord base))by(unfold x3;cbn[set_var set_locals globals];rewrite Pk1;exact Bp).
assert(Mx3:mapped x3)by exact Mx1.
assert(Px3:frozen bo arr pl rows n bs cells m h0 x3)by(apply(frozen_same bo arr pl rows n bs cells m h0 x1 x3);[reflexivity|exact Px1]).
assert(I3:Ya x3(strlit "i")(n2w 0))by(apply YaS).
assert(Cm3:linked_companion x3 lo tab 20 3)by(apply(companion_frame x1);[reflexivity|exact Cm1]).
destruct(warm_loop_stateL(strlit "aa")(strlit "i")Ybcq Ybct lo tab 20 24 3 18 x3 Xi Base ltac:(left;left;reflexivity)eq_refl ltac:(lia)Lo88 Gap(proj1 warm_bodies_bytes)ltac:(change(dimword 64)with 18446744073709551616;lia))with(s:=x3)(t:=x4)(j:=0)as(L4a&Fr4&T4&Cm4&Eff4).
- intros s j w _ I J Gd Nz;cbn[Ybct eval]in Gd;unfold YuX in Gd;unfold Ya in I;rewrite I in Gd;cbn[asm.word_cmp ValWord]in Gd;rewrite Yekm in Gd by lia;destruct(N.ltb_spec j 18);[lia|injection Gd as<-;contradiction].
- intros s j(_&_&_&Ps)I J;exists(base+n2w(j*20))%w.
assert(W:w2n(base+n2w(j*20))%w=w2n base+j*20)by(rewrite Yq by lia;reflexivity).
split;[cbn[Ybcq eval extra.OPT_MMAP];unfold YuX;rewrite Ps,Ptr3;unfold Ya in I;rewrite I;change(Some(ValWord(base+(n2w j*n2w 20+n2w 0))%w)=Some(ValWord(base+n2w(j*20))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity|].
split;[lia|apply YYp;[exact Yekq|exact At|lia|lia]].
- exact Mx3.
- exact L3a.
- lia.
- split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
- exact T1.
- exact Cm3.
- exact I3.
- exact E4.
- pose proof(YQ _ _ _ _ E4 Mx3)as Mx4.
pose proof(Yekp m h0 bo arr pl rows n bs cells lo tab x3 x4 H0 Im Sp88 Tlo Px3 Mx3 Bx1 Eff4 Mx4
ltac:(destruct T4 as(hq&_&Hq&_&Lq&_);exists hq;split;[exact Hq|exact Lq]))as Px4.
destruct Eff4 as(Keep4&Grow4&Dom4&Byte4&Code4&Keys4).
destruct Fr4 as(Loc4&Mem4&Adr4&_).
 
destruct(YvJ _ _ _ _ _ _ _ _ Q4 R4 eq_refl)as(x5&E5&R5&Q5).
destruct(YcY _ _ _ _ E5)as(v5&Ev5& ->);cbn[eval]in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "i")(ValWord(n2w 0))x4)in*.
assert(Mx5:mapped x5)by exact Mx4.
assert(Px5:frozen bo arr pl rows n bs cells m h0 x5)by(apply(frozen_same bo arr pl rows n bs cells m h0 x4 x5);[reflexivity|exact Px4]).
assert(Bx5:be x5=be m)by(unfold x5;cbn[set_var set_locals be];rewrite Byte4;exact Bx1).
 
assert(Lc5:forall y,y<>strlit "i" ->FLOOKUP(locals x5)y=FLOOKUP(locals s1)y).
{ intros y Ny;unfold x5;rewrite YgA by(intros E;exact(Ny(eq_sym E)));rewrite(Loc4 y Ny);unfold x3;rewrite YgA by(intros E;exact(Ny(eq_sym E)));rewrite Loc1;reflexivity. }
assert(Mc5:forall a,YB lo(w2n tab-w2n lo)a ->memory x5 a=memory s1 a).
{ intros a C;unfold x5;cbn[set_var set_locals memory];rewrite(Mem4 a C);unfold x3;cbn[set_var set_locals memory];exact(Keep1 a C). }
assert(Ad5:memaddrs x5=memaddrs s1)by(unfold x5;cbn[set_var set_locals memaddrs];rewrite Adr4;unfold x3;cbn[set_var set_locals memaddrs];exact Dom1).
assert(Lna:FLOOKUP(locals x5)(strlit "nal")=Some(ValWord nalv))by(rewrite Lc5 by discriminate;exact Ln).
assert(L5a:FLOOKUP(locals x5)(strlit "aa")=Some(ValWord tab))by(rewrite Lc5 by discriminate;exact La).
 
destruct(YvJ _ _ _ _ _ _ _ _ Q5 R5 eq_refl)as(x6&E6&R6&Q6).
unfold Yekk in E6.
assert(Cm5:linked_companion x5 lo tab 20 3)by(apply(companion_frame x4);[reflexivity|exact Cm4]).
destruct(warm_loop_stateL(strlit "aa")(strlit "i")address_key Yekj lo tab 20 24 3(w2n nalv+1)x5 Xi Base ltac:(left;left;reflexivity)eq_refl ltac:(lia)Lo88 Gap(proj2 warm_bodies_bytes)ltac:(change(dimword 64)with 18446744073709551616;lia))with(s:=x5)(t:=x6)(j:=0)as(L6a&Fr6&T6&Cm6&Eff6).
+intros s j w(Fl&_&_&_)I J Gd Nz.
assert(Ns:Ya s(strlit "nal")nalv)by(unfold Ya;rewrite Fl by discriminate;exact Lna).
assert(Ge:eval s Yekj=Some(ValWord(if word_lt(n2w j)(nalv+n2w 1)%w then n2w 1 else n2w 0))).
{ apply Yeko;[cbn[eval];exact I|exact(Ybe s(strlit "nal")nalv(n2w 1)Ns)]. }
rewrite Gd in Ge;injection Ge as Ge.
rewrite<-(n2w_w2n nalv)in Ge;rewrite word_add_n2w,Yekm in Ge by lia.
destruct(N.ltb_spec j(w2n nalv+1));[exact H|contradiction].
+intros s j(Fl&Fm&Fa&_)I J.
destruct(KA s j ltac:(intros y Ny;rewrite(Fl y Ny);exact(Lc5 y Ny))ltac:(intros a C;rewrite(Fm a C);exact(Mc5 a C))ltac:(rewrite Fa;exact Ad5)I J)as(kv' &Ek&K1&K2).
exists kv';split;[exact Ek|split;[lia|apply YYp;[exact Yekq|exact At|lia|lia]]].
+exact Mx5.
+exact L5a.
+lia.
+split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
+exact T4.
+exact Cm5.
+apply YaS.
+exact E6.
+pose proof(YQ _ _ _ _ E6 Mx5)as Mx6.
pose proof(Yekp m h0 bo arr pl rows n bs cells lo tab x5 x6 H0 Im Sp88 Tlo Px5 Mx5 Bx5 Eff6 Mx6
ltac:(destruct T6 as(hq&_&Hq&_&Lq&_);exists hq;split;[exact Hq|exact Lq]))as Px6.
destruct Eff6 as(Keep6&Grow6&Dom6&Byte6&Code6&Keys6).
destruct Fr6 as(Loc6&Mem6&Adr6&_).
destruct(YvJ _ _ _ _ _ _ _ _ Q6 R6 eq_refl)as(x7&E7&R7&Q7);apply skip_run in E7;subst x7.
apply(L3 x6 T6 Cm6 Mx6 ltac:(rewrite Byte6;exact Bx5)Px6);[| |exact(eq_trans Adr6 Ad5)|exact Q7|exact R7].
*intros y Ny;rewrite(Loc6 y Ny);exact(Lc5 y Ny).
*intros a C;rewrite(Mem6 a C);exact(Mc5 a C).
Qed.
 
Lemma truncate_row_mono {F}(s:state 64 F)hp hq r:YaP s hp r ->w2n hp<=w2n hq ->YaP s hq r.
Proof.
intros((Base&Width&Wide&Rep) &Shape)Le;split;[|exact Shape].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(YlA s s hp hq _ _ _(table_lanes r)_ Rep Le Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma companion_grow {F}(s t:state 64 F)lo tab size lanes(hs B ht:word 64):linked_companion s lo tab size lanes ->Yo s hs ->w2n hs<=w2n B ->Yo t ht ->w2n hs<=w2n ht ->memaddrs t=memaddrs s ->be t=be s ->(forall c:word 64,88<=w2n c ->w2n c+8<=w2n B ->memory t c=memory s c) ->linked_companion t lo tab size lanes.
Proof.
intros(hp&r&H&A&Bt&L&T&Ap)Hs HB Ht Le Dom Byte Keep.
assert(E:hp=hs)by(unfold Yo in H,Hs;rewrite H in Hs;injection Hs as ->;reflexivity);subst hp.
exists ht,r;split;[exact Ht|split;[exact A|split;[exact Bt|split;[exact L|split;[|exact Ap]]]]].
apply(truncate_row_mono t hs ht r);[|exact Le].
apply(Yeq s t hs r T Dom Byte).
intros b len cell Seg(C1&C2).
destruct T as((Base&_&Wide&Rep) &_).
destruct(Ycw s hs _ _ _ _ Rep Base Wide b len Seg)as(B88&_&Hi).
apply Keep;lia.
Qed.
 
Theorem level3_table_keysL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s3 tab site(root:prog 64)(st0:state 64 F){result:Prop}:mapped m ->Yo m h0 ->w2n h0<=w2n Yz ->YkJ bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->w2n h0<=w2n tab ->YOi s3 lo tab 20 24 ->linked_companion s3 lo tab 20 3 ->mapped s3 ->be s3=be m ->frozen bo arr pl rows n bs cells m h0 s3 ->
(exists akv nk,FLOOKUP(locals s3)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals s3)(strlit "nkeys")=Some(ValWord nk) /\
w2n nk<9223372036854775808/\88<=w2n akv/\w2n akv+52*w2n nk<=w2n tab) ->
(forall s5 tab_ak,linked_companion s5 lo tab 20 3 ->linked_companion s5(n2w 88)tab_ak 52 7 ->YOi s5(n2w 88)tab_ak 52 56 ->YAG s5 lo tab 20 24 tab_ak ->w2n tab+88<=w2n tab_ak ->aligned 3 tab_ak=true ->
(exists hp,Yo s5 hp/\aligned 3 hp=true/\w2n tab_ak+88<=w2n hp<=w2n Yz) ->mapped s5 ->be s5=be m ->frozen bo arr pl rows n bs cells m h0 s5 ->FLOOKUP(locals s5)(strlit "ak")=Some(ValWord tab_ak) ->
(forall y,y<>strlit "i" ->y<>strlit "ak" ->FLOOKUP(locals s5)y=FLOOKUP(locals s3)y) ->
(forall c,88<=w2n c ->w2n c+8<=w2n tab_ak ->memory s5 c=memory s3 c) ->memaddrs s5=memaddrs s3 ->reached root st0 YMA s5 ->caller_path Ym6 YcP site YMA s5 ->result) ->reached root st0 Yekl s3 ->caller_path Ym6 YcP site Yekl s3 ->result.
Proof.
intros Mm H0 Lh Im Cells Sp Tlo T3 CmA3 M3 B3 P3(akv&nk&Lak&Lnk&Nb&A88&Aend)L4 Q R.
pose proof(Yekn m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Base:sourceBase<=w2n tab)by(change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia).
pose proof T3 as(hk&a3&Hk&Alk&Limk&Ct3&_).
pose proof(Yhi s3 hk tab 20 24 a3 Ct3 Base ltac:(lia)tab 88 ltac:(left;split;reflexivity))as(_&_&Tk).
assert(Basek:sourceBase<=w2n hk)by lia.
pose proof(Yeku s3 lo tab 20 24 hk T3 Base ltac:(lia)Hk)as Ti3.
pose proof(YDW bo arr pl rows n bs cells m h0 s3 M3 B3 P3)as Cs.
rewrite ak_node_shape in R,Q.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
assert(Fn:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&_);cbn[YGU extra.OPT_MMAP eval]in Args;injection Args as<-.
pose proof Look as Look';unfold lookup_code in Look';rewrite(proj1 M3),Fn in Look';destruct(_&&_)%bool in Look';[injection Look' as Body Loc Shape;subst|discriminate Look'].
lazymatch type of Ev with evaluate(_,?ent)=_=>destruct(Y2j ent mid hk 52 56 8 _ M3 Hk Basek Limk Alk ltac:(vm_compute;reflexivity)ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ev)as(-> &stop&Created)end.
assert(Af:Yefg(strlit "htab_new")=true)by(vm_compute;reflexivity).
destruct(Yeg2 s3 mid _ _ _ _ _ _ hk Af M3 Enter Ev Hk Limk)as(Grow&Low&Keys).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
pose proof(YQ _ _ _ _ Ev(M3:mapped(set_locals _(dec_clock s3))))as Mmid.
assert(Pmid:frozen bo arr pl rows n bs cells m h0 mid).
{ apply YIa;apply(Yeg0 bo arr pl rows n bs cells m h0 Im H0 s3 mid hk Cs Hk);[exact Mmid|rewrite Byte;exact B3|exact Grow|exact Low|exact Keys]. }
pose proof Created as(Hs&Als& (Rg1&Rg2) &_).
assert(Timid:YAG mid lo tab 20 24 hk).
{ apply(Yekv s3 mid lo tab 20 24 3 hk Ti3 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl Dom Byte).
- intros hs Hs';unfold Yo in Hs',Hk;rewrite Hk in Hs';injection Hs' as<-;exists stop;split;[exact Hs|split;[exact Als|lia]].
- intros c _ C;exact(Low c C). }
assert(Qc:reached root st0 Yeks(set_var(strlit "ak")(ValWord hk)(set_locals(locals s3)mid)))by(eapply reached_child;[exact Q|eapply continuation_run;eassumption]).
set(s4:=set_var(strlit "ak")(ValWord hk)(set_locals(locals s3)mid))in*.
rewrite ak_cont_shape in Path,Qc.
 
destruct(YvJ _ _ _ _ _ _ _ _ Qc Path eq_refl)as(x5&E5&R5&Q5).
destruct(YcY _ _ _ _ E5)as(v5&Ev5& ->);cbn[eval]in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "i")(ValWord(n2w 0))s4)in*.
assert(Mx5:mapped x5)by exact Mmid.
assert(Bx5:be x5=be m)by(unfold x5,s4;cbn[set_var set_locals be];rewrite Byte;exact B3).
assert(Px5:frozen bo arr pl rows n bs cells m h0 x5)by(apply(frozen_same bo arr pl rows n bs cells m h0 mid x5);[reflexivity|exact Pmid]).
assert(Lk5:FLOOKUP(locals x5)(strlit "ak")=Some(ValWord hk)).
{ unfold x5;rewrite YgA by discriminate;unfold s4;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]. }
assert(Lc5:forall y,y<>strlit "i" ->y<>strlit "ak" ->FLOOKUP(locals x5)y=FLOOKUP(locals s3)y).
{ intros y Ni Na;unfold x5;rewrite YgA by(intros E;exact(Ni(eq_sym E)));unfold s4;rewrite YgA by(intros E;exact(Na(eq_sym E)));reflexivity. }
assert(Ti5:YAG x5 lo tab 20 24 hk)by exact Timid.
assert(Ck5:YxJ x5 hk stop 52 56)by exact Created.
assert(Lakx:FLOOKUP(locals x5)(strlit "al_keys")=Some(ValWord akv))by(rewrite Lc5 by discriminate;exact Lak).
assert(Lnkx:FLOOKUP(locals x5)(strlit "nkeys")=Some(ValWord nk))by(rewrite Lc5 by discriminate;exact Lnk).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
 
destruct(YvJ _ _ _ _ _ _ _ _ Q5 R5 eq_refl)as(x6&E6&R6&Q6).
unfold key_loop in E6.
destruct(warm_loop_stateL(strlit "ak")(strlit "i")key_entry Yekt(n2w 88)hk 52 56 7(w2n nk)x5 ltac:(discriminate)Basek
ltac:(left;right;left;reflexivity)eq_refl ltac:(lia)ltac:(rewrite W88;lia)ltac:(rewrite W88;lia)key_body_bytes
ltac:(change(dimword 64)with 18446744073709551616;lia))with(s:=x5)(t:=x6)(j:=0)as(Lk6&Fr6&T6&CmK6&Eff6).
- intros s j w(Fl&_&_&_)I J Gd Nz.
assert(Ns:eval s(Var Local(strlit "nkeys"))=Some(ValWord nk))by(cbn[eval];rewrite Fl by discriminate;exact Lnkx).
pose proof(Yeko s(Var Local(strlit "i"))(Var Local(strlit "nkeys"))(n2w j)nk I Ns)as Ge.
change(eval s Yekt=Some(ValWord(if word_lt(n2w j)nk then n2w 1 else n2w 0)))in Ge.
rewrite Gd in Ge;injection Ge as Ge.
rewrite<-(n2w_w2n nk)in Ge;rewrite Yekm in Ge by lia.
destruct(N.ltb_spec j(w2n nk));[exact H|contradiction].
- intros s j(Fl&_&_&_)I J;exists(akv+n2w(j*52))%w.
assert(As:FLOOKUP(locals s)(strlit "al_keys")=Some(ValWord akv))by(rewrite Fl by discriminate;exact Lakx).
assert(W:w2n(akv+n2w(j*52))%w=w2n akv+j*52)by(rewrite Yq by(pose proof(w2n_lt tab);lia);reflexivity).
split;[cbn[key_entry eval extra.OPT_MMAP];rewrite As;unfold Ya in I;rewrite I;change(Some(ValWord(akv+(n2w j*n2w 52+n2w 0))%w)=Some(ValWord(akv+n2w(j*52))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity|].
split;[pose proof(w2n_lt tab);lia|apply YYp;[exact Yekq|exact Alk|rewrite W88;lia|lia]].
- exact Mx5.
- exact Lk5.
- lia.
- split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
- exact(created_state x5(n2w 88)hk stop 52 56 Ck5 ltac:(rewrite W88;lia)).
- apply(companion_of_empty x5(n2w 88)hk 52 7 Basek ltac:(left;right;left;reflexivity)ltac:(lia)(created_state x5(n2w 88)hk stop 52 56 Ck5 ltac:(rewrite W88;lia))).
destruct Ck5 as(_&_&_&ks&ns&od&hf&_&_&Rt&_);exact Rt.
- apply YaS.
- exact E6.
- pose proof(YQ _ _ _ _ E6 Mx5)as Mx6.
pose proof T6 as(h6&a6&H6&Al6&Lim6&Ct6&_).
pose proof(Yhi x6 h6 hk 52 56 a6 Ct6 Basek ltac:(lia)hk 88 ltac:(left;split;reflexivity))as(_&_&Hk6).
assert(Sp88:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n(n2w 88:word 64)<=w2n a)by(intros c a Hc Rd;rewrite W88;pose proof(Sp c a Hc Rd);change(w2n YG)with 2701132496 in*;lia).
pose proof(Yekp m h0 bo arr pl rows n bs cells(n2w 88)hk x5 x6 H0 Im Sp88 ltac:(lia)Px5 Mx5 Bx5 Eff6 Mx6
ltac:(exists h6;split;[exact H6|exact Lim6]))as Px6.
destruct Eff6 as(Keep6& (g5&g6&G5&G6&Gle) &Dom6&Byte6&Code6&Keys6).
destruct Fr6 as(Loc6&Mem6&Adr6&_).
assert(Ti6:YAG x6 lo tab 20 24 hk).
{ apply(Yekv x5 x6 lo tab 20 24 3 hk Ti5 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl Dom6 Byte6).
- intros hs Hs';unfold Yo in Hs',G5,G6,H6;rewrite G5 in Hs';injection Hs' as<-;rewrite G6 in H6;injection H6 as<-.
exists g6;split;[exact G6|split;[exact Al6|lia]].
- intros c C1 C2;apply Keep6;unfold YB;rewrite W88;lia. }
destruct(YvJ _ _ _ _ _ _ _ _ Q6 R6 eq_refl)as(x7&E7&R7&Q7);apply skip_run in E7;subst x7.
assert(MemA:forall c,88<=w2n c ->w2n c+8<=w2n hk ->memory x6 c=memory s3 c).
{ intros c C1 C2;rewrite(Mem6 c ltac:(unfold YB;rewrite W88;lia));unfold x5,s4;cbn[set_var set_locals memory];exact(Low c C2). }
assert(CmA6:linked_companion x6 lo tab 20 3).
{ apply(companion_grow s3 x6 lo tab 20 3 hk hk h6 CmA3 Hk(N.le_refl _)H6 ltac:(lia));
[rewrite Adr6;unfold x5,s4;cbn[set_var set_locals memaddrs];exact Dom|rewrite Byte6;unfold x5,s4;cbn[set_var set_locals be];exact Byte|exact MemA]. }
apply(L4 x6 hk CmA6 CmK6 T6 Ti6 ltac:(lia)Alk ltac:(exists h6;split;[exact H6|split;[exact Al6|lia]])Mx6 ltac:(rewrite Byte6;exact Bx5)Px6 Lk6);
[| |rewrite Adr6;unfold x5,s4;cbn[set_var set_locals memaddrs];exact Dom|exact Q7|exact R7].
+intros y Ni Na;rewrite(Loc6 y Ni);exact(Lc5 y Ni Na).
+intros c C1 C2;rewrite(Mem6 c ltac:(unfold YB;rewrite W88;lia));unfold x5,s4;cbn[set_var set_locals memory];exact(Low c C2).
Qed.
 
Lemma companion_keep_above {F}(s t:state 64 F)tab size lanes(hs ht:word 64):linked_companion s(n2w 88)tab size lanes ->Yo s hs ->Yo t ht ->w2n hs<=w2n ht ->memaddrs t=memaddrs s ->be t=be s ->
(forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n hs ->memory t c=memory s c) ->linked_companion t(n2w 88)tab size lanes.
Proof.
intros(hp&r&H&A&Bt&L&T&Ap)Hs Ht Le Dom Byte Keep.
assert(E:hp=hs)by(unfold Yo in H,Hs;rewrite H in Hs;injection Hs as ->;reflexivity);subst hp.
exists ht,r;split;[exact Ht|split;[exact A|split;[exact Bt|split;[exact L|split;[|exact Ap]]]]].
apply(truncate_row_mono t hs ht r);[|exact Le].
apply(Yeq s t hs r T Dom Byte).
intros b len cell Seg(C1&C2).
pose proof T as((Base&_&Wide&Rep) &_).
destruct(Ycw s hs _ _ _ _ Rep Base Wide b len Seg)as(B88&L24&Hi).
pose proof(Ap(n2w 88)(w2n tab-w2n(n2w 88:word 64))b len(conj eq_refl eq_refl)Seg)as Sa.
unfold YV in Sa;change(w2n(n2w 88:word 64))with 88 in Sa.
pose proof Base as Bs;rewrite A in Bs;change(2701131776<=w2n tab)in Bs.
apply Keep;lia.
Qed.
 
Lemma insert_call_linked {F}(u t:state 64 F)x key tab kv hp r(owns:word 64->N->Prop):mapped u ->evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t) ->FLOOKUP(locals u)x=Some(ValWord tab) ->eval u key=Some(ValWord kv) ->Yo u hp ->aligned 3 hp=true ->w2n hp<=w2n Yz ->YaP u hp r ->Yx r=tab ->Yaw owns r ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(forall cell,Ycz kv(Yau r)cell ->exists b n,owns b n/\YB b n cell) ->w2n kv+Yau r<=dimword 64 ->exists stop new,Yo t stop/\w2n hp<=w2n stop/\YaP t stop(YdD r new) /\Yaw owns(YdD r new) /\
forall b n a,owns b n ->YB b n a ->memory t a=memory u a.
Proof.
intros Mu Run Lx Ek H Al Lim Tr At Ap Owns Cover Fit.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&v&z&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:Ya e(strlit "t")(Yx r))by(rewrite At;unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:Ya e(strlit "key")kv)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:Ya e(strlit "value")(n2w 1))by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Te:YaP e hp r)by(apply(Yib u e hp r);[reflexivity|exact Tr]).
assert(He:Yo e hp)by exact H.
assert(G:Yc1 e hp owns[r]).
{ split;[intros r0[<-|[]];exact(conj(proj1 Te)Ap)|intros r0 q[<-|[]][<-|[]]N;contradiction]. }
assert(Cv:forall cell,Ycz kv(Yau r)cell ->exists b n,Ym0 owns[]b n/\YB b n cell).
{ intros cell Q;destruct(Cover cell Q)as(b&n&O&C);exists b,n;split;[left;exact O|exact C]. }
destruct(YeoL e z hp owns r[]kv(n2w 1)v Te G(fun q I=>match I with end)Owns Cv Fit He Al Lim Me Ht Hk Hv Body)as(stop&new&Hz&Alz&Span&_&Tz&Gz&Keep).
exists stop,new;split;[exact Hz|split;[exact(proj1 Span)|split;[apply(Yib z _ stop _);[reflexivity|exact Tz]|split]]].
- exact(proj2(proj1 Gz _(or_introl eq_refl))).
- intros b n a O C;exact(Keep b n a(or_introl O)C).
Qed.
 
Theorem level4_reached_tablesL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s5 tab tab_ak site mv:Yo m h0 ->w2n h0<=w2n Yz ->YkJ bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->w2n h0<=w2n tab ->aligned 3 tab=true ->aligned 3 tab_ak=true ->YAG s5(n2w 88)tab 20 24 tab_ak ->w2n tab+88<=w2n tab_ak ->linked_companion s5(n2w 88)tab 20 3 ->linked_companion s5(n2w 88)tab_ak 52 7 ->
(exists hp,Yo s5 hp/\aligned 3 hp=true/\w2n tab_ak+88<=w2n hp<=w2n Yz) ->mapped s5 ->be s5=be m ->frozen bo arr pl rows n bs cells m h0 s5 ->FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab) ->FLOOKUP(locals s5)(strlit "ak")=Some(ValWord tab_ak) ->FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv) ->w2n h0<=w2n mv ->w2n mv+176<=w2n tab ->
(exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s5)(strlit "tx") ->memaddrs u=memaddrs s5 ->memory u=memory s5 ->eval u(YKF 152)=Some(ValWord r)) /\(r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab)) ->
(forall u,reached YMA s5 YOB u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YelF m h0 bo arr pl rows n bs cells u(clock site)) ->
(exists st pad,Yb5 s5 st pad YG) ->caller_path Ym6 YcP site YMA s5 ->(YOi s5(n2w 88)tab_ak 52 56 ->
(YbW site mv 152/\YbW site mv 160) /\Ya site(strlit "m")mv/\(YMk site mv h0 tab/\(eval s5(YKF 152)=Some(ValWord(n2w 0)) ->YelK site mv h0)) /\(forall field,(field<=24 \/field=40 \/field=48) ->Yj site mv field=Yj s5 mv field) /\(forall recipient,eval s5(YKF 152)=Some(ValWord recipient) ->recipient<>n2w 0 ->Yj site mv 32=panSem.Word recipient)) /\frozen bo arr pl rows n bs cells m h0 site/\
forall x,w2n YG<=w2n x ->w2n x+8<=w2n h0 ->
(forall u,reached YMA s5 YOB u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YelG u(clock site)x) ->memory site x=memory s5 x.
Proof.
intros H0 Lh Im Cells Sp Tlo At Atk Ti5 Gk CmA5 CmK5(hp5&Hp5&Al5&Lo5&Hi5)M5 B5 P5 La5 Lk5 Lm5 Hm Mt(r&Er&Rr)GA(st&pad&Lay5)R.
pose proof(Yekn m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Fh:w2n YG<=w2n h0)by lia.
assert(Base:sourceBase<=w2n tab)by(change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
pose proof(w2n_lt tab)as Tt.
rewrite empty_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
destruct(Y9l s5 mid _ _ _ _ _(proj1 M5)Enter Ev)as(p&nb&Hp&Av& -> &Mm6&Dm6&Bm6&Cm6&Gm6&Hn6&Room6&Lim6).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold Yo in Hp,Hp5;rewrite Hp5 in Hp;injection Hp as<-.
set(s6:=set_var(strlit "empty")(ValWord hp5)(set_locals(locals s5)mid))in*.
set(H6:=Yab hp5(n2w 8))in*.
assert(M6:mapped s6)by(split;[exact(eq_trans Cm6(proj1 M5))|exact(eq_trans Dm6(proj2 M5))]).
assert(B6:be s6=be m)by(unfold s6;cbn[set_var set_locals be];rewrite Bm6;exact B5).
assert(Hs6:Yo s6 H6)by exact Hn6.
assert(Room:w2n hp5+8<=w2n H6)by(pose proof(Room6 Hi5);change(w2n(n2w 8:word 64))with 8 in*;lia).
assert(Mem6:memory s6=memory s5)by exact Mm6.
assert(D6:memaddrs s6=memaddrs s5)by exact Dm6.
assert(Lc6:forall y,y<>strlit "empty" ->FLOOKUP(locals s6)y=FLOOKUP(locals s5)y)by(intros y Ny;unfold s6;rewrite YgA by(intros E;exact(Ny(eq_sym E)));reflexivity).
assert(P6:frozen bo arr pl rows n bs cells m h0 s6).
{ pose proof(YDW bo arr pl rows n bs cells m h0 s5 M5 B5 P5)as C5.
apply YIa;apply(Yeg0 bo arr pl rows n bs cells m h0 Im H0 s5 s6 hp5 C5 Hp5 M6 B6).
- exists H6;split;[exact Hs6|pose proof C5 as(_&_& (q&Q&Ql&_) &_);unfold Yo in Q;rewrite Hp5 in Q;injection Q as<-;split;[lia|exact Lim6]].
- intros a _;rewrite Mem6;reflexivity.
- intros k In;exact(Gm6 k(Yel5 k In)). }
assert(Ti6:YAG s6(n2w 88)tab 20 24 tab_ak).
{ apply(YelB s5 s6 tab 20 24 3 tab_ak Ti5 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D6 ltac:(rewrite B6;exact(eq_sym B5))).
- intros hs Hs';unfold Yo in Hs';rewrite Hp5 in Hs';injection Hs' as<-;exists H6;split;[exact Hs6|split;[exact(Ylx _ _)|lia]].
- intros c _ _;rewrite Mem6;reflexivity. }
assert(La6:FLOOKUP(locals s6)(strlit "aa")=Some(ValWord tab))by(rewrite Lc6 by discriminate;exact La5).
assert(Lk6:FLOOKUP(locals s6)(strlit "ak")=Some(ValWord tab_ak))by(rewrite Lc6 by discriminate;exact Lk5).
assert(Lm6:FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv))by(rewrite Lc6 by discriminate;exact Lm5).
assert(Le6:FLOOKUP(locals s6)(strlit "empty")=Some(ValWord hp5))by(unfold s6;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Er6:eval s6(YKF 152)=Some(ValWord r))by(apply Er;[rewrite Lc6 by discriminate;reflexivity|exact D6|exact Mem6]).
assert(Lay6:Yb5 s6 st pad YG).
{ destruct Lay5 as(Ks&Kp&Rest);split;[|split;[|exact Rest]].
- change(FLOOKUP(globals mid)(strlit "keccak_st")=Some(ValWord st));rewrite(Gm6(strlit "keccak_st")ltac:(discriminate));exact Ks.
- change(FLOOKUP(globals mid)(strlit "keccak_pad")=Some(ValWord pad));rewrite(Gm6(strlit "keccak_pad")ltac:(discriminate));exact Kp. }
rewrite empty_cont_shape in Path.
 
destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(s7&E7&R7).
rewrite if_piece_shape in E7;rewrite evaluate_eqn in E7;cbn[evaluate_body]in E7.
assert(Gd:eval s6 recipient_guard=Some(ValWord(if bool_decide(r=n2w 0)then n2w 1 else n2w 0)))by exact(YelI s6(YKF 152)(panLang.Const(n2w 0))r(n2w 0)Er6 eq_refl).
rewrite Gd in E7.
assert(Post:(r=n2w 0 ->Yj s7 mv 104=panSem.Word(n2w 0)) /\(forall field,(field<=24 \/field=40 \/field=48) ->Yj s7 mv field=Yj s6 mv field) /\(forall x,w2n YG<=w2n x ->w2n x+8<=w2n h0 ->
(forall u,reached YMA s5 YOB u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YelG u(clock site)x) ->memory s7 x=memory s6 x) /\frozen bo arr pl rows n bs cells m h0 s7/\mapped s7/\be s7=be m/\
FLOOKUP(locals s7)(strlit "aa")=Some(ValWord tab) /\FLOOKUP(locals s7)(strlit "ak")=Some(ValWord tab_ak) /\
FLOOKUP(locals s7)(strlit "m")=Some(ValWord mv) /\memaddrs s7=memaddrs s6/\
(forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n H6 ->memory s7 c=memory s6 c) /\
exists H7 kv,Yo s7 H7/\aligned 3 H7=true/\w2n H6<=w2n H7<=w2n Yz/\
memory s7(mv+n2w 32)%w=panSem.Word kv/\pred_set.IN(mv+n2w 32)%w(memaddrs s6) /\
(r=n2w 0 ->aligned 3 kv=true/\w2n H6<=w2n kv/\w2n kv+24<=w2n H7) /\(r<>n2w 0 ->kv=r) /\((88<=w2n kv/\w2n kv+20<=w2n tab) \/(w2n tab_ak<=w2n kv/\w2n kv+20<=w2n H7))).
{ destruct(bool_decide(r=n2w 0))eqn:Rz;cbn[negb]in E7.
- apply bool_decide_spec in Rz;subst r.
change(evaluate(YOB,s6)=(None,s7))in E7.
assert(A6:reached YMA s5 Yekz s6).
{ rewrite empty_node_shape;unfold s6;eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]. }
assert(Qif:reached YMA s5 Yel0 s6)by(eapply reached_child;[exact A6|rewrite empty_cont_shape;apply seq_left_run]).
assert(Qc:reached YMA s5 YOB s6).
{ eapply reached_child;[exact Qif|rewrite if_piece_shape;exact(branch_run _ _ _ _ _ Gd)]. }
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ R7))as T7.
destruct(YelH m s6 s7 h0 bo arr pl rows n bs cells mv tab hp5 H6 st pad(clock site)H0 Im Sp(GA s6 Qc Mem6(Lc6(strlit "sender")ltac:(discriminate)))T7 M6 B6 P6 Lm6 Le6 Hm Mt Fh
Hs6 ltac:(exact(Ylx _ _))Lim6 Lay6 E7)as(Code7&Field7&W7&P7&M7&B7&Lc7&D7&K7& (H7&ctv&Hh7&Ah7&Act&Lc&Rc&Li7&Mw) &Dw).
split;[intros;exact Code7|].
split;[intros field Small;apply Field7;lia|].
split;[intros x A Z GAword;exact(W7 x A Z(GAword s6 Qc Mem6(Lc6(strlit "sender")ltac:(discriminate))))|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite Lc7 by discriminate;exact La6|split;[rewrite Lc7 by discriminate;exact Lk6|]]]]].
split;[rewrite Lc7 by discriminate;exact Lm6|split;[exact D7|split;[intros c C1 C2;apply K7;lia|]]].
exists H7,ctv;split;[exact Hh7|split;[exact Ah7|split;[lia|split;[exact Mw|split;[exact Dw|split;[intros _;split;[exact Act|lia]|split;[congruence|right;lia]]]]]]].
- assert(Rnz:r<>n2w 0)by(intros E;subst r;rewrite(proj2(bool_decide_spec _)eq_refl)in Rz;discriminate Rz).
change(evaluate(Yel1,s6)=(None,s7))in E7.
destruct(YelC m s6 s7 h0 bo arr pl rows n bs cells mv tab r hp5 H0 Im M6 B6 P6 Lm6 Le6 Hm Mt Er6 E7)as(Field7&W7&P7&M7&B7&L7&G7&D7&K7&Mw&Dw).
split;[contradiction|].
split;[exact Field7|].
split;[intros x A Z _;apply W7;lia|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite L7;exact La6|split;[rewrite L7;exact Lk6|]]]]].
split;[rewrite L7;exact Lm6|split;[exact D7|split;[intros c C1 _;exact(K7 c C1)|]]].
exists H6,r;split;[unfold Yo;rewrite G7;exact Hs6|split;[exact(Ylx _ _)|split;[lia|split;[exact Mw|split;[exact Dw|split;[contradiction|split;[auto|left;exact(Rr Rnz)]]]]]]]. }
destruct Post as(Code7&Field7&W7&P7&M7&B7&La7&Lk7&Lm7&D7&K7&H7&kv&Hh7&Ah7& (Lo7&Hi7) &Mw7&Dw&IfCreate&IfCall&Cov).
assert(Ti7:YAG s7(n2w 88)tab 20 24 tab_ak).
{ apply(YelB s6 s7 tab 20 24 3 tab_ak Ti6 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D7 ltac:(rewrite B7;exact(eq_sym B6))).
- intros hs Hs';unfold Yo in Hs',Hs6;rewrite Hs6 in Hs';injection Hs' as<-;exists H7;split;[exact Hh7|split;[exact Ah7|lia]].
- intros c Lo Hi;apply K7;lia. }
 
destruct(path_seq _ _ _ _ _ _ R7 eq_refl)as(x7&E8&R8);apply skip_run in E8;subst x7.
destruct(path_seq _ _ _ _ _ _ R8 eq_refl)as(s8&E9&R9).
destruct(Y7X s7 s8 136(panLang.Const(n2w 1))mv E9 Lm7 ltac:(intros v E;cbn[eval]in E;injection E as<-;eauto))as(w136&_&K8&_&_&L8&G8&D8&B8&C8).
assert(Ne136:forall c:word 64,(w2n c<w2n mv \/w2n mv+144<=w2n c \/(w2n mv<=w2n c/\w2n c+8<=w2n mv+136)) ->c<>(mv+n2w 136)%w)by(intros c Oc E;subst c;rewrite Yxq in Oc by lia;lia).
assert(M8:mapped s8)by(split;[rewrite C8;exact(proj1 M7)|rewrite D8;exact(proj2 M7)]).
assert(B8':be s8=be m)by(rewrite B8;exact B7).
assert(P8:frozen bo arr pl rows n bs cells m h0 s8).
{ pose proof(YDW bo arr pl rows n bs cells m h0 s7 M7 B7 P7)as C7.
apply YIa;apply(Yeg1 bo arr pl rows n bs cells m h0 Im H0 s7 s8 C7 M8 B8' G8);intros a A;apply K8,Ne136;left;lia. }
assert(Ti8:YAG s8(n2w 88)tab 20 24 tab_ak).
{ apply(YelB s7 s8 tab 20 24 3 tab_ak Ti7 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D8 ltac:(rewrite B8;reflexivity)).
- intros hs Hs';exists hs;split;[unfold Yo in*;rewrite G8;exact Hs'|unfold Yo in Hs',Hh7;rewrite Hh7 in Hs';injection Hs' as<-;split;[exact Ah7|lia]].
- intros c C1 _;apply K8,Ne136;right;left;lia. }
assert(Mw8:memory s8(mv+n2w 32)%w=panSem.Word kv)by(rewrite K8;[exact Mw7|apply Ne136;right;right;rewrite Yxq by lia;lia]).
assert(Hh8:Yo s8 H7)by(unfold Yo;rewrite G8;exact Hh7).
assert(CmA8:linked_companion s8(n2w 88)tab 20 3).
{ apply(companion_keep_above s5 s8 tab 20 3 hp5 H7 CmA5 Hp5 Hh8 ltac:(lia));[rewrite D8,D7;exact D6|exact(eq_trans B8'(eq_sym B5))|].
intros c C1 C2;rewrite(K8 c(Ne136 c ltac:(right;left;lia))),(K7 c ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
assert(CmK8:linked_companion s8(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s5 s8 tab_ak 52 7 hp5 H7 CmK5 Hp5 Hh8 ltac:(lia));[rewrite D8,D7;exact D6|exact(eq_trans B8'(eq_sym B5))|].
intros c C1 C2;rewrite(K8 c(Ne136 c ltac:(right;left;lia))),(K7 c ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
 
destruct(path_seq _ _ _ _ _ _ R9 eq_refl)as(s9&E10&R10).
pose proof Ti8 as(hq&a&Hq&Alq&Limq&Ctq&Outq&Endq).
unfold Yo in Hq,Hh8;rewrite Hh8 in Hq;injection Hq as<-.
pose proof(Yhi s8 H7 tab 20 24 a Ctq Base ltac:(lia))as Segs.
assert(Tq:w2n tab+88<=w2n H7)by(pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia).
set(owns:=fun(b:word 64)(len:N)=>(b=n2w 88/\len=w2n tab-88) \/(b=tab_ak/\len=w2n H7-w2n tab_ak)).
assert(Ek:eval s8(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))=Some(ValWord kv)).
{ apply(Yel4 s8 _(mv+n2w 32)%w kv);[exact(Ybe s8(strlit "m")mv(n2w 32)ltac:(unfold Ya;rewrite L8;exact Lm7))|rewrite D8,D7;exact Dw|exact Mw8]. }
assert(State:exists hp a,Yo s8 hp/\aligned 3 hp=true/\w2n hp<=w2n Yz/\YYS s8 hp tab 20 24 a/\
forall b len,owns b len ->YnJ b len tab(array_keys a)(array_nodes a)(array_order a)(YcX a)24/\
88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ exists H7,a;split;[exact Hh8|split;[exact Ah7|split;[exact Hi7|split;[exact Ctq|]]]].
intros b len[(-> & ->)|(-> & ->)].
- split;[rewrite W88 in Outq;exact Outq|rewrite W88;lia].
- split;[|lia].
unfold YnJ,YV.
pose proof(Endq tab 88 ltac:(left;split;reflexivity))as E1;pose proof(Endq _ _ ltac:(right;left;split;reflexivity))as E2;pose proof(Endq _ _ ltac:(right;right;left;split;reflexivity))as E3;pose proof(Endq _ _ ltac:(right;right;right;split;reflexivity))as E4.
lia. }
assert(Cover:forall c,Ycz kv 20 c ->exists b len,owns b len/\YB b len c).
{ intros c Q;destruct Cov as[(C1&C2)|(C1&C2)].
- exists(n2w 88),(w2n tab-88);split;[left;split;reflexivity|].
pose proof(YYp(n2w 88)tab kv 20 Yekq At ltac:(rewrite W88;lia)C2 c Q)as Qc;rewrite W88 in Qc;exact Qc.
- exists tab_ak,(w2n H7-w2n tab_ak);split;[right;split;reflexivity|].
exact(YYp tab_ak H7 kv 20 Atk Ah7 C1 C2 c Q). }
assert(Fitk:w2n kv+20<=dimword 64).
{ pose proof Tt as Tt';change(dimword 64)with 18446744073709551616 in*;change(w2n Yz)with 2952790016 in Hi7;destruct Cov as[(_&C2)|(_&C2)];lia. }
destruct(Yekx s8 s9(strlit "aa")(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))tab kv 20 24 3 owns
M8 E10 ltac:(rewrite L8;exact La7)Ek Base ltac:(left;left;reflexivity)eq_refl Fitk State Cover)as((stop&anew&Stop&Contents&Apart) &Kept9& (hu9&ht9&Hu9&Ht9&At9&Lo9&Hi9) &L9&D9&B9&C9&Keys9).
unfold Yo in Hu9,Hh8;rewrite Hh8 in Hu9;injection Hu9 as<-.
destruct CmA8 as(ha&ra&Ha&Ara&Bra&Lra&Tra&Apa).
assert(Eh:ha=H7)by(unfold Yo in Ha;rewrite Hh8 in Ha;injection Ha as ->;reflexivity);subst ha.
pose proof Tra as((_&_&_&RepA) &_);rewrite Ara in RepA.
pose proof(Ye6S s8 H7 H7 tab _ _ _ _ _ _ RepA(YJz s8 H7 tab 20 24 a Ctq))as Ea.
assert(ApO:Yaw owns ra).
{ intros b len c k[(-> & ->)|(-> & ->)]Seg.
- pose proof(Apa(n2w 88)(w2n tab-w2n(n2w 88:word 64))c k(conj eq_refl eq_refl)Seg)as Sa.
unfold YV in*;rewrite W88 in*;lia.
- unfold YZ in Seg;rewrite Ara,Ea in Seg;unfold table_stride in Seg;rewrite Lra in Seg.
pose proof(Endq c k Seg);unfold YV;lia. }
destruct(insert_call_linked s8 s9(strlit "aa")(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))tab kv H7 ra owns
M8 E10 ltac:(rewrite L8;exact La7)Ek Hh8 Ah7 Hi7 Tra Ara ApO
ltac:(intros b0 n0[(-> & ->)|(-> & ->)];rewrite ?W88;lia)ltac:(rewrite Bra;intros cell Q;destruct(Cover cell Q)as(b0&n0&O&C);exists b0,n0;exact(conj O C))ltac:(rewrite Bra;exact Fitk))as(stopA&newA&HA&LeA&TA&ApA&KeepA).
assert(CmA9:linked_companion s9(n2w 88)tab 20 3).
{ exists stopA,(YdD ra newA);split;[exact HA|split;[exact Ara|split;[exact Bra|split;[exact Lra|split;[exact TA|]]]]].
intros b0 n0 c k(-> & ->)Seg;rewrite W88.
exact(ApA(n2w 88)(w2n tab-88)c k(or_introl(conj eq_refl eq_refl))Seg). }
assert(CmK9:linked_companion s9(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s8 s9 tab_ak 52 7 H7 stopA CmK8 Hh8 HA LeA D9 B9).
intros c C1 C2;exact(Kept9 tab_ak(w2n H7-w2n tab_ak)c(or_intror(conj eq_refl eq_refl))ltac:(unfold YB;lia)). }
pose proof(YQ _ _ _ _ E10 M8)as M9.
assert(B9':be s9=be m)by(rewrite B9;exact B8').
assert(P9:frozen bo arr pl rows n bs cells m h0 s9).
{ pose proof(YDW bo arr pl rows n bs cells m h0 s8 M8 B8' P8)as Cq.
pose proof Cq as(_&_& (q&Q&Ql&_) &_);unfold Yo in Q;rewrite Hh8 in Q;injection Q as<-.
apply YIa;apply(Yegq m h0 bo arr pl rows n bs cells s8 s9 Cq M9 B9').
- exists ht9;split;[exact Ht9|lia].
- intros c(cc&Hc&Rd);apply(Kept9(n2w 88)(w2n tab-88)c(or_introl(conj eq_refl eq_refl))).
unfold YB;rewrite W88;pose proof(Sp cc c Hc Rd);pose proof(Yefz bo arr pl rows n bs cells m h0 Im H0 cc c Hc Rd).
change(w2n YG)with 2701132496 in*;lia.
- exact Keys9. }
assert(Lm9:FLOOKUP(locals s9)(strlit "m")=Some(ValWord mv))by(rewrite L9,L8;exact Lm7).
 
destruct(path_seq _ _ _ _ _ _ R10 eq_refl)as(x9&E11&R11);apply skip_run in E11;subst x9.
destruct(path_seq _ _ _ _ _ _ R11 eq_refl)as(s10&E12&R12).
destruct(Y7X s9 s10 152(Var Local(strlit "aa"))mv E12 Lm9
ltac:(intros v E;cbn[eval]in E;rewrite L9,L8,La7 in E;injection E as<-;eauto))as(w152&E152&K10&W152&A152&L10&G10&D10&B10&C10).
assert(M10:mapped s10)by(split;[rewrite C10;exact(proj1 M9)|rewrite D10;exact(proj2 M9)]).
assert(B10':be s10=be m)by(rewrite B10;exact B9').
assert(P10:frozen bo arr pl rows n bs cells m h0 s10).
{ pose proof(YDW bo arr pl rows n bs cells m h0 s9 M9 B9' P9)as Cq.
apply YIa;apply(Yeg1 bo arr pl rows n bs cells m h0 Im H0 s9 s10 Cq M10 B10' G10).
intros c A;apply K10;intros E;subst c;rewrite Yxq in A by lia;lia. }
destruct(path_seq _ _ _ _ _ _ R12 eq_refl)as(s11&E13&R13).
destruct(Y7X s10 s11 160(Var Local(strlit "ak"))mv E13 ltac:(rewrite L10;exact Lm9)ltac:(intros v E;cbn[eval]in E;rewrite L10,L9,L8,Lk7 in E;injection E as<-;eauto))as(w160&E160&K11&W160&A160&L11&G11&D11&B11&C11).
assert(M11:mapped s11)by(split;[rewrite C11;exact(proj1 M10)|rewrite D11;exact(proj2 M10)]).
assert(B11':be s11=be m)by(rewrite B11;exact B10').
assert(P11:frozen bo arr pl rows n bs cells m h0 s11).
{ pose proof(YDW bo arr pl rows n bs cells m h0 s10 M10 B10' P10)as Cq.
apply YIa;apply(Yeg1 bo arr pl rows n bs cells m h0 Im H0 s10 s11 Cq M11 B11' G11).
intros c A;apply K11;intros E;subst c;rewrite Yxq in A by lia;lia. }
pose proof(YelJ _ _ _ _ _ R13 invoke_tail_marked)as SiteEq;subst site.
assert(HA11:Yo s11 stopA)by(unfold Yo in*;rewrite G11,G10;exact HA).
assert(Far:forall c:word 64,w2n tab<=w2n c ->memory s11 c=memory s9 c).
{ intros c C;rewrite K11,K10;[reflexivity| |];intros E;subst c;rewrite Yxq in C by lia;lia. }
assert(CmA11:linked_companion s11(n2w 88)tab 20 3).
{ apply(companion_keep_above s9 s11 tab 20 3 stopA stopA CmA9 HA HA11(N.le_refl _));[rewrite D11,D10;reflexivity|rewrite B11,B10;reflexivity|].
intros c C1 _;exact(Far c C1). }
assert(CmK11:linked_companion s11(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s9 s11 tab_ak 52 7 stopA stopA CmK9 HA HA11(N.le_refl _));[rewrite D11,D10;reflexivity|rewrite B11,B10;reflexivity|].
intros c C1 _;apply Far;lia. }
assert(Links:YbW s11 mv 152/\YbW s11 mv 160).
{ split.
- destruct CmA11 as(h&r0&_&Ar0&_&_&Tr0&_);exists h,r0;split;[rewrite Ar0|exact Tr0].
unfold Yj;rewrite K11;[pose proof E152 as Q;cbn[eval]in Q;rewrite L9,L8,La7 in Q;injection Q as<-;exact W152|].
intros E;apply(f_equal w2n)in E;rewrite !Yxq in E by lia;lia.
- destruct CmK11 as(h&r0&_&Ar0&_&_&Tr0&_);exists h,r0;split;[rewrite Ar0|exact Tr0].
unfold Yj;pose proof E160 as Q;cbn[eval]in Q;rewrite L10,L9,L8,Lk7 in Q;injection Q as<-;exact W160. }
split.
{ intros Tk5;split;[exact Links|];split;[unfold Ya;rewrite L11,L10;exact Lm9|].
split.
2:{ split.
2:{ intros recipient Eval Nz;pose proof(Er s5 eq_refl eq_refl eq_refl)as Read.
rewrite Read in Eval;injection Eval as<-;rewrite<-(IfCall Nz).
unfold Yj;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yxq in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 32)%w(or_introl(conj eq_refl eq_refl)))by(unfold YB;rewrite W88,Yxq by lia;change(w2n YG)with 2701132496 in Fh;lia).
exact Mw8. }
intros field Small;unfold Yj in*;assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply Yxq;lia).
rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yxq in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w field)%w(or_introl(conj eq_refl eq_refl)))by(unfold YB;rewrite W88;change(w2n YG)with 2701132496 in Fh;lia).
rewrite K8 by(apply Ne136;right;right;lia);rewrite(Field7 field Small),Mem6;reflexivity. }
pose proof(eq_trans(eq_sym Stop)Ht9)as Eq;injection Eq as<-.
assert(H11:Yo s11 stop)by(unfold Yo;rewrite G11,G10;exact Stop).
assert(Bak:sourceBase<=w2n tab_ak)by lia.
pose proof(Yeku s5(n2w 88)tab_ak 52 56 hp5 Tk5 Bak ltac:(lia)Hp5)as Tk.
assert(Tk11:YAG s11(n2w 88)tab_ak 52 56 hp5).
{ apply(YelB s5 s11 tab_ak 52 56 7 hp5 Tk Bak ltac:(lia)ltac:(left;right;left;reflexivity)eq_refl).
- rewrite D11,D10,D9,D8,D7;exact D6.
- rewrite B11';exact(eq_sym B5).
- intros h H;pose proof(eq_trans(eq_sym H)Hp5)as E;injection E as<-;exists stop;split;[exact H11|split;[exact At9|lia]].
- intros x X Y;rewrite K11,K10 by(intros E;subst x;rewrite Yxq in X by lia;lia).
rewrite(Kept9 tab_ak(w2n H7-w2n tab_ak)x(or_intror(conj eq_refl eq_refl)))by(unfold YB;lia).
rewrite(K8 x(Ne136 x ltac:(right;left;lia))),(K7 x ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
destruct Tk11 as(hk&knew&Hk&_&_&Ck&_&KEnd).
pose proof(eq_trans(eq_sym Hk)H11)as Eq;injection Eq as<-.
set(aa:=Build_table_instance tab 20 3 anew).
set(ak:=Build_table_instance tab_ak 52 7 knew).
assert(Ar:YaB s9 hk aa).
{ split;[exact Base|split;[left;left;reflexivity|split;[change(8<=24);lia|exact Contents]]]. }
assert(A11:YaB s11 hk aa).
{ split;[exact Base|split;[left;left;reflexivity|split;[exact(proj1(proj2(proj2 Ar)))|]]].
apply(YfL s9 s11 hk hk tab 20 24 3 anew Contents(N.le_refl _) (or_introl(or_introl eq_refl))eq_refl).
- rewrite D11,D10;reflexivity.
- rewrite B11,B10;reflexivity.
- intros b len x Seg[X Y];pose proof(proj1(Yde s9 hk aa b len Ar Seg))as Begin.
change(w2n tab<=w2n b)in Begin;rewrite K11,K10 by(intros E;subst x;rewrite Yxq in X by lia;lia);reflexivity. }
assert(K11r:YaB s11 hk ak).
{ split;[exact Bak|split;[left;right;left;reflexivity|split;[change(8<=56);lia|exact Ck]]]. }
assert(S152:Yan s11 mv 152 tab).
{ split;[rewrite D11,D10;exact A152|];unfold Yj;rewrite K11.
- cbn[eval]in E152;rewrite L9,L8,La7 in E152;injection E152 as<-;exact W152.
- intros E;apply(f_equal w2n)in E;rewrite !Yxq in E by lia;lia. }
assert(S160:Yan s11 mv 160 tab_ak).
{ split;[rewrite D11;exact A160|];cbn[eval]in E160;rewrite L10,L9,L8,Lk7 in E160;injection E160 as<-;exact W160. }
destruct(YekZ s11 hk mv tab tab_ak H7 aa ak eq_refl eq_refl Gk eq_refl eq_refl eq_refl eq_refl
S152 S160 A11 K11r ltac:(apply(proj2(Yfk _ _));intros b l I;exact(Apart b l(or_intror I)))ltac:(intros b l Sg;pose proof(KEnd b l Sg);lia))as(Rows&Both&Unique&Floor).
split.
2:{ intros Rzero;pose proof(Er s5 eq_refl eq_refl eq_refl)as Er5;rewrite Rzero in Er5;injection Er5 as EqR.
destruct(IfCreate ltac:(congruence))as(AlKey&KeyLow&KeyEnd).
split.
{ unfold Yj;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yxq in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 104)%w(or_introl(conj eq_refl eq_refl)))by(unfold YB;rewrite W88,Yxq by lia;change(w2n YG)with 2701132496 in Fh;lia).
rewrite K8 by(apply Ne136;right;right;rewrite Yxq by lia;lia).
apply Code7;congruence. }
exists kv,hp5,H7,hk,[aa;ak].
split.
- unfold Yj;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yxq in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 32)%w(or_introl(conj eq_refl eq_refl)))by(unfold YB;rewrite W88,Yxq by lia;change(w2n YG)with 2701132496 in Fh;lia).
exact Mw8.
- split;[exact H11|split;[exact AlKey|split;[lia|split;[lia|split;[lia|split;[lia|split]]]]]].
+split;[exact Fitk|intros x Q;exists hp5,(w2n H7-w2n hp5);split;[auto|]].
exact(YYp hp5 H7 kv 20 Al5 Ah7 ltac:(lia)ltac:(lia)x Q).
+split;[exact Rows|intros q[<-|[<-|[]]];split;[exact A11| |exact K11r|]].
*intros b len Seg.
assert(Away:YV tab_ak(w2n H7-w2n tab_ak)b len).
{ apply(proj2(Yfk owns aa)Apart tab_ak _ b len(or_intror(conj eq_refl eq_refl))Seg). }
unfold YV in*;lia.
*intros b len Seg;pose proof(KEnd b len Seg);unfold YV;lia. }
exists hk,[aa;ak];split;[exact H11|split;[exact At9|split;[exact Hi9|split;[exact Hm|split;[exact Mt|split;[lia|]]]]]].
exact(conj Rows(conj Both(conj Unique Floor))). }
split;[exact P11|].
intros x A Z Lookup;rewrite K11,K10 by(intros E;subst x;rewrite Yxq in Z by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)x(or_introl(conj eq_refl eq_refl)))by(unfold YB;rewrite W88;change(w2n YG)with 2701132496 in A;lia).
rewrite(K8 x(Ne136 x ltac:(left;lia))),(W7 x A Z Lookup),Mem6;reflexivity.
Qed.
 
Theorem warming_from_framed_msg_tablesL {F}(a:state 64 F)mv bo arr pl rows n bs cells site(watch:word 64->Prop):
(forall x,watch x ->w2n YG<=w2n x/\w2n x+8<=w2n mv) ->mapped a ->Yo a mv ->w2n mv<=w2n Yz ->YkJ bo arr pl rows n bs cells a ->(exists c,cells c) ->
(forall c x,cells c ->catalog_read_word a mv bs pl rows n bo arr c x ->w2n YG<=w2n x) ->
(exists st pad,Yb5 a st pad YG) ->
(exists kv,FLOOKUP(locals a)(strlit "sender")=Some(ValWord kv) /\88<=w2n kv/\w2n kv+20<=w2n mv) ->
(exists akv nk,FLOOKUP(locals a)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk) /\
w2n nk<9223372036854775808/\88<=w2n akv/\w2n akv+52*w2n nk<=w2n mv) ->
(forall sn s1 tab,reached YjI a YtD sn ->child_run YtD sn YKI s1 ->Yo sn tab ->
(exists base,FLOOKUP(globals s1)YDA=Some(ValWord base) /\w2n lo<=w2n base/\w2n base+360<=w2n tab) /\
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall x,YB lo(w2n tab-w2n lo)x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->exists kv,eval s address_key=Some(ValWord kv) /\w2n lo<=w2n kv/\w2n kv+20<=w2n tab) /\
(exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s1)(strlit "tx") ->memaddrs u=memaddrs s1 ->
(forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s1 x) ->eval u(YKF 152)=Some(ValWord r)) /\
(r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab))) ->
(forall u,reached YjI a YOB u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->YelF a mv bo arr pl rows n bs cells u(clock site) /\forall x,watch x ->YelG u(clock site)x) ->caller_path Ym6 YcP site YjI a ->(exists first,(YbW site mv 152/\YbW site mv 160) /\Ya site(strlit "m")mv/\YMk site mv mv first/\
(forall valid,(forall sn s1 tab,reached YjI a YtD sn ->child_run YtD sn YKI s1 ->Yo sn tab ->YelQ s1 mv valid) ->YelR site mv valid) /\YelS a site mv/\YelT a site mv) /\frozen bo arr pl rows n bs cells a mv site/\forall x,watch x ->memory site x=memory a x.
Proof.
intros Bounds Ma Ha Lh Ia Cells Sp(st&pad&Lay)(kv&Lsa&Ks1&Ks2)(akv&nk&Laka&Lnka&Nb&A88&Aend)Keys GA R.
pose proof(Yekn a mv bo arr pl rows n bs cells Ha Lh Ia Cells Sp)as G80.
assert(Pa:frozen bo arr pl rows n bs cells a mv a).
{ apply YIa;split;[exact Ma|split;[reflexivity|split;[exists mv;split;[exact Ha|split;[lia|exact Lh]]|split]]];intros;reflexivity. }
assert(Q0:reached YjI a(DecCall(strlit "m")One(strlit "msg_new")[]YZV)a)by(rewrite<-msg_node_shape;apply reached_root).
rewrite msg_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
assert(Qm:reached YjI a YZV(set_var(strlit "m")v(set_locals(locals a)mid)))by(eapply reached_child;[exact Q0|eapply continuation_run;[eassumption|exact Ev|first[eassumption|reflexivity]..]]).
assert(Af:Yefg(strlit "msg_new")=true)by(vm_compute;reflexivity).
destruct(Yeg2 a mid _ _ _ _ _ _ mv Af Ma Enter Ev Ha Lh)as(Grow&Low&Keys0).
assert(Fn:FLOOKUP Yh(strlit "msg_new")=Some([],(Yi guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Look&_).
pose proof Ev as Ev';rewrite(Yaj _ _ _ _ _ _ _ _ _(proj1 Ma)Fn Look)in Ev'.
destruct(msg_new_heap(set_locals ls(dec_clock a))mid v mv(proj1 Ma)Ha Ev')as(Hmid& ->).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dmid&_&Bmid&_).
pose proof(YQ _ _ _ _ Ev(Ma:mapped(set_locals _(dec_clock a))))as Mmid.
assert(Ttab:w2n mv+176<=w2n(Yab mv(n2w 176))).
{ pose proof(YelM mv(n2w 176)ltac:(change(w2n(n2w 176:word 64))with 176;change(w2n Yz)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))as Hg.
change(w2n(n2w 176:word 64))with 176 in Hg;exact Hg. }
set(tab:=Yab mv(n2w 176))in*.
pose proof(YDW bo arr pl rows n bs cells a mv a Ma eq_refl Pa)as Ca.
assert(Pmid:frozen bo arr pl rows n bs cells a mv mid).
{ apply YIa;apply(Yeg0 bo arr pl rows n bs cells a mv Ia Ha a mid mv Ca Ha Mmid ltac:(rewrite Bmid;reflexivity)Grow Low Keys0). }
set(sm:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)mid))in*.
assert(Msm:mapped sm)by exact Mmid.
assert(Bsm:be sm=be a)by(unfold sm;cbn[set_var set_locals be];exact Bmid).
assert(Psm:frozen bo arr pl rows n bs cells a mv sm)by(apply(frozen_frame bo arr pl rows n bs cells a mv mid);[reflexivity|exact Pmid]).
assert(Lmm:FLOOKUP(locals sm)(strlit "m")=Some(ValWord mv))by(unfold sm;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
rewrite msg_cont_shape in Path,Qm.
destruct(YelO YelN YtD YjI a sm site mv Path Qm Msm Lmm
ltac:(intros o e In;pose proof msg_store_offsets as O;rewrite List.forallb_forall in O;specialize(O _ In);cbn[fst]in O;apply N.ltb_lt in O;change(w2n Yz)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))as(sn&Psn&Qsn&Ksn&Lsn&Gsn&Dsn&Bsn&Csn).
assert(Msn:mapped sn)by(split;[rewrite Csn;exact(proj1 Msm)|rewrite Dsn;exact(proj2 Msm)]).
assert(Bsn':be sn=be a)by(rewrite Bsn;exact Bsm).
assert(Pfsn:frozen bo arr pl rows n bs cells a mv sn).
{ pose proof(YDW bo arr pl rows n bs cells a mv sm Msm Bsm Psm)as Cq.
apply YIa;apply(Yeg1 bo arr pl rows n bs cells a mv Ia Ha sm sn Cq Msn Bsn' Gsn Ksn). }
assert(Hsn:Yo sn tab)by(unfold Yo;rewrite Gsn;exact Hmid).
pose proof(YDW bo arr pl rows n bs cells a mv sn Msn Bsn' Pfsn)as(_&_& (q&Q&Ql&Qh) &_).
unfold Yo in Q,Hsn;rewrite Hsn in Q;injection Q as<-.
destruct(YelP a sn mv bo arr pl rows n bs cells site Ha Ia Msn Bsn' Pfsn
ltac:(intros hp Hp;unfold Yo in Hp;rewrite Hsn in Hp;injection Hp as<-;exact(Ylx _ _))ltac:(intros hp Hp;unfold Yo in Hp;rewrite Hsn in Hp;injection Hp as<-;change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia)Psn)as(s1&tab' &stop&P1&Cr1&La1&Created&Tab1&Pf1&M1&B1&Lc1&Low1).
unfold Yo in Tab1;rewrite Hsn in Tab1;injection Tab1 as<-.
destruct(Keys sn s1 tab Qsn Cr1 Hsn)as(KP&KA& (r&Er&Rr)).
assert(La_s1:forall y,y<>strlit "aa" ->y<>strlit "m" ->FLOOKUP(locals s1)y=FLOOKUP(locals a)y).
{ intros y Na Nm;rewrite Lc1 by exact Na;rewrite Lsn;unfold sm;rewrite YgA by(intros E;exact(Nm(eq_sym E)));reflexivity. }
assert(KS:exists kv',FLOOKUP(locals s1)(strlit "sender")=Some(ValWord kv') /\w2n lo<=w2n kv' /\w2n kv'+20<=w2n tab)by(exists kv;split;[rewrite La_s1 by discriminate;exact Lsa|split;[change(w2n lo)with 88;exact Ks1|lia]]).
assert(Lak:FLOOKUP(locals s1)(strlit "al_keys")=Some(ValWord akv))by(rewrite La_s1 by discriminate;exact Laka).
assert(Lnk:FLOOKUP(locals s1)(strlit "nkeys")=Some(ValWord nk))by(rewrite La_s1 by discriminate;exact Lnka).
assert(Q1:reached YjI a YKI s1)by exact(reached_child _ _ _ _ _ _ Qsn Cr1).
assert(Lm1:FLOOKUP(locals s1)(strlit "m")=Some(ValWord mv))by(rewrite Lc1 by discriminate;rewrite Lsn;exact Lmm).
apply(level2_walkL a mv bo arr pl rows n bs cells s1 tab stop site YjI a Ma Ha Lh Ia Cells Sp La1 Created ltac:(lia)
(Ylx _ _)M1 B1 Pf1 KS KP KA);[|exact Q1|exact P1].
intros s3 T3 CmA3 M3 B3 P3 Lc3 Mc3 Ad3 Q3 R3.
apply(level3_table_keysL a mv bo arr pl rows n bs cells s3 tab site YjI a Ma Ha Lh Ia Cells Sp ltac:(lia)T3 CmA3 M3 B3 P3);[| |exact Q3|exact R3].
- exists akv,nk;split;[rewrite Lc3 by discriminate;exact Lak|split;[rewrite Lc3 by discriminate;exact Lnk|split;[exact Nb|split;[exact A88|lia]]]].
- intros s5 tab_ak CmA5 CmK5 Tk5 Ti5 Gk Atk Hp5 M5 B5 P5 Lk5 Lc5 Mc5 Ad5 Q5 R5.
assert(La5:FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab))by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact La1).
assert(Lm5:FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv))by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact Lm1).
assert(Origin:forall u,reached YMA s5 YOB u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YelF a mv bo arr pl rows n bs cells u(clock site) /\forall x,watch x ->YelG u(clock site)x).
{ intros u Rcre Mem Send;apply(GA u(Yn _ _ _ _ _ _ Q5 Rcre)).
- rewrite Send,Lc5 by discriminate;rewrite Lc3 by discriminate;apply La_s1;discriminate.
- intros x X1 X2;rewrite Mem,(Mc5 x X1 ltac:(lia)),(Mc3 x ltac:(unfold YB;change(w2n lo)with 88;lia)),
(Low1 x ltac:(lia)),(Ksn x ltac:(lia));exact(Low x X2). }
enough(Result:(YOi s5(n2w 88)tab_ak 52 56 ->(YbW site mv 152/\YbW site mv 160) /\Ya site(strlit "m")mv/\(YMk site mv mv tab/\(eval s5(YKF 152)=Some(ValWord(n2w 0)) ->YelK site mv mv)) /\(forall field,(field<=24 \/field=40 \/field=48) ->Yj site mv field=Yj s5 mv field) /\(forall recipient,eval s5(YKF 152)=Some(ValWord recipient) ->recipient<>n2w 0 ->Yj site mv 32=panSem.Word recipient)) /\frozen bo arr pl rows n bs cells a mv site/\forall x,w2n YG<=w2n x ->w2n x+8<=w2n mv ->
(forall u,reached YMA s5 YOB u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YelG u(clock site)x) ->memory site x=memory s5 x).
{ destruct Result as(Tables&Fr&Kept);destruct(Tables Tk5)as(Links&Bind& (Pair&CreatedKey) &Field&Dest).
assert(Header:YelS a site mv).
{ intros field value Size Init;rewrite(Field field Size);unfold Yj.
assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply Yxq;pose proof(w2n_lt tab);lia).
change(w2n YG)with 2701132496 in G80.
rewrite(Mc5(mv+n2w field)%w ltac:(lia)ltac:(lia)),(Mc3(mv+n2w field)%w ltac:(unfold YB;change(w2n lo)with 88;lia));exact(Init sn s1 tab Qsn Cr1 Hsn). }
assert(Older:YelT a site mv).
{ intros x Floor Below Lookup;rewrite(Kept x Floor Below).
- change(w2n YG)with 2701132496 in Floor.
rewrite(Mc5 x ltac:(lia)ltac:(lia)),(Mc3 x ltac:(unfold YB;change(w2n lo)with 88;lia)),
(Low1 x ltac:(lia)),(Ksn x ltac:(lia));exact(Low x Below).
- intros u AtU Mem Send;apply(Lookup u(Yn _ _ _ _ _ _ Q5 AtU)).
+rewrite Send,Lc5 by discriminate;rewrite Lc3 by discriminate;apply La_s1;discriminate.
+intros y Y1 Y2;rewrite Mem,(Mc5 y Y1 ltac:(lia)),(Mc3 y ltac:(unfold YB;change(w2n lo)with 88;lia)),
(Low1 y ltac:(lia)),(Ksn y ltac:(lia));exact(Low y Y2). }
split;[|split;[exact Fr|]].
- exists tab;split;[exact Links|split;[exact Bind|split;[exact Pair|split;[|exact(conj Header Older)]]]];intros valid Seed.
destruct(Seed sn s1 tab Qsn Cr1 Hsn)as(key&Target&Read&Safe);exists key;split.
2:{ split;[|exact Safe].
assert(Read5:eval s5(YKF 152)=Some(ValWord key)).
{ pose proof(Er s1 eq_refl eq_refl(fun x _ _=>eq_refl))as E1.
rewrite Read in E1;injection E1 as<-.
apply Er;[rewrite Lc5,Lc3 by discriminate;reflexivity|rewrite Ad5;exact Ad3|].
intros x Lo Hi;rewrite(Mc5 x Lo ltac:(lia));apply Mc3;unfold YB;change(w2n lo)with 88;lia. }
split;[exact(Dest key Read5)|intros ->;exact(CreatedKey Read5)]. }
rewrite(Field 24 ltac:(lia));unfold Yj in*.
assert(Off:w2n(mv+n2w 24)%w=w2n mv+24)by(apply Yxq;pose proof(w2n_lt tab);lia).
change(w2n YG)with 2701132496 in G80.
rewrite(Mc5(mv+n2w 24)%w ltac:(lia)ltac:(lia)),(Mc3(mv+n2w 24)%w ltac:(unfold YB;change(w2n lo)with 88;lia));exact Target.
- intros x W;destruct(Bounds x W)as(Floor&Below).
exact(Older x Floor Below(fun u AtU Send Keep=>proj2(GA u AtU Send Keep)x W)). }
apply(level4_reached_tablesL a mv bo arr pl rows n bs cells s5 tab tab_ak site mv Ha Lh Ia Cells Sp ltac:(lia)(Ylx _ _)Atk Ti5 Gk CmA5 CmK5 Hp5
M5 B5 P5 La5 Lk5 Lm5 ltac:(lia)Ttab);[|intros u Rcre Mem Send;exact(proj1(Origin u Rcre Mem Send))| |exact R5].
+exists r;split;[|exact Rr].
intros u Tu Du Mu;apply Er.
*rewrite Tu;rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;reflexivity.
*rewrite Du,Ad5;exact Ad3.
*intros x X1 X2;rewrite Mu,(Mc5 x X1 ltac:(lia));apply Mc3;unfold YB;change(w2n lo)with 88;lia.
+destruct Lay as(Ks&Kp&Rest).
pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs&_) & (Cp&_) &_).
pose proof msg_sponge_keys as Km;cbn[map forallb]in Km;repeat rewrite Bool.andb_true_iff in Km.
destruct Km as(Bs&Bp&_).
destruct(Yal _ _ Cs YjI a YMA s5(proj1 Ma)Bs Q5)as(_&Gs).
destruct(Yal _ _ Cp YjI a YMA s5(proj1 Ma)Bp Q5)as(_&Gp).
exists st,pad;split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.
End QbKI.
Module QbKJ.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QiG.
Definition Yfqo(bs tx:word 64)(old fresh:list table_instance)index b len:=
(b=bs/\len=80) \/(b=tx/\len=72) \/exists r,(r=index \/List.In r(old++fresh)) /\YZ r b len.
Theorem Yfqp {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes(extra ending:word 64 -> (word 64->N->Prop) -> (word 64->Prop) ->YAx ->Prop):YT1 s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
(forall hp parts records zones old fresh index,Yo s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->YaB s hp index ->Yud parts records zones index ->Yaw(YMr bs tx(old++fresh))index ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->YcM s hp dir parts records zones ->YRK parts records zones bs tx buf cell ->List.Forall2(YaR s tx)tx_rows fresh ->Yc1 s hp(Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
(forall r,List.In r(old++fresh) ->Yud parts records zones r) ->extra hp parts records zones ->exists top more rs zs,w2n hp<=w2n top/\ Ypc hp parts records zones more rs zs/\
YcM t top dir more rs zs/\
(forall base len a,Yfqo bs tx old fresh index base len ->YB base len a ->memory t a=memory s a) /\
ending top more rs zs) ->YT1 t bs pl rows n bo arr tx log buf cell dir floor packet bytes ending.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads&IX)Dom Byte Global Advance.
destruct(Advance hp parts records zones old fresh index H Name Ready Safe Apart B Dir Regions T Group Sep Reads)as(top&more&rs&zs&Grow&Step&End&Keep&Next).
assert(Below:forall b len,Ycx parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q&cap&Known&Lower&Upper) &_);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,Ycx parts records zones b len ->Ycx more rs zs b len).
{ intros b len R;exact(YXC hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
assert(Move:forall r,YaB s hp r ->(r=index \/List.In r(old++fresh)) ->YaB t top r).
{ intros r(Base&W&Wide&Live)S;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len a(or_intror(or_intror(ex_intro _ r(conj S Seg))))Inside). }
pose proof Regions as(Bs&Tx&Cell&Buf&Key).
pose proof(Below _ _ Bs)as BsEnd;pose proof(Below _ _ Tx)as TxEnd.
exists top,more,rs,zs,old,fresh,index;split;[exact(proj1 End)|split;[exact End|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep bs 80 a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*eapply YkI;[exact Group|exact Grow|exact Dom|exact Byte|].
intros r b len a I Seg;exact(Keep b len a(or_intror(or_intror(ex_intro _ r(conj(or_intror I)Seg))))).
*split.
-- intros r I Case;apply(Move r);[apply(Strong r I)|now right].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply(Keep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YB;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
-- split;[intros r I b len Seg;apply Protect;exact(Sep r I b len Seg)|].
split;[now rewrite Global|split;[exact Width|split;[exact Start|split;[exact(Move index Ready(or_introl eq_refl))|split;[exact Apart|split;[exact Scratch|]]]]]].
split;[intros b len Seg;apply Protect;exact(Safe b len Seg)|].
split;[exact(YeBl hp dir _ _ _ _ _ _ floor Floor Bound Step)|split;[lia|]].
exact(conj(conj(Protect _ _ Bs)(conj(Protect _ _ Tx)(conj(Protect _ _ Cell)(conj(Protect _ _ Buf)(Protect _ _ Key)))))(conj Next IX)).
Qed.
End QbKJ.
Module QbKK.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QDs Q5t Qb3 QdB.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QSn Qn0.
Theorem Yfqq {F}(s t:state 64 F)bs tx msg fence first dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->Yj s msg 152=Word dst ->
(forall h target,Yo s h ->Ybd s h target ->Yx target=dst ->YaB s h target) ->Yb6 20 owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Strong(Fit&Query)ArgD Key Val Run.
set(spec:=Build_record_table 152 20 24 4).
assert(Member:List.In spec message_access_rows)by(left;reflexivity).
destruct(Ybn s msg _ _ spec Warm Member)as(pre&target&post&WarmEq& ((_&Dptr) &Dw&_)).
change(Yj s msg 152=Word(Yx target))in Dptr;change(Yau target=20)in Dw.
rewrite Slot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(Strong hp target Ptr(proj1(proj1 Gr target ltac:(apply in_elt))) (eq_sym Di))as Ready0.
assert(Q:forall x,Ycz key(Yau target)x ->exists b len,Ym0 owns(front++post)b len/\YB b len x).
{ rewrite Dw;intros x W;destruct(Query x W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(YeIa s t hp owns front target post key value ret M ltac:(congruence)Key Val ND Bounds Q ltac:(congruence)Ptr A Max Ready0 Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YB9 s t ret M Run)as Gl.
exists top,old,fresh,(pre++YdD target arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(YUA t msg _ pre target post arrays);rewrite<-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YB;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*replace((old++fresh)++(pre++YdD target arrays::post))with(front++YdD target arrays::post)by(unfold front;repeat rewrite<-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End QbKK.
Module QbKL.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QawE Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QG8 Qj7 Qn0 Qep Qez QDs QSn Qb3j.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QZX QeJ Qb3k QtL QdB Qep Qb3j QQr QfG Qb36 QbKJ QiG.
Theorem Yfqr {F}(s t:state 64 F)hp dir parts records zones msg warm dst key value ret owns:YcM s hp dir parts records zones ->aligned 3 hp ->w2n hp<=w2n Yz ->List.Forall2(YaR s msg)message_access_rows warm ->Yc1 s hp owns warm ->List.NoDup(map Yx warm) ->YAN s hp parts records zones msg ->owns msg 176 ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Yj s msg 152=Word dst ->
(forall row,List.In row warm ->Yx row=dst ->YaB s hp row) ->Yb6 20 owns key ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->exists top later,let more:=Ywc parts hp top in
w2n hp<=w2n top/\Ypc hp parts records zones more records zones/\YcM t top dir more records zones/\
YAN t top more records zones msg/\List.Forall2(YaR t msg)message_access_rows later/\
Yc1 t top owns later/\forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros Dir A Max Bind Gr Unique Heat Msg Bounds Slot Strong(Fit&Query)M T K V Run.
pose proof(Yeb7 s hp parts records zones msg Heat warm Bind(fun r I=>proj1(proj1 Gr r I)))as Sep.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_&S) &Bytes&_);change(Yj s msg 152=Word(Yx item))in S;change(Yau item=20)in Bytes;rewrite Slot in S;injection S as Addr.
assert(Ne:forall r,List.In r rest ->Yx item<>Yx r).
{ cbn[map]in Unique;apply List.NoDup_cons_iff in Unique as[NoDup RestUnique];intros r I E;apply NoDup;rewrite E;apply in_map;exact I. }
assert(Q:forall x,Ycz key(Yau item)x ->exists b len,Ym0 owns rest b len/\YB b len x).
{ rewrite Bytes;intros x W;destruct(Query x W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(Yer5 s t hp owns item rest key value dir parts records zones ret M ltac:(congruence)K V Q ltac:(congruence)Ne Bounds Dir A Max(Strong item(or_introl eq_refl)(eq_sym Addr))Gr Sep Run)as(top&arrays&Ptr&Al&Span&Final&Growth&New&Group&SepNew&ReadCells&Keep).
assert(WordFrame:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(B:List.Forall2(YaR t msg)message_access_rows(YdD item arrays::rest)).
{ apply(YUA t msg _[]item rest arrays).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Bounds _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>WordFrame msg 176 a Msg))|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
exists top,(YdD item arrays::rest);cbv zeta.
split;[lia|split;[exact Growth|split;[exact Final|split;[|exact(conj B(conj Group WordFrame))]]]].
split;[exact(YXC hp _ _ _ _ _ _ _ _(proj1 Heat) (proj2(proj2(Bounds _ _ Msg)))Growth)|].
exists(YdD item arrays::rest);split;[exact B|intros r I;exact(conj(proj1(proj1 Group r I))(SepNew r I))].
Qed.
End QbKL.
Module QbKM.
Import list.
Import pan_commonProps.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QawE Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QG8 Qj7 Qn0 Qep Qez QDs QSn Qb3j.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QZX QeJ Qb3k QtL QdB Qep Qb3j QQr QfG Qb36 QbKJ QiG Qbh QaP.
Definition Yfqs(owns:word 64->N->Prop)msg old fresh index b n:=owns b n \/(b=msg/\n=176) \/YZ index b n \/exists r,List.In r(old++fresh) /\YZ r b n.
Theorem Yfqt {F}(s:state 64 F)hp bs tx msg fence first old fresh index owns:Y7 s bs tx msg fence first owns ->Yo s hp ->owns fence(w2n first-w2n fence) ->YbA s msg ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->YaB s hp index ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->
(forall r,List.In r(old++fresh) ->Ybd s hp r) ->let extended:=Yfqs owns msg old fresh index in(forall b n,extended b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\
exists warm,List.Forall2(YaR s msg)message_access_rows warm/\
List.NoDup(map Yx warm) /\Yc1 s hp extended warm.
Proof.
intros(h&os&fs&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Hp Fence IX Name Ready B T Checked extended.
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yhx s hp hp bs _ _ _ B Block);intros r I;
[apply Checked;apply in_or_app;auto|apply(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yhx s hp hp tx _ _ _ T Tx);intros r I;
[apply Checked;apply in_or_app;auto|apply(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs;rewrite map_app in ND.
pose proof(Bounds _ _ Fence)as(F0&F1&F2).
split.
- intros b len[O|[(-> & ->)|[Ix|(q&Q&Seg)]]].
+exact(Bounds b len O).
+lia.
+destruct Ready as(Base&Width&Wide&Live);exact(Yhi _ _ _ _ _ _ Live Base Wide b len Ix).
+destruct(Checked q Q)as(Base&Width&Wide&Live);exact(Ycw _ _ _ _ _ _ Live Base Wide b len Seg).
- exists warm;split;[exact Warm|split;[exact(NoDup_app_remove_l _ _ ND)|]].
assert(Inside:forall q,List.In q warm ->List.In q((old++fresh)++warm))by(intros;apply in_or_app;auto).
split;[|intros r q I J Ne;exact(proj2 Gr r q(Inside r I)(Inside q J)Ne)].
intros r I;destruct(proj1 Gr r(Inside r I))as(Rdy&Away).
split;[exact Rdy|intros b len p bytes[O|[(-> & ->)|[Ix|(q&Q&Seg)]]]Part].
+exact(Away b len p bytes O Part).
+pose proof(Away fence(w2n first-w2n fence)p bytes Fence Part);unfold YV in*;lia.
+exact(proj2(IX hp index Hp Name Ready b len Ix)warm r p bytes Warm I Rdy Part).
+assert(Ne:Yx r<>Yx q).
{ intro E;apply(NoDup_app_disj(map Yx(old++fresh))(map Yx warm)ND(Yx q));
[apply in_map;exact Q|rewrite<-E;apply in_map;exact I]. }
apply(proj2 Gr r q(Inside r I)(in_or_app _ _ _(or_introl Q))Ne b len p bytes Seg Part).
Qed.
End QbKM.
Module QbKN.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QarU Qas Qf6 QdB Qma QkH Qa3 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qad Qae QT QN.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QawB QawC QaI QBf QWL Qw5 Qb3 Qb4K Qcp Qme Qo0.
 
Theorem Yfqu {F}(s t:state 64 F)hp owns pre dst post key value rv:mapped s ->Ya s(strlit "t")(Yx dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->List.NoDup(map Yx(pre++dst::post)) ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->YoU(Yx dst)hp(array_keys(table_arrays_at dst))(array_nodes(table_arrays_at dst))(array_order(table_arrays_at dst))
(YcX(table_arrays_at dst))(table_stride dst)key(Yau dst) ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YaP s hp dst ->Yc1 s hp owns(pre++dst::post) ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->exists top arrays,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
(YdD dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
YaP t top(YdD dst arrays) /\Yc1 t top owns(pre++YdD dst arrays::post) /\
forall b len x,Ym0 owns(pre++post)b len ->YB b len x ->memory t x=memory s x.
Proof.
intros M T K V ND Bounds Rq H Al Max Row G Run.
assert(Ne:forall q,List.In q(pre++post) ->Yx dst<>Yx q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yx pre)(map Yx post)(Yx dst)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YA2 s hp owns _(dst::pre++post)
(fun r=>proj2(middle_members pre post dst r))G)as Group.
destruct(YetV s t hp owns dst(pre++post)key value rv Row Group Ne Bounds Rq H Al Max M T K V Run)as(top&arrays&P&A&Span&Origin&New&Rows&Frame).
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame)))))).
exact(YA2 t top owns _ _(fun r=>proj1(middle_members pre post(YdD dst arrays)r))Rows).
Qed.
End QbKN.
Module QbKO.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QawE Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QG8 Qj7 Qn0 Qep Qez QDs QSn Qb3j.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QZX QeJ Qb3k QtL QdB Qep Qb3j QQr QfG Qb36 QbKJ QiG.
Import words alignment.
Import QawA Qf6 Qas Qa3 Qaq Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag QQ QG QN QT QJ Qaf QU Qae Qad Qab Qaa Q2N QWL QaI QawB Qb3 QA6 Qb4I Qb2v Qcp.
Import Parameters.
Import Qas QaI Ql7 Qa3 Qatq Qh3 Qcj Qbh Qb3 QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP QFF Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qb2v Qb4J Qb4K Qcp Qme Qo0.
 
Theorem Yfqv {F}(s t:state 64 F)hp dir parts records zones msg warm dst key value ret owns:YcM s hp dir parts records zones ->aligned 3 hp ->w2n hp<=w2n Yz ->List.Forall2(YaR s msg)message_access_rows warm ->Yc1 s hp owns warm ->List.NoDup(map Yx warm) ->YAN s hp parts records zones msg ->owns msg 176 ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Yj s msg 152=Word dst ->
(forall row,List.In row warm ->Yx row=dst ->YaP s hp row/\
YoU(Yx row)hp(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row))(array_order(table_arrays_at row))
(YcX(table_arrays_at row))(table_stride row)key(Yau row)) ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->exists top later,let more:=Ywc parts hp top in
w2n hp<=w2n top/\Ypc hp parts records zones more records zones/\YcM t top dir more records zones/\
YAN t top more records zones msg/\List.Forall2(YaR t msg)message_access_rows later/\
Yc1 t top owns later/\(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
(forall b len a,Yen s hp dir parts records zones b len ->YB b len a ->memory t a=memory s a) /\
(exists item arrays rest,warm=item::rest/\later=YdD item arrays::rest/\Yx item=dst/\
(YdD item arrays=item \/w2n hp<=w2n(array_keys arrays))).
Proof.
intros Dir A Max Bind Gr Unique Heat Msg Bounds Slot Strong M T K V Run.
pose proof(Yeb7 s hp parts records zones msg Heat warm Bind(fun r I=>proj1(proj1 Gr r I)))as Sep.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_&S) &Bytes&_);change(Yj s msg 152=Word(Yx item))in S;change(Yau item=20)in Bytes;rewrite Slot in S;injection S as Addr.
assert(Ne:forall r,List.In r rest ->Yx item<>Yx r).
{ cbn[map]in Unique;apply List.NoDup_cons_iff in Unique as[NoDup RestUnique];intros r I E;apply NoDup;rewrite E;apply in_map;exact I. }
destruct(Strong item(or_introl eq_refl)(eq_sym Addr))as(TrI&Rq).
destruct(YetW s t hp owns item rest key value dir parts records zones ret M ltac:(congruence)K V Rq
Ne Bounds Dir A Max TrI Gr Sep Run)as(top&arrays&Ptr&Al&Span&Origin&Final&Growth&New&Group&SepNew&ReadCells&Keep).
assert(WordFrame:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(B:List.Forall2(YaR t msg)message_access_rows(YdD item arrays::rest)).
{ apply(YUA t msg _[]item rest arrays).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Bounds _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>WordFrame msg 176 a Msg))|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
exists top,(YdD item arrays::rest);cbv zeta.
split;[lia|split;[exact Growth|split;[exact Final|split;[|exact(conj B(conj Group(conj WordFrame(conj ReadCells(ex_intro _ item(ex_intro _ arrays(ex_intro _ rest(conj eq_refl(conj eq_refl(conj(eq_sym Addr)Origin))))))))))]]]].
split;[exact(YXC hp _ _ _ _ _ _ _ _(proj1 Heat) (proj2(proj2(Bounds _ _ Msg)))Growth)|].
exists(YdD item arrays::rest);split;[exact B|intros r I;exact(conj(proj1(proj1 Group r I))(SepNew r I))].
Qed.
End QbKO.
Module QbKP.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QDs Q5t Qb3 QdB.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QSn Qn0 QbKN Qb4K Qcp Qme Qo0.
 
Theorem Yfqw {F}(s t:state 64 F)bs tx msg fence first dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->Yj s msg 152=Word dst ->
(forall h target,Yo s h ->Ybd s h target ->Yx target=dst ->YaP s h target/\
YoU(Yx target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target))(array_order(table_arrays_at target))
(YcX(table_arrays_at target))(table_stride target)key(Yau target)) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
(exists hp top target arrays,Yo s hp/\Ybd s hp target/\Yo t top/\Yx target=dst/\
YaP t top(YdD target arrays) /\(YdD target arrays=target \/w2n hp<=w2n(array_keys arrays))).
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Strong ArgD Key Val Run.
set(spec:=Build_record_table 152 20 24 4).
assert(Member:List.In spec message_access_rows)by(left;reflexivity).
destruct(Ybn s msg _ _ spec Warm Member)as(pre&target&post&WarmEq& ((_&Dptr) &Dw&_)).
change(Yj s msg 152=Word(Yx target))in Dptr;change(Yau target=20)in Dw.
rewrite Slot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as RdT.
destruct(Strong hp target Ptr RdT(eq_sym Di))as(Row0&Rq).
destruct(Yfqu s t hp owns front target post key value ret M ltac:(congruence)Key Val ND Bounds Rq Ptr A Max Row0 Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|split;[exact W|exists hp,top,target,arrays;exact(conj Ptr(conj RdT(conj P(conj(eq_sym Di)(conj Ready Origin)))))]].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YB9 s t ret M Run)as Gl.
exists top,old,fresh,(pre++YdD target arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(YUA t msg _ pre target post arrays);rewrite<-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YB;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*replace((old++fresh)++(pre++YdD target arrays::post))with(front++YdD target arrays::post)by(unfold front;repeat rewrite<-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End QbKP.
Module Q63.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qcp QbQ QaU Qnm Q0h Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qae Qad QQ Qah Qac QJ QQW Q2A Qoy Qcp Qas Qaq Qnq QaB Qhv QY QU QZ Qlx QiN QjS QeQ QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
Import words.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq QhF Qap Qb9f Qb9 Qb5 QdE Qk3 QbJ5 QIw QiK.
Import asm.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import list.
Import alist.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QJ Qao QU QA1 Qad Qaw QaZ Qi6 QdI QbB Qj0 Qeq QtW Qd0 QcA QlJ.
Import Qcd QpB QfH QeA Qan QeU Qih QnV Qmg Qak QhK Qbe QES QLr Qbd QGZ QGc QAS QlP Qax Qbr QIS QN Qa6 Qbv QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI Qar QgH.
Import QNB QJa QNf SiteTracker QaC QHZ Qds QKw QKm QKU Qab QI4.
Import QEY Qac Qcm Qbs QaR Qb9 QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 Qag QBf QMO Qw5 QQ QaB QDo QNa QAu QHH QyJ QnQ QNo QGS QOu Qa9 QjS QGl QLu QFF QIf Qp2.
Import QMU QOo.
Import QO8 QLX QJ7 QIX QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH Qah QOY Ql5 Qo0 Qkt QaP QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QKR QsD QQy QCX QEX QDL QQE Qjq QzE QNH QOR QBg QxL QazQ QO9 Qas Qae Qd6 Qxm QzO Qsq QkZ QaD.
Import Qc0 Qaq QaI Qfh Ql7 Qbo Qbh Qbq QaH QbF QaA QY QZ QiK QeQ Qcp QiN Qb5 Qby Qap.
Import ffi.
Import QaA QbA Qb3 QbI QcX Qdr Qkg Qzj QY QT Qag QU Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QZ QcA QdU Qc4 Qdx QcG QaM Qh3 Qds Qcd QaH QaN QQ Qaw Q5h Qa9 Qeu Qab QaC QdB Qv6 QnD Qa0 QbJ QJ QbQ Qgh Qa4 Qaa QN Qdd Qfp Qc1 Qae Qam QiB Qrj Qb1o QFE QiY Qamr Qad Qjn Qb2v Qcp Qay QaI Qas Qac Qfh Qa3 Qiv QcQ Qo0 Qaq Qdy Ql7 QarY QiK QbKH QazR QYR QbKI Qd6 QeQ Qbh.
Import QIw QzI QSn QbP.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
 
Theorem Yfqx {F}(s t:state 64 F)child r hp a ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 168=Word(Yx r) ->Ya s(strlit "addr")a ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Yau r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->Yaw(fun b len=>b=a/\len=24)r ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
(forall cell,w2n Yz<=w2n cell ->memory t cell=memory s cell) /\
(forall key,List.In key[strlit "bs";strlit "ts";Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaD _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(Ydl s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab& -> &Etab&Ht).
destruct(Ydl s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)as(kw&_&Ek&Hk).
destruct(Ydl s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(panLang.Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)as(vw&_&_&Hv).
cbn[eval lookup_kvar]in Ek;unfold Ya in Ha;rewrite Ha in Ek;injection Ek as<-.
assert(Etr:tab=Yx r).
{ pose proof(YeeL s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in*.
assert(Me2:mapped e2)by exact M.
assert(Tr2:YaP e2 hp r)by exact(YhF s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:Yo e2 hp)by exact H.
pose proof(Yf7(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl u t _
ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_&Bz&_).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' &_&Bt' &_).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
split.
- intros cell Hc;rewrite Mt;exact(YLl e2 z hp r a vw v(proj1 Tr2)H2 Lim Me2 Ht Hk Hv Body cell Hc).
- intros key In;rewrite Gt;exact(YB9 e2 z v Me2 Body key In).
Qed.
 
Theorem Yfqy {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child key written second pa pb ret:let pair:=[auth_row written pa;auth_row second pb]in
mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yup s bs pl rows n bo arr tx log builder msg fence first child ->(exists v,Yj s child 168=Word v) ->Ya s(strlit "addr")key ->aligned 3 key ->
(forall hp r,Yo s hp ->Yj s msg 152=Word(Yx r) ->Ybd s hp r ->w2n key+24<=w2n hp/\Yaw(fun c k=>c=key/\k=24)r/\YdQ s hp(YsS Yml written)pair/\
(forall row,List.In row pair ->Yaw(YZ row)r)) ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists hp stop moved,Yo s hp/\Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
Yj s msg 152=Word(Yx moved) /\YaP t stop moved/\YdQ t stop(YsS Yml written)pair/\
(forall row,List.In row pair ->Yaw(YZ row)moved) /\
Yup t bs pl rows n bo arr tx log builder msg fence first child.
Proof.
intros pair M Fr Ev(G& (C1&C2) &L1&L2)(v&V168)Key Ak KeyFacts Run.
destruct G as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tr&W&Gr&ND&Bnd).
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yj s msg 152=Word(Yx a))in Sa;change(Yj s msg 160=Word(Yx b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Nab:Yx a<>Yx b).
{ rewrite map_app in ND;apply NoDup_app_remove_l in ND;cbn in ND;inversion ND as[|? ? Na _];intros E;apply Na;left;exact(eq_sym E). }
destruct(proj1 Gr a Ia)as(Ra&ApO).
pose proof(conj Ra(Yf8D s msg 152 hp a L1 Sa Ra))as TrA.
destruct(proj1 Gr b Ib)as(Rb&_).
pose proof(conj Rb(Yf8D s msg 160 hp b L2 Sb Rb))as TrB.
assert(Slot:Yj s child 168=Word(Yx a)).
{ unfold Ybg,Yaa in C1;unfold Yj in*;rewrite V168,Sa in C1;cbn in C1;subst v;exact V168. }
assert(Wb24:Yau a<=24)by(rewrite Wa;vm_compute;discriminate).
destruct(KeyFacts hp a H Sa Ra)as(Kh&ApK&Gp&PAp).
destruct(Yfqi s t child a hp key written second pa pb ret M Ev Slot Key TrA H Al Lim Wb24 Ak Kh ApK Gp PAp Run)as(stop&moved&Hs&Als&Sp&Ad&By&St&Tm&Gm&Pm&Xm&Keep&D&B).
destruct(Yfqx s t child a hp key ret M Ev Slot Key TrA H Al Lim Wb24 Ak Kh ApK Run)as(Hi&Gn).
assert(High:forall off,off=168 \/off=176 ->memory t(child+n2w off)%w=memory s(child+n2w off)%w).
{ intros off Off;apply Hi;pose proof(proj1 Fr)as Lw;change(w2n Yz<=w2n child)in Lw;pose proof(proj1(proj2 Fr))as Up;change(w2n child+280<=2965299200)in Up.
rewrite Yq by(destruct Off as[-> | ->];change(dimword 64)with 18446744073709551616;lia);lia. }
set(owns:=YS bs pl rows n bo arr tx log builder fence first)in*.
assert(KeepB:forall b0 len x,88<=w2n b0 ->24<=len ->w2n b0+len<=w2n hp ->(forall c k,YZ a c k ->YV b0 len c k) ->YB b0 len x ->memory t x=memory s x).
{ intros b0 len x L0 L24 Lh Sep C;apply(Keep b0 len x L0 L24 Lh);[|exact C].
intros b' n0 c k(-> & ->)Sg;exact(Sep c k Sg). }
destruct(YecD s t bs pl rows n bo arr tx log builder msg fence first hp old fresh[a;b][]a moved stop Lay Gr(fun q m Q=>match Q with end)Ia
Hs Als Sp(Gn _(or_introl eq_refl))(Gn _(or_intror(or_introl eq_refl)))D B KeepB Ad By St(proj1 Tm)Xm)as(RMt&_).
destruct(Bnd fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(F88&F24&Fh).
assert(MsgKeep:forall off,(off=152 \/off=160) ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Off;apply(KeepB fence(w2n first-w2n fence));[exact F88|exact F24|exact Fh| |].
- intros c k Sg;exact(ApO fence(w2n first-w2n fence)c k(or_intror(conj eq_refl eq_refl))Sg).
- unfold YB;rewrite Yq by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia. }
assert(TrBt:YaP t stop b).
{ apply(truncate_row_mono t hp stop b);[|exact(proj1 Sp)].
apply(Yeq s t hp b TrB D B).
intros c k x Sg Cx.
destruct(Ycw s hp _ _ _ _(proj2(proj2(proj2 Rb)))(proj1 Rb)(proj1(proj2(proj2 Rb)))c k Sg)as(C88&C24&Ch).
apply(KeepB c k x C88 C24 Ch);[|exact Cx].
intros c' k' Sa';exact(proj2 Gr a b Ia Ib Nab c k c' k' Sg Sa'). }
exists hp,stop,moved;split;[exact H|split;[exact Hs|split;[exact Als|split;[exact Sp|split;[rewrite Ad;exact Sa|split;[exact Tm|split;[exact Gm|split;[exact Pm|]]]]]]]].
split;[exact RMt|split].
- unfold Ybg,Yaa in*;rewrite(High 168),(High 176),(MsgKeep 152),(MsgKeep 160)by auto;exact(conj C1 C2).
- split.
+exists stop,moved;split;[unfold Yj;rewrite(MsgKeep 152)by auto;rewrite Ad;exact Sa|exact Tm].
+exists stop,b;split;[unfold Yj;rewrite(MsgKeep 160)by auto;exact Sb|exact TrBt].
Qed.
End Q63.
Module QbKQ.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Import QawE Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QG8 Qj7 Qn0 Qez QDs QSn Qb3 QZX QeJ Qb3k QtL QdB Qep Qb3j QQr QfG Qb36 QbKJ QiG QbKK QbKL QbKM.
Import words alignment.
Import QawA Qf6 Qas Qa3 Qaq Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag QQ QG QN QT QJ Qaf QU Qae Qad Qab Qaa Q2N QWL QaI QawB Qb3 QA6 Qb4I Qb2v Qcp.
Import Parameters.
Import Qas Ql7 Qa3 Qatq Qh3 Qbh QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP QFF Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qb2v Qb4J.
Import Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QDs Q5t Qb3 QdB QSn Qn0 QbKN Qb4K Qcp Qme Qo0 QbKO QbKP QL8 QjH Qj7.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
 
Theorem Yfqz {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first dst key value ret owns:YwY s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->YbA s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yj s msg 152=Word dst ->
(forall h target,Yo s h ->Ybd s h target ->Yx target=dst ->YaP s h target/\
YoU(Yx target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target))(array_order(table_arrays_at target))
(YcX(table_arrays_at target))(table_stride target)key(Yau target)) ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(YwY t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X/\YbA t msg) /\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
(exists hp top target arrays,Yo s hp/\Ybd s hp target/\Yo t top/\Yx target=dst/\
YaP t top(YdD target arrays) /\(YdD target arrays=target \/w2n hp<=w2n(array_keys arrays))).
Proof.
intros(RunTables&Catalog)Index Bo To Fence Slot Strong M T K V Run.
destruct(Yfqw s t bs tx msg fence first dst key value ret owns Bo To Fence M RunTables Slot Strong T K V Run)as(Final&Frame&Moved).
split;[|exact(conj Frame Moved)].
set(extra:=fun(top:word 64)parts records zones=>(Ycx parts records zones packet bytes/\YAN t top parts records zones msg) /\
(forall b len,Yen t top dir parts records zones b len ->X b len)).
assert(After:YT1 t bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun h ps rs zs=>extra h ps rs zs/\YbA t msg)).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YB9 s t ret M Run(Yag false)ltac:(cbn;tauto))as Global.
refine(Yfqp s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Catalog Dom Byte Global _).
intros hp parts records zones old fresh index Hp Name Ready Safe Apart Block Dir Regions Tx Group Sep((Packet&Heat) &Cov).
destruct(Yfqt s hp bs tx msg fence first old fresh index owns RunTables Hp Fence Index Name Ready Block Tx(fun r I=>proj1(proj1 Group r I)))as(Bounds&warm&Bind&Unique&Gr).
set(ext:=Yfqs owns msg old fresh index)in*.
destruct RunTables as(h&os&fs&ws&H&A&Max&_);unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
destruct(Yfqv s t hp dir parts records zones msg warm dst key value ret ext Dir A Max Bind Gr Unique Heat(or_intror(or_introl(conj eq_refl eq_refl)))Bounds Slot(fun row I=>Strong hp row Hp(proj1(proj1 Gr row I)))M T K V Run)as(top&later&Grow&Step&EndDir&Heated&BoundRows&NewGroup&Keep&ReadCells&ExD).
exists top,(Ywc parts hp top),records,zones;split;[exact Grow|split;[exact Step|split;[exact EndDir|split]]].
- intros b len a Fields C;apply(Keep b len a);[|exact C].
destruct Fields as[(-> & ->)|[(-> & ->)|(r& [->|I] &Piece)]].
+now left.
+now left.
+right;right;now left.
+right;right;right;exists r;auto.
- split;[split;[exact(conj(proj1(Yeb4 s t hp top dir parts records zones _ _ _ packet bytes Dir Packet Step EndDir))Heated)|]|].
{ intros b0 l0 Piece;apply Cov;exact(YvX s t hp top dir parts(Ywc parts hp top)records zones Dir(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece). }
refine(Yeoy t msg top index later _ _ BoundRows(fun r I=>proj1(proj1 NewGroup r I))_).
+now rewrite Global.
+destruct Ready as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg;apply(Keep b len a);right;right;now left.
+intros b len Ix;split;[exact(proj1(Index hp index Hp Name Ready b len Ix))|].
intros r p bytes0 I Seg;exact(proj2(proj1 NewGroup r I)b len p bytes0(or_intror(or_intror(or_introl Ix)))Seg). }
destruct After as(h&ps&rs&zs&old&fresh&index&H&D&B&Tx&Group&Rdy&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heated&IX) &Gap).
split;[split;[exact Final|]|exact IX].
exists h,ps,rs,zs,old,fresh,index;do 17(split;[assumption|]);exact(conj Heated Gap).
Qed.
End QbKQ.
Module QbKR.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QawE Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QG8 Qj7 Qn0 Qep Qez QDs QSn Qb3j.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QeJ Qb3k QtL Qb3l Qb3m QZa QnK QsV QDs Qjw Qac QaQ QU Qb7P QiQ Qcy.
Import SourceSemantics Parameters.
Import Qb3Q Qb7Q QTm QdD QbT Qcz Qan Qaj Qai QaV.
Theorem Yfr0 input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out block_lookup_tail s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yh6 s aw addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros owns D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
apply(Yf0V block_lookup_tail s s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret(path_mapped _ _ _ _ M Full)(reached_root _ _)Init Arg Slot Row);[|exact Run].
intros u v r W Inv E.
assert(K:FLOOKUP(globals u)YaH=Some(ValWord nib)).
{ rewrite(Yk5 input ctxt s0 k out u _ D Root(Yn _ _ _ _ _ _ At W)),
<-(Yk5 input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaO _ _ _ _ W)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(YeqR input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib r
D(Yn _ _ _ _ _ _ Full W)K L F I U P Inv E ltac:(lia)).
Qed.
End QbKR.
Module QbKS.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QHq Qcj QbP Qk4 Qig QCn Qb3K QeJ QaR QaA QaI Qar QbF QsG QsO QtL Qbh Qbq QauB Qxz QG Q1i QZ Qac Qab Qd6 Qn0 QfG Qag QRu.
Local Abbreviation allocation:=(YhH false).
Import Qb36 Ql7 Qb7G Qb37 Qasu.
Theorem Yfr1 {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->YbA t msg.
Proof.
intros owns M Base Root Low Before Hi Align KB Init Stable Run.
destruct(Yf0F initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Init Stable Run)as(Final&MsgWords&WarmWords).
destruct Init as((h&os&fs&ws&Ph&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&More) &hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest).
unfold Yo in Ph,H;rewrite H in Ph;injection Ph as<-.
set(none:=fun(_:word 64)(_:N)=>False).
assert(Away:Yaw(Yuu none buf)index)by(intros b k q n0[[]|B];apply Scratch;exact B).
assert(Range:forall b k,Yuu none buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp)by(intros b k[[]|(-> & ->)];unfold sourceBase in Low;lia).
destruct(YeDi initial s t hp index buf rv none M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Ptr&A&Span&New&Kept&Origin&_).
assert(R:forall r,List.In r ws ->Ybd s hp r)by(intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yep0 s t msg hp top index(YdD index arrays)ws Stable H ltac:(lia)Name Ready _ New eq_refl Origin Warm _ R _).
- rewrite(Yar _ _(proj1 fill_preserves_builder_index)(allocation,s)(YP _ _(proj1 M)_ _ Root)(proj2 fill_preserves_builder_index)_ _ Run);exact Name.
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(R r I)as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(YlA s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>WarmWords hp ws H Warm R r b k a I)).
Qed.
End QbKS.
Module QbKT.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QawE Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QG8 Qj7 Qn0 Qep Qez QDs QSn Qb3j.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QeJ Qb3k QtL Qb3l Qb3m QZa QnK QsV QDs Qjw Qac QaQ QU Qb7P QiQ Qcy.
Import SourceSemantics Parameters.
Import Qb3Q Qb7Q QTm QdD QbT Qcz Qan Qaj Qai QaV QfG Qb69 Qb7S Qb7P Qb3O QZa QiQ.
Theorem Yfr2 input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out block_lookup_tail s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yh6 s aw addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YbA t msg.
Proof.
intros owns D start Root At Nib lo L F I U P Init Stable Low Hi Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(Ypq block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- exact(YnT s t msg Eq Stable).
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(YrG s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
pose proof(Yf0X en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv Me Te(YnT s en msg Entry Stable)In Exec)as Se.
assert(SlotE:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(RowE:Yh6 en aw addr)by(change(Yh6(Yl en)aw addr);rewrite Entry;exact Row).
destruct(Yf0U en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf&_).
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaH=Some(ValWord nib)).
{ rewrite(Yk5 input ctxt s0 k out before _ D Root To),<-(Yk5 input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
exact(YnT last t msg Exit(Yeq9 input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(YrG fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)Low Hi(YnT fin before msg Next Se)RunW ltac:(lia))).
Qed.
End QbKT.
Module QbKU.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QawE Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QG8 Qj7 Qn0 Qep Qez QDs QSn Qb3j.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QeJ Qb3k QtL Qb3l Qb3m QZa QnK QsV QDs Qjw Qac QaQ QU Qb7P QiQ Qcy.
Import SourceSemantics Parameters.
Import Qb3Q Qb7Q QTm QdD QbT Qcz Qan Qaj Qai QaV QfG Qb69 Qb7S Qb7P Qb3O QZa QiQ Qb7T Qb7U Q1i.
Theorem Yfr3 input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out block_lookup_tail s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yh6 s aw addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YnH s t tx/\forall b len a,owns b len ->YB b len a ->lo<=w2n a ->memory t a=memory s a.
Proof.
intros owns D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(Ypq block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- split;[split|].
+exact(f_equal(fun z=>Yj z tx 16)Eq).
+intros q Sq off O;exact(f_equal(fun z=>Yj z q off)Eq).
+intros b len a Own Cell Lo;exact(f_equal(fun z=>memory z a)Eq).
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(YrG s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
destruct(Yf0Z en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv Me Te In Exec)as((Aw&Fields) &MarkW).
assert(SlotE:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(RowE:Yh6 en aw addr)by(change(Yh6(Yl en)aw addr);rewrite Entry;exact Row).
destruct(Yf0U en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf&_).
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaH=Some(ValWord nib)).
{ rewrite(Yk5 input ctxt s0 k out before _ D Root To),<-(Yk5 input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
destruct(Yf0Y input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(YrG fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)RunW ltac:(lia))as((Bw&Later) &WitW).
assert(Bf:Yj before tx 16=Yj fin tx 16)by(exact(f_equal(fun z=>Yj z tx 16)Next)).
split;[split|].
+change(Yj(Yl t)tx 16=Yj(Yl s)tx 16);rewrite Exit,<-Entry;exact(eq_trans Bw(eq_trans Bf Aw)).
+intros q Sq off O;change(Yj(Yl t)q off=Yj(Yl s)q off);rewrite Exit,<-Entry.
assert(Se:Yj en tx 16=Word q)by(change(Yj(Yl en)tx 16=Word q);rewrite Entry;exact Sq).
exact(eq_trans(Later q(eq_trans Bf(eq_trans Aw Se))off O)(eq_trans(f_equal(fun z=>Yj z q off)Next)(Fields q Se off O))).
+intros b len a Own Cell Lo;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(eq_trans(WitW b len a Own Cell Lo)(eq_trans(f_equal(fun z=>memory z a)Next)(MarkW b len a Own Cell))).
Qed.
End QbKU.
Module QbKV.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QHq QbP Qk4 Qig QCn Qb3K QeJ QaR QaA QaI Qar QbF QsG QsO QtL Qbh Qbq QauB Qxz QG Q1i QZ Qac Qab Qayz QaQ QaW Qb9 Qcj.
Theorem Yfr4 {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns rv:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(YhH false)s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->evaluate(YhH false,s)=(Some(panSem.Return rv),t) ->forall h r,Yo t h ->YaB t h r ->Yj t bs 72=Word(Yx r) ->exists hp,Yo s hp/\YaB s hp r/\Yj s bs 72=Word(Yx r).
Proof.
intros M Base Root Low Before Hi Align KB(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)Run.
destruct Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&_).
unfold Yo in Ph,H;rewrite H in Ph;injection Ph as<-.
set(prefix:=w2n arr+128-88).
set(pinned:=fun b k=>YMr bs tx(old++fresh)b k \/(b=n2w 88/\k=prefix)).
assert(IdxEnd:w2n(Yx index)+88<=w2n hp)by(exact(proj2(Yde s hp index _ _ Ready(or_introl(conj eq_refl eq_refl))))).
assert(Range:forall b k,Yuu pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(q&In&Seg)]]|(-> & ->)]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G q In))as(L&W&Wide&Live);exact(Ycw s hp _ _ _ _ Live L Wide b k Seg).
- unfold prefix;change(w2n(n2w 88:word 64))with 88;lia.
- unfold sourceBase in Low;lia. }
assert(Away:Yaw(Yuu pinned buf)index)by(intros b k q m[[A|(-> & ->)]|A]Seg;[exact(Apart _ _ _ _ A Seg)|left;unfold prefix;change(w2n(n2w 88:word 64))with 88;pose proof(Yde s hp index q m Ready Seg);lia|exact(Scratch _ _ _ _ A Seg)]).
destruct(YeDi initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&_&_&_&_&_&_&Words).
intros h r P R Slot.
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ _ YaF Bl Member)as(xs&q&ys&Eq&Bind&_).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(Strong q InQ(or_introl Q))as Rq;pose proof(proj2 Bind)as S;change(Yj s bs 72=Word(Yx q))in S.
assert(Cell:Yj t bs 72=Yj s bs 72).
{ unfold Yj;apply(Words(n2w 88)(w2n bs+80-88));[left;left;auto|unfold YB;change(w2n(n2w 88:word 64))with 88;rewrite Yq by(pose proof(w2n_lt hp);lia);unfold sourceBase in Low;lia|rewrite Yq by(pose proof(w2n_lt hp);lia);left;lia]. }
assert(Id:Yx r=Yx q)by congruence.
assert(Seg:YZ q(Yx q)88)by(left;auto).
assert(Pin:pinned(Yx q)88)by(left;right;right;exists q;auto).
destruct(Range _ _(or_introl Pin))as(_&_&End).
assert(Own:Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybq;cbn[Ypr Yp6];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Kp:forall off,List.In off[0;8;32;40;48;80] ->Yj t(Yx q)off=Yj s(Yx q)off).
{ intros off O;unfold Yj;apply(Words _ _ _ Pin);assert(off+8<=88)by(cbn in O;lia).
- unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- rewrite Yq by(pose proof(w2n_lt hp);lia);destruct(proj2(proj1 G q InQ)_ _ _ _ Own Seg);[right|left];lia. }
assert(D:YBW t(Yx q)=YBW s(Yx q))by(unfold YBW,YN9;repeat rewrite Kp by(cbn;tauto);reflexivity).
assert(E:r=q)by(rewrite<-(YqV t h r(YaQ t h r R)),Id,D;exact(YqV s hp q(YaQ s hp q Rq))).
subst r;exists hp;auto.
Qed.
End QbKV.
Module QbKW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb31 QeJ QZa Q1i QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qob QbT Qaz QxR QE3 Qew QdR QAR Qjw Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body:= (Yi guestFn_get_code).
Import QaH Qaap Qar QaA QaI Qbh Qas2 Qc6 Qgg Qb34 Qoy Qaq Qas QaW Qa9 QbA Qb9 Qae QY Qa3 QZ QaQ QU QbF Ql5 Qbq QbQ QaP.
Import lemmas.
Import Qb71 Qau5 Qq7 QwY Q4x QJR QWY Qau7 QgJ Qbs Qcm Qb3 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoy Ql7 Qip Qfp QsX Qau5.
Import SourceSemantics Parameters.
Import QaH Qad QdO Qag QA6 Qb72 Qb73 Qb75 Qb74 QpA QrI Qpr Qep.
Import Qb7A QauB Qb7H Qb7I Qxz QfG Qev Qasu QaP Qb7J QzZ Qar QZ Qcj Qdh Qb76 Qyc QbP Qb77 QjH QBG.
Local Abbreviation allocation:=(YhH false).
Theorem Yfr5 {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop)out:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=YgY s t X in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->X buf 64 ->(forall hp ix,Yo s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->forall b len,YZ ix b len ->X b len) ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCw X s dir out) ->YbA s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->YdP t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YCw Y t dir out) /\
exists top ix,Yo t top/\YaB t top ix/\(forall b len,YZ ix b len ->Y b len) /\FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx ix)).
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Run.
pose proof(Yf0G initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB(Yeg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)Stable Run)as Final.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat&origin&registry&R&Group&Accounts&Private) &IX).
destruct Accounts as(_&Addr&AC);destruct(YJ6 s hp dir _ _ AC)as(ks&ns&ord&half&AT).
set(keep:=Yezq s hp dir registry R ks ns ord half parts records zones).
pose proof(proj2 Group)as(_&_&_&_&_&Hp&Al&Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap&os&fs&ws&P&_&_&BL&TL&MF&Fst&Limit0&_).
assert(heap=hp)by(unfold Yo in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs&Tx&Cell&Buf&Key).
assert(Bounds:forall b n0,Yuu keep buf b n0 ->88<=w2n b/\24<=n0/\w2n b+n0<=w2n hp).
{ intros b n0[Phys|(-> & ->)];[exact(Yezr X origin s hp dir registry R ks ns ord half parts records zones out Group AT Dir b n0 Phys)|unfold sourceBase in Low;lia]. }
assert(Apart:Yaw(Yuu keep buf)ix).
{ intros b n0 c k[Phys|BufReg]Piece;[|exact(Scratch _ _ _ _ BufReg Piece)].
exact(Y4y X origin s hp dir registry R ks ns ord half parts records zones out c k Group AT Dir(Cov hp ix H Name Ready c k Piece)(SI c k Piece)b n0 Phys). }
destruct(YeDi initial s t hp ix buf rv keep M Base Root H Al ltac:(lia)Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Hit&A&Grow&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yar _ _(proj1 accounts_key_preserved)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run)).
split.
- refine(Yezu X Y origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr Ms AT(ex_intro _ top(conj Hit(conj A Grow)))_ Dom Byte Names Final(fun top T=>Yezx s t hp top X H T)).
intros b len a Phys Cell0;apply(Words b len a Phys Cell0).
pose proof(Y4y X origin s hp dir registry R ks ns ord half parts records zones out buf 64 Group AT Dir Xb Buf b len Phys)as Away.
unfold YB,YV in*;lia.
- exists top,(YdD ix arrays);refine(conj Hit(conj New(conj _ _)));[|rewrite(Yar _ _(proj1 fill_preserves_builder_index)(allocation,s)(proj1 Ms)(proj2 fill_preserves_builder_index)_ _ Run);exact Name].
exact(Yezy s t hp top X ix(YdD ix arrays)H Hit New eq_refl Origin(Cov hp ix H Name Ready)).
Qed.
End QbKW.
Module QbKX.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QHq Qcj QbP Qk4 Qig QCn Qb3K QeJ QaR QaA QaI Qar QbF QsG QsO QtL Qbh Qbq QauB Qxz QG Q1i QZ Qac Qab Qd6 Qn0 QfG Qag QRu.
Local Abbreviation allocation:=(YhH false).
Example allocation_record_names:
(forallb(Qag.entry_ok(strlit "bs")YNw)(functions guestAst)=true/\keeps_key(strlit "bs")YNw allocation=true) /\
(forallb(Qag.entry_ok(strlit "ts")YNw)(functions guestAst)=true/\keeps_key(strlit "ts")YNw allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qb7F QHb Qb5D.
Theorem Yfr6 {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->forall X,Yjy s bs tx msg owns X ->Yjy t bs tx msg owns X.
Proof.
intros owns M Base Root Low Before Hi Align KB Tables Sep Run X Cov.
destruct(Yf0E initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Tables Sep Run)as(Words&_).
pose proof(proj1 Tables)as R;pose proof R as(hp&os&fs&ws&H&Rest).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yevk s t bs tx msg fence first hp hp owns X R H(N.le_refl _)Dom Byte Cov).
intros os0 fs0 ws0;exact(Words hp os0 fs0 ws0 H).
Qed.
End QbKX.
Module QbKY.
Import QzK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb31 QeJ QZa Q1i QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qob QbT Qaz QxR QE3 Qew QdR QAR Qjw Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body:= (Yi guestFn_get_code).
Import QaH Qaap Qar QaA QaI Qbh Qas2 Qc6 Qgg Qb34 Qoy Qaq Qas QaW Qa9 QbA Qb9 Qae QY Qa3 QZ QaQ QU QbF Ql5 Qbq QbQ QaP.
Import lemmas.
Import Qb71 Qau5 Qq7 QwY Q4x QJR QWY Qau7 QgJ Qbs Qcm Qb3 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoy Ql7 Qip Qfp QsX Qau5.
Import SourceSemantics Parameters.
Import QaH Qad QdO Qag QA6 Qb72 Qb73 Qb75 Qb74 QpA QrI Qpr Qep.
Import Qb7A QauB Qb7H Qb7I Qxz QfG Qev Qasu QaP Qb7J QzZ Qar QZ Qcj Qdh Qb76 Qyc QbP Qb77 QjH QBG.
Local Abbreviation allocation:=(YhH false).
Import QbKW QNc QBn Qb7j Qb7k Qby Qaxl Qjs QEI.
Theorem Yfr7 {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=YgY s t X in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->X buf 64 ->(forall hp ix,Yo s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->forall b len,YZ ix b len ->X b len) ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X s dir packet) ->YbA s msg ->YMQ s dir buf ->YBo s ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->YdP t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE Y t dir packet) /\
YrA s t/\ YMQ t dir buf/\YBo t/\Yaa(memory t)tx 40=Yaa(memory s)tx 40.
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Span Pairs Run.
pose proof(Y9U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(Yfr5 initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet M Base Root Low Before Hi Align KB Xb Cov PlainStorage Stable Run))as Next.
pose proof(Yf0G initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB(Yeg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)Stable Run)as Final.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Accounts as(_&Addr&AC);destruct(YJ6 s hp dir _ _ AC)as(ks&ns&ord&half&AT).
set(keep:=fun b len=>Yezq s hp dir registry R ks ns ord half parts records zones b len \/YZ item b len \/ (b=tx/\len=72)).
pose proof(proj2 Group)as(_&_&_&_&_&Hp&Al&Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap&os&fs&ws&P&_&_&BL&TL&MF&Fst&Limit0&_).
assert(heap=hp)by(unfold Yo in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs&Tx&Cell&Buf&Key).
assert(Bounds:forall b n0,Yuu keep buf b n0 ->88<=w2n b/\24<=n0/\w2n b+n0<=w2n hp).
{ intros b n0[[Phys|[Seg|(-> & ->)]]|(-> & ->)];try(unfold sourceBase in Low;lia).
- exact(Yezr X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b n0 Phys).
- destruct Ready60 as(B0&W&Wide&Live);exact(Yhi _ _ _ _ _ _ Live B0 Wide b n0 Seg). }
assert(Apart:Yaw(Yuu keep buf)ix).
{ intros b n0 c k[[Phys|[Seg|TxSeg]]|BufReg]Piece;[|exact(Yf12 _ _(Pairs hp ix item H Name Named Ready Ready60)b n0 c k Seg Piece)|exact(IXapart _ _ _ _(or_intror(or_introl TxSeg))Piece)|exact(Scratch _ _ _ _ BufReg Piece)].
exact(Y4y X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir(Cov hp ix H Name Ready c k Piece)(SI c k Piece)b n0 Phys). }
destruct(YeDi initial s t hp ix buf rv keep M Base Root H Al ltac:(lia)Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Hit&A&Grow&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yar _ _(proj1 accounts_key_preserved)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run)).
assert(NamedT:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx item))).
{ rewrite(Yar _ _(proj1 storage_index_global_closed)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:YaB t top item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base0&Wi&Wide&Live);split;[exact Base0|split;[exact Wi|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes item)_ Live(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C;apply(Words b len a(or_intror(or_introl Seg))C);specialize(Slab b len Seg);unfold YB in C;lia. }
split;[|split;[exact(Yf0y s t hp top item H Named Ready60 NamedT Ret)|split;[exact(Yf0p t dir buf top item NamedT Ret(Span hp item H Named Ready60))|split]]].
- refine(Yf11 t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60(conj Ret Guard)).
refine(Yps s t hp top dir parts parts records zones Dir Ms Dom Byte Hit(proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:Yezq s hp dir registry R ks ns ord half parts records zones b len)by(now right).
apply(Words b len a(or_introl Phys)C).
pose proof(Y4y X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb Buf b len Phys);unfold YB,YV in*;lia.
- intros h ac st P0 Na Ns Ra Rs.
assert(st=item)by(apply(Ya8 t h top st item(YaQ t h st Rs)(YaQ t top item Ret));rewrite NamedT in Ns;now injection Ns).
assert(ac=YdD ix arrays).
{ apply(Ya8 t h top ac _(YaQ t h ac Ra)(YaQ t top _ New)).
assert(NamedA:FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx ix)))by(rewrite(Yar _ _(proj1 fill_preserves_builder_index)(allocation,s)(proj1 Ms)(proj2 fill_preserves_builder_index)_ _ Run);exact Name).
rewrite NamedA in Na;now injection Na. }
subst st ac;exact(Yf13 s t hp top ix item _ Ready60 New eq_refl Origin(Pairs hp ix item H Name Named Ready Ready60)).
- unfold Yaa;rewrite(Words tx 72 _(or_intror(or_intror(conj eq_refl eq_refl))));[reflexivity| |].
all:try unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
End QbKY.
Module QbKZ.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QawE Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QG8 Qj7 Qn0 Qep Qez QDs QSn Qb3j.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QeJ Qb3k QtL Qb3l Qb3m QZa QnK QsV QDs Qjw Qac QaQ QU Qb7P QiQ Qcy.
Import SourceSemantics Parameters.
Import Qb3Q Qb7Q QTm QdD QbT Qcz Qan Qaj Qai QaV QbKR QLz Qxz.
Import alignment.
Import Qb7H QbKS Qav Qx2 Qb7I QbKU QYk QbKV Qcj Qb9 Q1x QbKW QjH QBG Qb7A QbKT QfG Qb69 Qb7N QbKX QHb Qb7r QNc QBn Qb7h Qb7m QOS QzK Qby QbKY.
Theorem Yfr8 input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yq3 false)s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,Yo s h ->YaB s h r ->Yj s bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->
(forall h r,Yo s h ->YaB s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)) ->forall b len,YZ r b len ->X b len) ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X s dir packet) ->YbA s msg ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yh6 s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YMQ s dir buf ->Ysv s bs ->evaluate(Yq3 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YrA s t/\YMQ t dir buf/\Ysv t bs/\Yaa(memory t)tx 40=Yaa(memory s)tx 40/\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yjy s bs tx msg owns X ->Yjy t bs tx msg owns Y) /\YBC t bs Y/\YdP t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep Run Cut.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(C:code s=Yh)by exact(YP _ _(proj1 M)_ _ Full).
destruct(Ye7K false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:Yh6 g aw addr)by(change(Yh6(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaH=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaH=Some(ValWord nib));now rewrite En).
assert(SgT:=YIM s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,Yo g h ->YaB g h r ->Yj g bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yo(Yl g)hp)in Hp;now rewrite En in Hp|change(YaB(Yl g)hp r)in R;now rewrite En in R|change(Yj(Yl g)bs 72=Word(Yx r))in S;now rewrite En in S]. }
destruct(Yf1M input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(Yf16 s g dir buf En Span)(YLo s g bs En InitialSep)Read ltac:(lia))as(OriginM&SpanM&SepM&WM&Y&Ext&Track&Origin&BlockM&Reg).
assert(IndexA:forall h r,Yo a h ->FLOOKUP(globals a)(Yag false)=Some(ValWord(Yx r)) ->YaB a h r ->forall b len,YZ r b len ->Y b len).
{ intros h r P0 N0 R0 q len Piece;destruct(YCa s g a(YFq s g En)(YCa g m a Origin(YFq m a After))h r P0 R0 N0)as(h0&H0&Ready0&Name0).
apply Ext;exact(Index h0 r H0 Ready0 Name0 q len Piece). }
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
pose proof(Yfr2 input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P(Yeg g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SgT) (YnT s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Sep.
pose proof(YIM m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y After Reg)as RegA.
pose proof(YLo m a bs After SepM)as SepA.
destruct(Yfr7 start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Ext _ _ Buf)IndexA RegA(YnT m a msg After Sep)(Yf16 m a dir buf After SpanM)(proj1 SepA)Alloc)as(DoneI&OriginS&SpanZ&PairZ&WZ).
destruct(Yfr5 start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y packet M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Ext _ _ Buf)IndexA(Y9U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) (YnT m a msg After Sep)Alloc)as(Done&top&ix&Ptr&IxR&NewCover&IxName).
assert(SepZ:Ysv z bs).
{ split;[exact PairZ|];intros h st r P0 N0 Rs Rr Eq.
destruct(Yf1L z bs tx msg fence first owns(proj1 DoneI))as(tab&Cell).
change(Yx r=theWord(Yj z bs 72))in Eq;rewrite Cell in Eq;cbn in Eq.
destruct(Yfr4 start a z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns ret M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Yeg a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA)Alloc h r P0 Rr ltac:(rewrite Eq;exact Cell))as(h0&H0&Ready0&B0).
destruct(OriginS h st P0 N0 Rs)as(h1&H1&St&SR).
unfold Yo in H0,H1;rewrite H0 in H1;injection H1 as<-.
apply(proj2 SepA h0 st r H0 St SR Ready0);change(Yx r=theWord(Yj a bs 72));now rewrite B0. }
split;[exact(YEJ s g _(YDg s g En) (YEJ g m _ OriginM(YEJ m a _(YDg m a After) (YEJ a z _ OriginS(YDg z t Exit)))))|].
split;[exact(Yf16 z t dir buf Exit SpanZ)|split;[exact(YLo z t bs Exit SepZ)|split]].
{ change(Yaa(memory(Yl t))tx 40=Yaa(memory(Yl s))tx 40);rewrite Exit,<-En;change(Yaa(memory z)tx 40=Yaa(memory g)tx 40);rewrite WZ,<-WM;exact(f_equal(fun z=>Yaa(memory z)tx 40)After). }
exists(YgY a z Y);split;[intros b len H;left;now apply Ext|]. split.
{ intros Cs;pose proof(YSt m a bs tx msg owns Y After(Track(YSt s g bs tx msg owns X En Cs)))as Ca.
pose proof(Yfr6 start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(YrG m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After(Yeg m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) (YnT m a msg After Sep)Alloc Y Ca)as Cz.
apply(YSt z t bs tx msg owns _ Exit).
exact(Yf0R z bs tx msg owns Y(YgY a z Y)(fun b len Own=>or_introl Own)Cz). }
split;[|exact(YIM z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit DoneI)].
apply(Yf0L z t bs _ Exit);intros hp r H R[Field|Name]b0 len Piece.
- destruct(Yfr4 start a z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ret M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(YrG m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After(Yeg m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))Alloc hp r H R Field)as(h0&P0&R0&Field0).
left;exact(Yf0m m a bs Y After BlockM h0 r P0 R0 Field0 b0 len Piece).
- assert(E:r=ix)by(apply(Ya8 z hp top r ix(YaQ z hp r R)(YaQ z top ix IxR));rewrite IxName in Name;now injection Name).
subst r;exact(NewCover b0 len Piece).
Qed.
End QbKZ.
Module QXo.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QawE Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QG8 Qj7 Qn0 Qep Qez QDs QSn Qb3j.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QeJ Qb3k QtL Qb3l Qb3m QZa QnK QsV QDs Qjw Qac QaQ QU Qb7P QiQ Qcy.
Import SourceSemantics Parameters.
Import Qb3Q Qb7Q QTm QdD QbT Qcz Qan Qaj Qai QaV QbKR QLz Qxz.
Import alignment.
Import Qb7H QbKS Qav Qx2 Qb7I QbKU QYk QbKV Qcj Qb9 Q1x QbKW QjH QBG Qb7A QbKT QfG Qb69 Qb7N QbKX QHb Qb7r QNc QBn Qb7h Qb7m QOS QzK Qby QbKY Ql7 QbKZ Qkm Qcn QbL Qco Qax Qfl QfE QiQ Qoy Qgc Qgn QauB Qev.
 
Lemma YBu {F}(s t:state 64 F)hp r:Yl t=Yl s ->Ybd s hp r ->Ybd t hp r.
Proof.
intros E(L&W&Wide&Content).
assert(Dom:memaddrs t=memaddrs s)by(change(memaddrs(Yl t)=memaddrs(Yl s));now rewrite E).
assert(Be:be t=be s)by(change(be(Yl t)=be(Yl s));now rewrite E).
assert(Mem:memory t=memory s)by(change(memory(Yl t)=memory(Yl s));now rewrite E).
split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(YlA s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Be(fun _ _ c _ _=>f_equal(fun m=>m c)Mem)).
Qed.
Theorem Yfr9 input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix(K:word 64->N->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yq3 false)s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,Yo s h ->YaB s h r ->Yj s bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->
(forall h r,Yo s h ->YaB s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)) ->forall b len,YZ r b len ->X b len) ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X s dir packet) ->YbA s msg ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yh6 s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YMQ s dir buf ->Ysv s bs ->(forall h b len,Yo s h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b) ->
(forall b len,K b len ->YV b len buf 64) ->
(forall h r,Yo s h ->Ybd s h r ->Yj s bs 72=Word(Yx r) ->Yaw K r) ->
(forall h r,Yo s h ->YaB s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)) ->Yaw(Yuu K buf)r) ->evaluate(Yq3 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yb9 K s t.
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep KBd KBf K72 KAI Run Cut.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(C:code s=Yh)by exact(YP _ _(proj1 M)_ _ Full).
destruct(Ye7K false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:Yh6 g aw addr)by(change(Yh6(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaH=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaH=Some(ValWord nib));now rewrite En).
assert(SgT:=YIM s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,Yo g h ->YaB g h r ->Yj g bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yo(Yl g)hp)in Hp;now rewrite En in Hp|change(YaB(Yl g)hp r)in R;now rewrite En in R|change(Yj(Yl g)bs 72=Word(Yx r))in S;now rewrite En in S]. }
destruct(Yf1M input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(Yf16 s g dir buf En Span)(YLo s g bs En InitialSep)Read ltac:(lia))as(OriginM&SpanM&SepM&WM&Y&Ext&Track&Origin&BlockM&Reg).
pose proof(proj1 Init)as(hs&os&fs&ws&Hs&Als&Ms&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&Wl&Gr&ND&OB).
destruct(Ybn s bs _ _ YaF Bl ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (Slot72&_&_)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
pose proof(proj1(proj1 Gr q Iq))as Rq.
assert(G72:Yj s bs 72=Word(Yx q))by(exact(proj2 Slot72)).
pose proof(K72 hs q Hs Rq G72)as Kq.
assert(Lm:lower<=clock m)by lia.
assert(Hg:Yo g hs)by(change(Yo(Yl g)hs);rewrite En;exact Hs).
assert(Cg:code g=Yh)by(change(code(Yl g)=Yh);rewrite En;exact C).
destruct(Yhw(YRV false)g m(w2n hs)v Cg eq_refl eq_refl eq_refl(ex_intro _ hs(conj Hg(conj(N.le_refl _)Ms)))Read)as(hm&Hm&HmB).
assert(KeepM:Yb9 K s m).
{ destruct(Ypq block_lookup_tail g g m addr v(reached_root _ _)Cg Ga Read)as[Fm|(en2&fin2&before&last2&rv2&Mk&Entry2&In2&Exec2&Next2&_&Visit2&RunW&Exit2)].
- intros b len c Kb Cc;change(memory(Yl m)c=memory s c);rewrite Fm;change(memory(Yl g)c=memory s c);rewrite En;reflexivity.
- assert(Ce2:code en2=Yh)by(change(code(Yl en2)=Yh);rewrite Entry2;exact Cg).
assert(Bs2:FLOOKUP(globals en2)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl en2))(strlit "bs")=Some(ValWord bs));rewrite Entry2;change(FLOOKUP(globals(Yl g))(strlit "bs")=Some(ValWord bs));rewrite En;exact Bsg).
assert(Sl2:Yan en2 bs 72(Yx q))by(change(Yan(Yl en2)bs 72(Yx q));rewrite Entry2;change(Yan(Yl g)bs 72(Yx q));rewrite En;exact Slot72).
destruct(YoV en2 fin2 bs(Yx q)rv2 Ce2 Bs2 Sl2 Exec2)as(en3&fin3&v3&key3&Entry3&Exit3&_&T3&K3&V3&Body3).
assert(R3:Ybd en3 hs q)by(exact(YBu en2 en3 hs q Entry3(YBu g en2 hs q Entry2(YBu s g hs q En Rq)))).
assert(H3:Yo en3 hs)by(change(Yo(Yl en3)hs);rewrite Entry3;change(Yo(Yl en2)hs);rewrite Entry2;exact Hg).
assert(M3:mapped en3)by(change(mapped(Yl en3));rewrite Entry3;change(mapped(Yl en2));rewrite Entry2;change(mapped(Yl g));rewrite En;exact(path_mapped _ _ _ _ M Full)).
assert(Keep3:forall b len c,K b len ->YB b len c ->memory fin3 c=memory en3 c).
{ intros b len c Kb Cc;destruct(KBd hs b len Hs Kb)as(B1&B2&B3&_).
exact(Ykr en3 fin3 hs q key3(n2w 1)v3 R3 H3 Ms M3 T3 K3 V3 Body3 b len c B1 B2 B3(proj1(Yfk K q)Kq b len Kb)Cc). }
assert(He2:Yo en2 hs)by(change(Yo(Yl en2)hs);rewrite Entry2;exact Hg).
destruct(Yhw(Yi guestFn_record_pre_state_read)en2 fin2(w2n hs)rv2 Ce2 eq_refl eq_refl eq_refl(ex_intro _ hs(conj He2(conj(N.le_refl _)Ms)))Exec2)as(hb&Hf2&HbB).
assert(Hb:Yo before hb)by(change(Yo(Yl before)hb);rewrite Next2;exact Hf2).
assert(Cb:code before=Yh)by(exact(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Full(Yn _ _ _ _ _ _ G Visit2)))).
assert(ToB:reached QG.entry_call start after_block_read before)by(exact(Yn _ _ _ _ _ _ Full(Yn _ _ _ _ _ _ G Visit2))).
assert(NibB:FLOOKUP(globals before)YaH=Some(ValWord nib)).
{ rewrite(Yk5 input ctxt s0 k out before _ D Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ G Visit2))),<-(Yk5 input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaO _ _ _ _ Visit2)as TimeW;change(evaluate(YRV false,g))with(evaluate(block_lookup_tail,g))in Read;rewrite Read,RunW in TimeW;cbn[snd]in TimeW.
assert(KeepW:forall b len c,K b len ->YB b len c ->memory last2 c=memory before c).
{ intros b len c Kb(C1&C2);destruct(KBd hs b len Hs Kb)as(B1&B2&B3&B4).
assert(Lo1:w2n nib+64<=w2n c/\w2n YG<=w2n c)by(unfold lo in B4;lia).
apply(YjW before last2 c v Cb);[|exact RunW].
exact(initialized_witness_word input ctxt s0 k before last2 hb nib c lower v D ToB Hb(proj2 HbB)ltac:(lia)NibB(proj1 Lo1)(proj2 Lo1)U P RunW ltac:(lia)). }
intros b len c Kb Cc.
change(memory(Yl m)c=memory s c);rewrite Exit2;change(memory last2 c=memory s c);rewrite(KeepW b len c Kb Cc).
change(memory(Yl before)c=memory s c);rewrite Next2;change(memory(Yl fin2)c=memory s c);rewrite Exit3;change(memory fin3 c=memory s c);rewrite(Keep3 b len c Kb Cc).
change(memory(Yl en3)c=memory s c);rewrite Entry3;change(memory(Yl en2)c=memory s c);rewrite Entry2;change(memory(Yl g)c=memory s c);rewrite En;reflexivity. }
destruct Reg as(RtM&hp2&parts&records&zones&old&fresh&ai&Ptr&Dir&B&T&G2&Strong&Sep&NameAI&WidthAI&StartAI&ReadyAI&_).
assert(hp2=hm)by(unfold Yo in Ptr,Hm;rewrite Hm in Ptr;now injection Ptr);subst hp2.
pose proof RtM as(hm' &_&_&_&Hm' &AlM&_).
assert(hm'=hm)by(unfold Yo in Hm',Hm;rewrite Hm in Hm';now injection Hm');subst hm'.
assert(OriginB:YLI s m)by(exact(YCa s g m(YFq s g En)Origin)).
destruct(OriginB hm ai Hm ReadyAI NameAI)as(h0&H0&R0&N0).
assert(h0=hs)by(unfold Yo in H0,Hs;rewrite Hs in H0;now injection H0);subst h0.
pose proof(KAI hs ai Hs R0 N0)as ApartAI.
assert(Ha:Yo a hm)by(change(Yo(Yl a)hm);rewrite After;exact Hm).
assert(RA:YaB a hm ai)by(change(YaB(Yl a)hm ai);rewrite After;exact ReadyAI).
assert(NA:FLOOKUP(globals a)(Yag false)=Some(ValWord(Yx ai)))by(change(FLOOKUP(globals(Yl a))(Yag false)=Some(ValWord(Yx ai)));rewrite After;exact NameAI).
assert(AlA:aligned 3 hm)by exact AlM.
assert(SB:sourceBase<=w2n hm)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
assert(Bounds:forall b len,Yuu K buf b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hm).
{ intros b len[Kb|(-> & ->)];[destruct(KBd hs b len Hs Kb)as(B1&B2&B3&_);lia|unfold lo in L;change(w2n YG)with 2701132496 in L;lia]. }
destruct(YeDi start a z hm ai buf ret K M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full A)Ha AlA SB(proj2 HmB)WidthAI RA ApartAI Bounds Align ltac:(pose proof(w2n_lt tx);lia)Key NA Alloc)as(top&arrays&_&_&_&_&_&_&KeepZ).
intros b len c Kb Cc.
change(memory(Yl t)c=memory s c);rewrite Exit;change(memory z c=memory s c).
rewrite(KeepZ b len c Kb Cc);[|pose proof(KBf b len Kb)as Sa;destruct Cc;unfold YV in Sa;lia].
change(memory(Yl a)c=memory s c);rewrite After;change(memory m c=memory s c);exact(KeepM b len c Kb Cc).
Qed.
End QXo.
Module QbKa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qcp QbQ QaU Qnm Q0h Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qae Qad QQ Qah Qac QJ QQW Q2A Qoy Qcp Qas Qaq Qnq QaB Qhv QY QU QZ Qlx QiN QjS QeQ QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
Import words.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq QhF Qap Qb9f Qb9 Qb5 QdE Qk3 QbJ5 QIw QiK.
Import asm.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import list.
Import alist.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QJ Qao QU QA1 Qad Qaw QaZ Qi6 QdI QbB Qj0 Qeq QtW Qd0 QcA QlJ.
Import Qcd QpB QfH QeA Qan QeU Qih QnV Qmg Qak QhK Qbe QES QLr Qbd QGZ QGc QAS QlP Qax Qbr QIS QN Qa6 Qbv QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI Qar QgH.
Import QNB QJa QNf SiteTracker QaC QHZ Qds QKw QKm QKU Qab QI4.
Import QEY Qac Qcm Qbs QaR Qb9 QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 Qag QBf QMO Qw5 QQ QaB QDo QNa QAu QHH QyJ QnQ QNo QGS QOu Qa9 QjS QGl QLu QFF QIf Qp2.
Import QMU QOo.
Import QO8 QLX QJ7 QIX QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH Qah QOY Ql5 Qo0 Qkt QaP QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QKR QsD QQy QCX QEX QDL QQE Qjq QzE QNH QOR QBg QxL QazQ QO9 Qas Qae Qd6 Qxm QzO Qsq QkZ QaD.
Import Qc0 Qaq QaI Qfh Ql7 Qbo Qbh Qbq QaH QbF QaA QY QZ QiK QeQ Qcp QiN Qb5 Qby Qap.
Import ffi.
Import QbI QcX Qdr Qkg Qzj Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QcA QdU Qc4 Qdx QcG QaM Qds Qcd QaN Qaw Q5h Qeu QaC Qv6 QnD Qa0 QbJ QbQ Qgh Qa4 Qdd Qc1 Qam QiB Qrj Qb1o QFE QiY Qamr Qjn Qay Qiv QcQ QarY QiK QbKH QazR QYR QbKI Qd6 QeQ QIw QzI Qar QA7 QbA QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 Qdu QoX Qig Qfd Qk4 QbP QawE QG8 Qez.
Import QZX QeJ Qb3k QtL Qep Qb3j QQr QfG Qb36 QbKJ QiG QbKK QbKL QbKM QawA Qf6 Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag Qaf Qab Q2N QWL QawB QA6 Qb4I Qas Ql7 Qa3 Qatq Qh3 Qbh QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP QFF Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qb2v Qb4J.
Import Qw5 QaR QaI QaA QC7 Q21 Qcj QbF QDs Q5t Qb3 QdB QSn Qn0 QbKN Qb4K Qcp Qme Qo0 QbKO QbKP QL8 QjH Qj7 Q63 QbKQ Q2A Qb9 Qn1 QXo.
Import pan_commonProps.
Import Qaz Qca QeR Qan Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA QmQ Qib Qep QkB Qev Qcm QnF Qk4 QeS Qys QaQ Qkt QCw Ql5 QOk Qaa Qaf QaH QaP QbQ QbP Qjs QdW Qdh Qm0 Qd8 QaA QY QT QU Qcq QZ QaD QgU QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QeJ QtL QRu Qd6 Ql7 QbF QHb.
Import QL8 QjH.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
 
 
Theorem YfrA {F}(s t:state 64 F)(X:word 64->N->Prop)child r hp a ret bs pl rows n bo arr tx log buf cell dir floor packet(endp:word 64)msg fence first owns:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 168=Word(Yx r) ->Ya s(strlit "addr")a ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Yau r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->Yaw(fun b len=>b=a/\len=24)r ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yj s msg 152=Word(Yx r) ->YwY s bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns X ->YbA s msg ->Yjy s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->forall b n0,YZ ix b n0 ->X b n0) ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->exists z:state 64 F,mapped z/\Yy t=Yy z/\memaddrs t=memaddrs z/\be t=be z/\
(YwY z bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns X/\YbA z msg) /\
(forall b len a0,owns b len ->YB b len a0 ->memory z a0=memory s a0) /\
(exists h0 top target arrays,Yo s h0/\Ybd s h0 target/\Yo z top/\Yx target=Yx r/\
YaP z top(YdD target arrays) /\(YdD target arrays=target \/w2n h0<=w2n(array_keys arrays))).
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run S152 Scan Ix Cov IxCov Bo To Fo.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaD _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(Ydl s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab& -> &Etab&Ht).
destruct(Ydl s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)as(kw&_&Ek&Hk).
destruct(Ydl s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(panLang.Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)as(vw&_&_&Hv).
cbn[eval lookup_kvar]in Ek;unfold Ya in Ha;rewrite Ha in Ek;injection Ek as<-.
assert(Etr:tab=Yx r).
{ pose proof(YeeL s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in*.
assert(Me2:mapped e2)by exact M.
assert(Tr2:YaP e2 hp r)by exact(YhF s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:Yo e2 hp)by exact H.
pose proof(Yf7(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl u t _
ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_&Bz&_).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' &_&Bt' &_).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
assert(Strong:forall h target,Yo e2 h ->Ybd e2 h target ->Yx target=Yx r ->YaP e2 h target/\YoU(Yx target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target))
(array_order(table_arrays_at target))(YcX(table_arrays_at target))(table_stride target)a(Yau target)).
{ intros h target Hh Rt0 Ad.
assert(Eh:h=hp)by(unfold Yo in Hh,H2;rewrite H2 in Hh;injection Hh as ->;reflexivity);subst h.
assert(Et:target=r)by exact(eq_sym(Ya8 e2 hp hp r target(proj1 Tr2)Rt0(eq_sym Ad)));subst target.
split;[exact Tr2|exact(YeeK hp r a 3 Aa ltac:(cbn;lia)ltac:(cbn;lia)Ap)]. }
destruct(Yyd s e2 bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns M eq_refl eq_refl eq_refl eq_refl Fo(conj(Yeg s bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns _ Scan)Ix))as(_&Ix2).
pose proof(Yeyf s e2 bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first hp hp owns X M Scan H H2 Al(conj(N.le_refl _)Lim)Cov IxCov(fun k _=>eq_refl)eq_refl eq_refl(fun b0 n0 a0 _ _=>eq_refl))as Scan2.
destruct(Yfqz e2 z X bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first(Yx r)a vw v owns
Scan2 Ix2 Bo To Fo S152 Strong Me2 Ht Hk Hv Body)as(ScIx&Frame&Moved).
exists z;split;[exact(conj(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M))(eq_trans Dz(proj2 M)))|].
split;[unfold Yy;rewrite Mt,Gt;reflexivity|split;[exact(eq_trans Dmt(eq_sym Dz))|split;[exact(eq_trans Bmt(eq_sym Bz))|]]].
split;[exact ScIx|split;[exact Frame|]].
destruct Moved as(h0&top&target&arrays&Hh0&Rd0&Ht0&At0&Tt0&Or0).
exists h0,top,target,arrays;split;[exact Hh0|split;[exact(YBu e2 s h0 target eq_refl Rd0)|split;[exact Ht0|split;[exact At0|split;[exact Tt0|exact Or0]]]]].
Qed.
End QbKa.
Module QbKb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qcp QbQ QaU Qnm Q0h Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qae Qad QQ Qah Qac QJ QQW Q2A Qoy Qcp Qas Qaq Qnq QaB Qhv QY QU QZ Qlx QiN QjS QeQ QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
Import words.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq QhF Qap Qb9f Qb9 Qb5 QdE Qk3 QbJ5 QIw QiK.
Import asm.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import list.
Import alist.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QJ Qao QU QA1 Qad Qaw QaZ Qi6 QdI QbB Qj0 Qeq QtW Qd0 QcA QlJ.
Import Qcd QpB QfH QeA Qan QeU Qih QnV Qmg Qak QhK Qbe QES QLr Qbd QGZ QGc QAS QlP Qax Qbr QIS QN Qa6 Qbv QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI Qar QgH.
Import QNB QJa QNf SiteTracker QaC QHZ Qds QKw QKm QKU Qab QI4.
Import QEY Qac Qcm Qbs QaR Qb9 QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 Qag QBf QMO Qw5 QQ QaB QDo QNa QAu QHH QyJ QnQ QNo QGS QOu Qa9 QjS QGl QLu QFF QIf Qp2.
Import QMU QOo.
Import QO8 QLX QJ7 QIX QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH Qah QOY Ql5 Qo0 Qkt QaP QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QKR QsD QQy QCX QEX QDL QQE Qjq QzE QNH QOR QBg QxL QazQ QO9 Qas Qae Qd6 Qxm QzO Qsq QkZ QaD.
Import Qc0 Qaq QaI Qfh Ql7 Qbo Qbh Qbq QaH QbF QaA QY QZ QiK QeQ Qcp QiN Qb5 Qby Qap.
Import ffi.
Import QbI QcX Qdr Qkg Qzj Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QcA QdU Qc4 Qdx QcG QaM Qds Qcd QaN Qaw Q5h Qeu QaC Qv6 QnD Qa0 QbJ QbQ Qgh Qa4 Qdd Qc1 Qam QiB Qrj Qb1o QFE QiY Qamr Qjn Qay Qiv QcQ QarY QiK QbKH QazR QYR QbKI Qd6 QeQ QIw QzI Qar QA7 QbA QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 Qdu QoX Qig Qfd Qk4 QbP QawE QG8 Qez.
Import QZX QeJ Qb3k QtL Qep Qb3j QQr QfG Qb36 QbKJ QiG QbKK QbKL QbKM QawA Qf6 Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag Qaf Qab Q2N QWL QawB QA6 Qb4I Qas Ql7 Qa3 Qatq Qh3 Qbh QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP QFF Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qb2v Qb4J.
Import Qw5 QaR QaI QaA QC7 Q21 Qcj QbF QDs Q5t Qb3 QdB QSn Qn0 QbKN Qb4K Qcp Qme Qo0 QbKO QbKP QL8 QjH Qj7 Q63 QbKQ Q2A Qb9 Qn1 QXo.
Import pan_commonProps.
Import Qaz Qca QeR Qan Qb1 Qar Qfd Qig QmQ Qib QkB Qev Qcm QnF Qk4 QeS Qys Qkt QCw Ql5 QOk Qaa Qaf QbP Qjs QdW Qm0 Qd8 QaA QT Qcq QaD QgU QQ Qab Qgl Qac Qi5 QN.
Import Qj7 QC7 QQr Qhz Qzn Ql7 QbF.
Import Qn0 Qb7C Qb7B Qay9 QeJ QBG Qdh QaI Qbh QaQ QaR QbQ QaW Qa9 Qbq Qb9 Qae QaP Qaq Qfh QaH Qef QY QU Qad QzZ Qoh QC8 Q8G QtL Qez QkS Qep Qcj Qbs QHb Qd6 QRu Qdc QcK Qbd Qd4 Qak QR6 QZ QbA QjH QfG Qb3L.
Import QbIf QbId QbKF Q7g Q1u QbIe QCc QbIc QGM Qao SiteTracker QO0 QvB QaU Qa2 QqE Qly Qh0 Qbt Qb3 Qb8P QG Qag ProtectedGlobal Qbr Qam Qiw Qjn Q3G QcQ QJ Qa3 Qaw Qas QbKE.
Import QbKa QWM QL8.
Open Scope N_scope.
 
Lemma YfrB {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X Y:word 64->N->Prop):YwY s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->(forall b len,X b len ->Y b len) ->YwY s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y.
Proof.
intros(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX)Sub.
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|intros b len P;exact(Sub b len(DirCover b len P))]|exact IX].
Qed.
Import QcK Qbd Qb9 Qbh QR6.
 
Lemma YfrC {F}(s z:state 64 F)(bs tx msg fence first:word 64)(owns X:word 64->N->Prop)(hp:word 64)old fresh warm target moved(top:word 64):Yo s hp ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->List.Forall2(YaR s msg)message_access_rows warm ->Yc1 s hp owns((old++fresh)++warm) ->Yjy s bs tx msg owns X ->w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first<=w2n hp ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
(forall b len a,owns b len ->YB b len a ->memory z a=memory s a) ->List.In target((old++fresh)++warm) ->Yo z top ->Ybd z top moved ->Yx moved=Yx target ->
(forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yaw(fun c k=>c=base/\k=bytes)target ->YB base bytes cell ->memory z cell=memory s cell) ->Yjy z bs tx msg owns(fun b len=>X b len \/YZ moved b len).
Proof.
intros Hp B T W G Cover Bsh Txh FM MF Fh Ob Ot Of Frame It Ht Rm Am Keep.
pose proof(w2n_lt hp)as HL.
apply(Yf0Q s z bs tx msg owns hp old fresh warm X _ Hp B T W G Cover(fun b len P=>or_introl P)).
- intros spec I.
assert(Off:record_offset spec+8<=80)by(apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity]).
unfold Yj;apply(Frame bs 80 _ Ob);unfold YB;rewrite Yq by lia;lia.
- intros spec I.
assert(Off:record_offset spec+8<=72)by(unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity||(vm_compute;discriminate)).
unfold Yj;apply(Frame tx 72 _ Ot);unfold YB;rewrite Yq by lia;lia.
- intros spec[<-|[<-|[]]];unfold Yj;apply(Frame fence(w2n first-w2n fence)_ Of);unfold YB;change(record_offset _)with 152||change(record_offset _)with 160;rewrite Yq by lia;lia.
- intros r q top' Ir Ht' Rq Aq.
destruct(classic(Yx r=Yx target))as[E|NE].
+right;assert(Eq:q=moved).
{ unfold Yo in Ht,Ht';rewrite Ht in Ht';injection Ht' as<-.
exact(Ya8 z top top q moved Rq Rm(eq_trans Aq(eq_trans E(eq_sym Am)))). }
subst q;intros b len S;right;exact S.
+left;destruct(proj1 G r Ir)as((Base&Wd&Wide&Rep) &_).
apply(YFX s z hp top' r q(conj Base(conj Wd(conj Wide Rep)))Rq Aq).
intros a C;destruct(Ycw s hp _ _ _ _ Rep Base Wide(Yx r)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
apply(Keep(Yx r)88 a H88 ltac:(lia)Hh);[|exact C].
intros b' n' c k(-> & ->)Sg.
exact(proj2 G target r It Ir(fun E=>NE(eq_sym E))(Yx r)88 c k(or_introl(conj eq_refl eq_refl))Sg).
Qed.
Import Qcj.
 
Lemma YfrD {F}(s z:state 64 F)(hp top:word 64)ix0 moved(X:word 64->N->Prop):Yo s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix0)) ->YaB s hp ix0 ->
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->forall b n,YZ ix b n ->X b n) ->FLOOKUP(globals z)(Yag false)=FLOOKUP(globals s)(Yag false) ->YRH s z(Yx ix0) ->Yo z top ->forall ix,FLOOKUP(globals z)(Yag false)=Some(ValWord(Yx ix)) ->YaB z top ix ->forall b n,YZ ix b n ->X b n \/YZ moved b n.
Proof.
intros H G0 R0 IxCov Gz Hd Ht ix Gix Rix b n Sg.
rewrite Gz,G0 in Gix;injection Gix as Ea.
assert(E:ix=ix0)by exact(YFX s z hp top ix0 ix(YaQ s hp ix0 R0)(YaQ z top ix Rix)(eq_sym Ea)Hd).
subst ix;left;exact(IxCov ix0 G0 R0 b n Sg).
Qed.
Import Qdc Qas.
 
End QbKb.
Module QbKc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qhv Qcp QbQ QaU Qnm Q0h Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qoy Qip QaI Qlx Qah Qac Qnq QN QJ Ql7 Qfh Qaf QvB QbE0 QbIa.
Import alist.
Definition YfrE {F}(en:state 64 F)written second:=forall hp a b,Yo en hp ->YdQ en hp(YsS Yml written)
[auth_row written a;auth_row second b] ->exists dest,Ya en(strlit "t")(Yx dest) /\ Ybd en hp dest/\
forall row,List.In row[auth_row written a;auth_row second b] ->Yaw(YZ row)dest.
Theorem YfrF {F}(s t:state 64 F)xs body ls rt out written second hp a b:mapped s ->w2n written<=w2n second ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YdQ s hp(YsS Yml written)[auth_row written a;auth_row second b] ->QJ.entry_call s(strlit "htab_set")xs body ls rt ->YfrE(set_locals ls(dec_clock s))written second ->evaluate(body,set_locals ls(dec_clock s))=(out,t) ->Yaf out ->exists top,Yo t top/\aligned 3 top/\w2n top<=w2n Yz/\
YdQ t top(YsS Yml written)[auth_row written a;auth_row second b].
Proof.
intros M Order H A Cap Group Enter Layout Run Good.
pose proof Enter as(vs&Av&_).
destruct warm_address_facts as(_&Fn).
destruct(QbE0.entry3 s _ _ _ _ _ _ vs body ls rt(proj1 M)Fn Av Enter)as(tab&key&val& -> & -> &Loc).
set(e:=set_locals ls(dec_clock s))in*.
destruct(YcNj e t out(proj1 M)Run Good)as(rv& ->).
assert(Gr:YdQ e hp(YsS Yml written)[auth_row written a;auth_row second b]).
{ apply(Yxd s e hp hp _ _ Group ltac:(lia)eq_refl eq_refl);reflexivity. }
destruct(Layout hp a b H Gr)as(dest&T&Ready&Peers).
assert(K:Ya e(strlit "key")key)by(unfold e,Ya;rewrite Loc;reflexivity).
assert(V:Ya e(strlit "value")val)by(unfold e,Ya;rewrite Loc;reflexivity).
destruct(YGG(w2n hp)e t _ M(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run Logic.I)as(top&Pt&Size).
destruct(YYQ e t _ M(ex_intro _ hp(conj H A))Run Logic.I)as(h&P&Al);rewrite Pt in P;injection P as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Size)|]]].
apply(Yxd e t hp top _ _ Gr(proj1 Size)D B).
intros row base n cell I Seg Inside;destruct(proj1(proj1 Gr row I))as(Base&Width&Wide&Contents).
destruct(Yhi e hp _ _ _ _ Contents Base Wide base n Seg)as(L&Len&Hi).
assert(Apart:Yaw(fun c k=>c=base/\k=n)dest)by(intros c k x m(-> & ->)Part;exact(Peers row I _ _ _ _ Seg Part)).
exact(Ykr e t hp dest key val rv Ready H Cap M T K V Run base n cell L Len Hi(proj1(Yfk _ _)Apart base n(conj eq_refl eq_refl))Inside).
Qed.
Theorem YfrG {F}(s t:state 64 F)xs body ls rt out written second:mapped s ->w2n written<=w2n second ->Yip s written second ->QJ.entry_call s(strlit "htab_set")xs body ls rt ->YfrE(set_locals ls(dec_clock s))written second ->evaluate(body,set_locals ls(dec_clock s))=(out,t) ->Yaf out ->Yip t written second.
Proof.
intros M Order(hp&a&b&H&A&Cap&Gr)Ent Layout E Good.
destruct(YfrF s t xs body ls rt out written second hp a b M Order H A Cap Gr Ent Layout E Good)as(top&Pt&Al&Size&Rows);exists top,a,b;auto.
Qed.
End QbKc.
Module QbKd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbIb QIw Qcp QQW QY Qdc QdK QjC Q9E QbIz QbJ0 QbJ1 QbJ7 QbKc QbHk Qb3h QxK Qnm Qkx Qo3 QaU Q0h QyG Qco QaS.
Definition account_query f:=existsb(fun k=>bool_decide(f=strlit k))["account_exists";"validate_authorization_checks";"get_pre_state_account";"get_account"].
Definition YfrH f:=bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "get_code") ||bool_decide(f=strlit "ws_get_account_optional").
Definition YfrI f:=arithmetic_reader 8 f||bool_decide(f=strlit "acct_empty")||YfrH f.
Fixpoint query_check(depth:nat)f:bool:=match depth with|O=>YfrI f|S d=>YfrI f||YeN Ylr(query_check d)(bodyof f)end.
Example YfrJ:forallb(query_check 5)(map strlit["account_exists";"validate_authorization_checks";"get_pre_state_account";"get_account"])=true.
Proof. vm_compute;reflexivity. Qed.
Definition YfrK {F} root(en:state 64 F)written second:=
(forall u,reached root en(Yi guestFn_htab_set)u ->YfrE u written second) /\
(forall u hp a b,reached root en(Yi guestFn_get_code)u ->Yo u hp ->YdQ u hp(YsS Yml written)[auth_row written a;auth_row second b] ->Yfmn u written second a b) /\
(forall u t hp cell out,reached root en YvP u ->Yip u written second ->Yo u hp ->w2n written<=w2n cell ->w2n cell+8<=w2n hp ->evaluate(YvP,u)=(out,t) ->Yaf out ->memory t cell=memory u cell).
Lemma YfrL:bodyof(strlit "acct_empty")=Yi guestFn_acct_empty.
Proof. vm_compute;reflexivity. Qed.
Lemma YfrM:bodyof(strlit "htab_set")=Yi guestFn_htab_set.
Proof. vm_compute;reflexivity. Qed.
Lemma YfrN:bodyof(strlit "get_code")=Yi guestFn_get_code.
Proof. vm_compute;reflexivity. Qed.
Lemma YfrO:bodyof(strlit "ws_get_account_optional")=Yi guestFn_ws_get_account_optional.
Proof. vm_compute;reflexivity. Qed.
Lemma YfrP {F}(e t:state 64 F)written second r:mapped e ->w2n written<=w2n second ->Yip e written second ->evaluate(Yi guestFn_acct_empty,e)=(r,t) ->Yaf r ->Yip t written second.
Proof.
intros Me Order Pe Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- pose proof Pe as(hp&a&d&H&A&Cap&_);destruct(Y1j(w2n hp)e t _ Me(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run Logic.I)as(top&Pt&Size);destruct(Y1i e t _ Me(ex_intro _ hp(conj H A))Run Logic.I)as(h&Ph&Al);rewrite Pt in Ph;injection Ph as<-;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Bt&_);exact(YuJ e t written second hp top Pe H Pt Al Size Dom Bt(fun a _ Hi=>YWv e t hp rv Me H Cap Run a ltac:(lia))Order).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcCu(strlit "EvmErr")err(Yi guestFn_acct_empty,e)t Run)as(label&ex&v&At& -> &_).
pose proof(YaU Y6d YoO dispatch_nonfee_closed(Yi guestFn_acct_empty)e(Raise(strlit "EvmErr")ex)v(proj1 Me)ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
Qed.
Lemma YfrQ {F}(e t:state 64 F)written second r:mapped e ->w2n written<=w2n second ->Yip e written second ->
(forall hp a d,Yo e hp ->YdQ e hp(YsS Yml written)[auth_row written a;auth_row second d] ->Yfmn e written second a d) ->evaluate(Yi guestFn_get_code,e)=(r,t) ->Yaf r ->Yip t written second.
Proof.
intros Me Order Pe Codes Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- destruct Pe as(hp&a&d&H&A&Cap&Gr).
exact(Yfmp e t hp written second a d rv Me Order H A Cap Gr(Codes hp a d H Gr)Run).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcCu(strlit "EvmErr")err(Yi guestFn_get_code,e)t Run)as(label&ex&v&At& -> &_).
pose proof(YaU Y6d YoO dispatch_nonfee_closed(Yi guestFn_get_code)e(Raise(strlit "EvmErr")ex)v(proj1 Me)ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
Qed.
End QbKd.
Module QbKe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qhv Qcp QbQ QaU Qnm Q0h Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qoy Qip QaI Qlx Qah Qac Qnq QN QJ Ql7 Qfh Qaf QvB QbE0 QbIa.
Import alist.
Import QbKc QbKd Qiw Qcl QjO Qgg Qc6 QbIT QbIO QaR QaW Qa9 Qbd QaH QaA Qax9 QaQ QU Qci Qao.
Definition YfrR:=[block_reads;Qgg.Ysw;transaction_code].
Definition YfrS(p:prog 64):=match p with|Call _ f args|DecCall _ _ f args _=>YIS f&&negb(existsb(fun k=>YcNa k args)YfrR)
|_=>false end.
Definition YfrT:=map strlit["account_exists";"validate_authorization_checks";"get_pre_state_account";"get_account"].
Definition YfrU:=Eval vm_compute in grow_preparation 14 YfrT.
Definition YfrV f:=existsb(fun k=>bool_decide(f=k))YfrU.
Definition YfrW f:=excludes_site YfrS YfrV(bodyof f) &&excludes_site(YhY YFT(fun _=>false))(fun _=>true)(bodyof f) &&negb(YFT(bodyof f)).
Example query_origin_quote:forallb(YaG YfrS YfrV)(functions guestAst)=true/\ forallb YfrW YfrT=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfrX {F} f(en v:state 64 F):account_query f=true ->code en=Yh ->reached(bodyof f)en(Yi guestFn_htab_set)v ->exists field holder tab key,List.In field YfrR/\YDU v field holder tab key.
Proof.
intros Q C At;unfold account_query in Q;apply existsb_exists in Q as(k&K&Eq);apply bool_decide_spec in Eq;subst f.
assert(In:List.In(strlit k)YfrT)by(now apply in_map).
pose proof(proj1(forallb_forall _ _)(proj2 query_origin_quote)_ In)as Checks.
unfold YfrW in Checks;repeat rewrite Bool.andb_true_iff in Checks;destruct Checks as((Exclude&NoParents) &Off).
apply Bool.negb_true_iff in Off.
destruct setter_incoming_checked as(Decl&Parents).
destruct(Yf2 YFT(fun _=>false)YIS Decl Parents(bodyof(strlit k))en v(Yi guestFn_htab_set)C NoParents Off At eq_refl)as(site&x&V&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaU _ _(proj1 query_origin_quote)_ _ _ _ C Exclude V)as Good.
assert(M:existsb(fun d=>YcNa d args)YfrR=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];change(negb(existsb(fun d=>YcNa d args)YfrR)=false)in Good;now apply Bool.negb_false_iff in Good. }
apply existsb_exists in M as(field&I&Arg);rewrite(YcNc _ _ Arg)in Enter.
destruct(YAl x field _ ls rt(YP _ _ C _ _ V)Enter)as(_&h&tab&key&Fields&_).
exists field,h,tab,key;auto.
Qed.
Definition YfrY {F}(en:state 64 F)written second:=forall hp a d,Yo en hp ->YdQ en hp(YsS Yml written)[auth_row written a;auth_row second d] ->exists bs tx msg fence first owns,Y7 en bs tx msg fence first owns/\
forall row,List.In row[auth_row written a;auth_row second d] ->forall c k,YZ row c k ->exists b n,owns b n/\w2n b<=w2n c/\w2n c+k<=w2n b+n.
Theorem YfrZ {F} f(en v:state 64 F)written second:account_query f=true ->code en=Yh ->reached(bodyof f)en(Yi guestFn_htab_set)v ->YfrY v written second ->YfrE v written second.
Proof.
intros Q C At Reg hp a d Heap Group.
destruct(Reg hp a d Heap Group)as(bs&tx&msg&fence&first&owns&Tables&Cover).
destruct(YfrX f en v Q C At)as(field&holder&tab&key&Member&Fields).
pose proof Tables as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&Ts&_).
assert(Slot:YeLu v bs tx msg tab/\Ya v(strlit "t")tab).
{ destruct Member as[<-|[<-|[<-|[]]]];destruct Fields as(G&Dom&Slot&T&_);split;try exact T.
- rewrite Bs in G;injection G as<-;exists bs,(block_rows++[YaF]),YaF;split;[auto|split;[apply List.in_or_app;right;now left|exact(conj Dom Slot)]].
- rewrite Ts in G;injection G as<-;exists tx,tx_rows,(Build_record_table 8 20 24 32);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- rewrite Ts in G;injection G as<-;exists tx,tx_rows,(Build_record_table 40 52 56 8);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]]. }
destruct Slot as(Slot&T).
destruct(Yfkm v bs tx msg fence first owns tab Tables Slot)as(h0&dest&H&_&Addr&Ready&Away).
unfold Yo in H,Heap;rewrite Heap in H;injection H as<-.
exists dest;split;[now rewrite Addr|split;[exact Ready|]].
intros row I c k x len Seg Part;destruct(Cover row I c k Seg)as(b&n&O&Low&High).
destruct(Away b n x len O Part);[left|right];lia.
Qed.
End QbKe.
Module QbKf.
Import Base.
Import words.
Import panSem.
Import string.
Import mlstring.
Import QU Qab Qaa Qaf QN.
Import finite_map.
Import QaI Qbh Qac Qaq Qd6 QHb QaR Qkm Qas Qbq Qcj Qb9 Qbs QaQ Qbd Qae QY QaH QbP Qb6C QJ QQ QG Qxz Qad Qa3 QaP.
Open Scope N_scope.
Import Qb7u QM3 QbKe QCc QbI8 QGM Qjn Qa3 Qd6 Qa9 QL8 QjH QbJ0.
 
Lemma Yfra {F}(s:state 64 F)hp bs tx msg fence first region X peers:Y7 s bs tx msg fence first region ->Yjy s bs tx msg region X ->Yo s hp ->(forall peer,List.In peer peers ->YaB s hp peer/\Yaw X peer) ->Y7 s bs tx msg fence first(Ym0 region peers).
Proof.
intros(h&os&fs&ws&Ptr&A&Cap&Bs&Tx&Fence&Msg&Top&Bg&Tg&Block&Fresh&Warm&Gr&ND&Bounds)Cover H Peers.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Gr)];intros row I;pose proof(proj1 Gr row I)as(R&Old).
split;[exact R|];intros c k b n[O|(peer&J&Seg)]Part;[exact(Old c k b n O Part)|].
destruct(Peers peer J)as((Low&_&Wide&Live) &Away).
destruct R as(L&_&Stride&Values).
destruct(Ycw s hp _ _ _ _ Values L Stride b n Part)as(_&Mn&Fit).
destruct(Yhi s hp _ _ _ _ Live Low Wide c k Seg)as(_&Mk&_).
assert(Sep:YV b n c k).
{ apply(Yf1S b c n k X);[lia|pose proof(w2n_lt hp);lia|lia| |intros p len O;exact(Away p len c k O Seg)].
intros a Cell;eapply(Cover hp os fs ws H Block Fresh Warm Gr);right;right;right;exists row,b,n;auto. }
destruct Sep;unfold YV;auto.
- intros b n[O|(peer&J&Seg)];[exact(Bounds b n O)|].
destruct(proj1(Peers peer J))as(L&_&W&Contents).
exact(Yhi s hp _ _ _ _ Contents L W b n Seg).
Qed.
Theorem Yfrb {F}(s:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s extra ->forall hp a d,Yo s hp ->YdQ s hp(YsS Yml written)[auth_row written a;auth_row second d] ->Y7 s bs tx msg fence first(Ym0 owns[auth_row written a;auth_row second d]).
Proof.
intros(h&a0&d0&X&H&A&Cap&Group&Bounds&Below&Cover&Scan&_)hp a d Ptr Pair.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Same:forall p q,YaB s hp p ->YaB s hp q ->Yx p=Yx q ->p=q).
{ intros p q P Q;exact(Ya8 s hp hp p q(YaQ _ _ _ P)(YaQ _ _ _ Q)). }
pose proof(Same _ _(proj1(proj1 Group _(or_introl eq_refl))) (proj1(proj1 Pair _(or_introl eq_refl)))eq_refl)as E.
pose proof(Same _ _(proj1(proj1 Group _(or_intror(or_introl eq_refl)))) (proj1(proj1 Pair _(or_intror(or_introl eq_refl))))eq_refl)as D.
rewrite E,D in Group.
apply(Yfra s hp bs tx msg fence first owns X _(proj1 Scan)Cover Ptr).
intros peer I;destruct(proj1 Group peer I)as(R&Apart);split;[exact R|].
intros c k b len O Seg;exact(Apart c k b len(or_introl O)Seg).
Qed.
Lemma Yfrc {F}(s:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s extra ->YfrY s written second.
Proof.
intros Layout hp a d Ptr Pair;exists bs,tx,msg,fence,first,(Ym0 owns[auth_row written a;auth_row second d]);split.
- exact(Yfrb s written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair).
- intros peer I c k Seg;exists c,k;split;[right;exists peer;auto|lia].
Qed.
Lemma Yfrd {F}(s:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)buf size len:Y7 s bs tx msg fence first owns ->owns buf size ->24<=len<=size ->Y7 s bs tx msg fence first(fun b n=>owns b n \/(b=buf/\n=len)).
Proof.
intros(h&os&fs&ws&Ptr&A&Cap&Bs&Tx&Fence&Msg&Top&Bg&Tg&Block&Fresh&Warm&Gr&ND&Bounds)Own Fit.
exists h,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Gr)];intros row I;destruct(proj1 Gr row I)as(R&Away);split;[exact R|].
intros b n c k[O|(-> & ->)]Seg;[exact(Away b n c k O Seg)|].
specialize(Away buf size c k Own Seg);unfold YV in*;lia.
- intros b n[O|(-> & ->)];[exact(Bounds b n O)|specialize(Bounds buf size Own);lia].
Qed.
End QbKf.
Module QbKg.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIO QbIN QbID QbI5 QbI6 QtK QbIC QcR Qm8 SiteEm SiteTracker Qci QJ Qao Qaf QG QQ QT QN Qab QmI Qd0.
Open Scope N_scope.
Local Opaque evaluate.
Import QbIP QbIS QaxA QaxB Qcl Qax Qam QiA Qaa.
Import Qak Qeq QbIX QbIR Qvd QaR QbIU Qnq Qab Qae.
Definition account_mark(p:prog 64):=match p with|panLang.Call _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_)
|DecCall _ _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_)_=>bool_decide(f=strlit "htab_set")&&((bool_decide(g=strlit "bs")&&bool_decide(off=n2w 72))||
(bool_decide(g=strlit "ts")&&bool_decide(off=n2w 8)))
|_=>false end.
Definition Yfre:=map strlit["record_pre_state_read";"get_account_optional";"get_pre_state_account_optional"].
Definition Yfrf(p:prog 64):=match p with|Seq(Call(Some(_,None))_ _)tail=>forallb(fun x=>negb(account_mark x))(subs tail)
|_=>false end.
Example account_mark_owners:forallb(fun p=>negb(account_mark p))(subs Yct)=true/\
forallb(fun g=>existsb(fun k=>bool_decide(g=k))Yfre||forallb(fun p=>negb(account_mark p))(subs(bodyof g)))YPb=true/\
forallb(fun g=>Yfrf(bodyof g))Yfre=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfrg {F} p(e u:state 64 F)site:Yfrf p=true ->lreach p e site u ->account_mark site=true ->u=e.
Proof.
destruct p;try discriminate;destruct p1;try discriminate.
lazymatch goal with o:option _|- _=>destruct o as[[dst catch]|];try discriminate;destruct catch;try discriminate end.
intros Check Path Hit;destruct(lreach_seq _ _ _ _ _ Path)as[(-> & ->)|[First|(v&Run&Tail)]];[discriminate| |].
- exact(proj2(YFC _ _ _ _ _ _ First)).
- pose proof(proj1(forallb_forall _ _)Check _(lreach_sub _ _ _ _ Tail))as Bad.
change(negb(account_mark site)=true)in Bad;rewrite Hit in Bad;discriminate.
Qed.
Theorem Yfrh {F}(en s:state 64 F)site:code en=Yh ->reached Yct en site s ->account_mark site=true ->exists g,In g Yfre/\reached Yct en(bodyof g)s.
Proof.
intros C Visit Mark;destruct account_mark_owners as(No&Class&Heads);destruct delegation_update_scope as(A&B&_).
pose(YfkZ:=fun f I=>Yru f YPb(proj1(forallb_forall _ _)A f I)).
pose(child_member:=fun g f Ig I=>Yru f YPb(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig)f I)).
destruct(YNo _ _ _ _ Visit)as[L|(p&u&g&xs&b&ls&sh&Prior&Here&Enter&L)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as Bad;change(negb(account_mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g YPb).
{ destruct(Ydjx Yct en YPb C YfkZ child_member _ _ Prior)as[P|(f&If&Ip)].
- exact(YfkZ g(YKc _ _ _ _(lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(YKc _ _ _ _ Ip Here)). }
pose proof(YbN _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _(YP _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+apply existsb_exists in K as(g' &Ig' &Eq);apply bool_decide_spec in Eq;subst g'.
pose proof(proj1(forallb_forall _ _)Heads g Ig')as Head;subst b.
pose proof(Yfrg _ _ _ _ Head L Mark)as ->;exists g;auto.
+subst b;pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ L))as Bad;change(negb(account_mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End QbKg.
Module QbKh.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbi QbI5 QbI8 QbKg QbKd QtK Q2B QaT Qax Qaf QJ QN QT Qci SiteTracker.
Definition Yfri(p:prog 64):=match p with|Dec a _ _(Dec n _ _(Dec i _ _ _))=>bool_decide(a=strlit "auths") &&bool_decide(n=strlit "n") &&bool_decide(i=strlit "i")
|_=>false end.
Definition reader_entry(p:prog 64):=match p with|Seq a _=>account_mark a|DecCall x _ f[Var Local k;Var Global empty;Const _]_=>bool_decide(x=strlit "eq") &&bool_decide(f=strlit "memeq") &&bool_decide(k=strlit "code_hash") &&bool_decide(empty=strlit "empty_code_hash")
|_=>false end.
Definition Yfrj:=Eval vm_compute in fwd_iter 24(map strlit["htab_new";"htab_set";"u256_is_zero"]).
Definition Yfrk f:=existsb(fun k=>bool_decide(f=k))Yfrj.
Example reader_gate_checks:forallb(cut_entry Yfri reader_entry Yfrk)(functions guestAst)=true/\
Yfc Yfri reader_entry Yfrk Yct=true/\
forallb(fun g=>negb(Yfc Yfri reader_entry Yfrk(bodyof g)))Yfre=true/\
Yfc Yfri reader_entry Yfrk(Yi guestFn_get_code)=false/\
forallb(YaG Yfri YfjS)(functions guestAst)=true/\
filter Yfri(subs Yct)=[Yjz].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfrl {F}(en s:state 64 F)body:code en=Yh ->reached Yct en body s ->
((exists g,In g Yfre/\body=bodyof g) \/body=Yi guestFn_get_code) ->exists gate,lreach Yct en Yjz gate/\reached Yjz gate body s.
Proof.
intros C Visit Reader;destruct reader_gate_checks as(Closed&Init&Acct&Get&Lex&Unique).
assert(Bad:Yfc Yfri reader_entry Yfrk body=false).
{ destruct Reader as[(g&I& ->)| ->];[|exact Get].
apply negb_true_iff;exact(proj1(forallb_forall _ _)Acct g I). }
destruct(Yfo _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q&gate&On&Pre&Post).
pose proof(YfjT Yfri en gate q Lex C Pre On)as Path.
assert(InQ:In q(filter Yfri(subs Yct))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact On]. }
rewrite Unique in InQ;destruct InQ as[<-|[]];exists gate;auto.
Qed.
End QbKh.
Module QbKi.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QtI Q5O Qao QU Qd0 Qeq Qbc Qab Q0O Qah Qbe QJ Qaf QN QT SiteTracker Qci Qor QMS QdI Qam Qeb QsL Qaa QQ Qbb Qae QaC Qaw QbQ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst arithmetic_reader arithmetic_read_only.
Lemma Yfrm {F} mark allow target(u:state 64 F)p s:
@read_env F allow ->caller_path mark target u p s ->find_read_prefix allow mark p=Some target ->code s=Yh ->Yy u=Yy s.
Proof.
intros Readers Path;induction Path;intros Found C;[reflexivity| | |];cbn[find_read_prefix]in Found;rewrite H in Found;try discriminate Found.
- destruct(arithmetic_read_only allow a)eqn:Read in Found;[|discriminate Found].
rewrite(IHPath Found(eq_trans(evaluate_code_invariant _ _ _ _ H0)C)).
exact(Ydq _ Readers a Read _ _ _ C H0).
- destruct(allow f)eqn:Read in Found;[|discriminate Found].
assert(Cmid:code mid=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ H1);exact C).
rewrite(IHPath Found Cmid);destruct H0 as(vs&Args&Lookup&Tick);rewrite C in Lookup.
exact(Readers f Read _ _ _ _ Lookup(set_locals ls(dec_clock s))_ _ C H1).
Qed.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Example code_mark_scope:first_mark_before_call Ycw3(strlit "htab_set")getcode=Some Ycw4/\
allcalls(strlit "htab_set")YIy=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yfrn {F}(s u:state 64 F)q args buf:mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->lreach getcode s q u ->YN q(strlit "htab_set")args ->q=YdZ 40 "k" /\Ya u(strlit "k")buf/\globals u=globals s/\
memaddrs u=memaddrs s/\be u=be s/\YdH s u(w2n buf)52.
Proof.
intros M Buf Fit At Here.
destruct(Yyn _ _ _ _ _ _ _ _(proj1 code_mark_scope)At Here)as(en&Path&Tail).
pose proof(Yfrm _ _ _ _ _ _(YbV 8)Path(proj1 get_code_read_prefix)(proj1 M))as Data.
pose proof(Yc2 _ _ _ _(proj1 M)(YCJ _ _ _ _ _ Path))as C.
rewrite(proj1 code_insert_suffix)in Tail.
destruct(Yl0 _ _ _ _ _ _ _ _ Tail)as[(-> &_)|(b&ls&rt&val&z&En&E&Sh&Rest)].
{ destruct Here as[Bad _];discriminate Bad. }
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> &_)|[Hit|(mid&_&Wrong)]];[contradiction| |].
2:{ pose proof(YfF _ _ _ _ _ _ Wrong Here)as Bad;rewrite(proj2 code_mark_scope)in Bad;contradiction. }
apply YFC in Hit as(-> & ->).
destruct En as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Lookup)as ->.
set(mk:=set_locals ls(dec_clock en))in*.
assert(Sk:FLOOKUP(globals mk)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite(f_equal snd Data:globals en=globals s);exact Buf).
pose proof(YQh mk z buf val C Sk Fit E)as ->.
destruct(Yjw mk z buf _ C Sk Fit E)as(G&W).
split;[reflexivity|split;[apply YaS|split]].
- change(globals z=globals s);rewrite G;exact(f_equal snd Data).
- split;[exact(eq_trans(proj2(path_mapped _ _ _ _ M(Yac _ _ _ _ At)))(eq_sym(proj2 M)))|split].
+exact(QsL.reached_byte_order _ _ _ _(Yac _ _ _ _ At)).
+intros a Away;change(memory z a=memory s a);rewrite(W a Away);change(memory en a=memory s a);now rewrite(f_equal fst Data:memory en=memory s).
Qed.
End QbKi.
Module QbKj.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qts Qb7 Qa7 Qbi QeL QaT Qc9 Qag QG Qaf QJ QQ QT QN Qaa Qao Qaz Qbv.
Open Scope N_scope.
Local Opaque evaluate.
Example destroy_requires_initialization:Yfc Yd4 ProofBatch0087.Qts.Y1D
ProofBatch0087.Qts.Yfjn(Yi guestFn_destroy_storage)=false.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfro input ctxt s0 k en bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_destroy_storage)en ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->forall p u,reached(Yi guestFn_destroy_storage)en p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)).
Proof.
intros D start Root G p u Within.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _ C Good destroy_requires_initialization Root)as(q&st&Q&At&Path).
pose proof(Yc4 Yd4 _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base&BG&Key).
pose proof(YP _ _ C _ _ At)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Path)),BG in G;injection G as<-.
rewrite(proj2(Yal _ _ Keeps _ _ _ _ Cs Stable(Yn _ _ _ _ _ _ Path Within)));exact Key.
Qed.
End QbKj.
Module QEy.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbKj Qts Qb7 Qa7 Qbi QeL QaT Qc9 Qag QG Qaf QJ QQ QT QN Qaa Qao Qaz Qbv Qc4 Qdx QbBm QbBn QaD QeH Qav Qaj QaI Qad.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YCy input ctxt s0 k st p u bs tx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yeo st ->reached Yeo st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->exists log,w2n(YE bs)+64<=w2n log/\w2n log+YJ<=w2n tx/\
FLOOKUP(globals st)(strlit "journal")=Some(ValWord log).
Proof.
intros D start Init At B T Positive.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Init)as C.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)At)),BG in B;injection B as<-.
destruct(YAU start st M(Yae _ _ _ D)Init)as(buf&log&stop& (Buf&J&Cap&Pt) &Pre&Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as<-.
assert(Floor:YjJ(Yky(w2n log+YJ))st)by(exists stop;exact(conj Pt Size)).
destruct(YfJw st _ C Floor(YfK0 input ctxt s0 k st D Init)_ _ At)as(w&W&Bound).
rewrite T in W;injection W as<-;exists log;split;[exact Pre|split;[|exact J]].
destruct Bound as[->|Ok];[change(w2n block+80<=0)in Positive;lia|exact Ok].
Qed.
End QEy.
Module QbKk.
Import Base.
Import Ast.
Import QbJa Qbi Qts.
Example written_after_initialization:Yfc Yd4 ProofBatch0087.Qts.Y1D ProofBatch0087.Qts.Yfjn YfoW=false.
Proof. vm_compute;reflexivity. Qed.
End QbKk.
Module QbKl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbT Qag Qax QaT QcG Qa7 Qbi QQ Qaf QJ Qaa QG Qbv Qc1 QeL Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yh.
Import lemmas.
Import alignment.
Import QbJa QbI3 QVw QM3 QbKf QbKe QCc QGM QbI8 Qjn QbJ0 QtK QEy QgJ QaR QaD QeH Qc4 Qdx Qav Qaj Qaz Qcl Qb7 Qc9 Qts SiteTracker QcG QQ Qa6 QaA Qaq Qas Qar.
Import QbKk QU Qd0 Qad Qao.
Local Opaque evaluate Yh guestAst Yfc YfjG.
Theorem Yfrp {F}(start en gate:state 64 F)written:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct en ->lreach Yct en Yjz gate ->Ya gate(strlit "written")written ->exists st key log,reached QG.entry_call start Yeo st/\
reached Yeo st Yjz gate/\ FLOOKUP(globals st)sk_key=Some(ValWord key) /\FLOOKUP(globals st)(strlit "journal")=Some(ValWord log) /\w2n key+64<=w2n log/\w2n log+YJ<=w2n written.
Proof.
intros M Base Root Prefix W;destruct(YfoX start en gate written M Base Root Prefix W)as(pre&At&H&Rest).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good written_after_initialization At)as(q&st&Q&Visit&Path).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YAU start st M Base Visit)as(key&log&stop& (Buf&J&Cap&Top) &Gap&Size).
assert(Floor:YjJ(Yky(w2n log+YJ))st)by(exists stop;auto).
destruct constructor_heap_checks as(Writers&_).
destruct(Yph YfjG Yeo st pre YfoW(w2n log+YJ)Writers(YP _ _(proj1 M)_ _ Visit)(proj1(proj2 initialized_tail_checked))Floor Path ltac:(vm_compute;reflexivity))as(hp&Ptr&Bound&_).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
exists st,key,log;exact(conj Visit(conj(Yn _ _ _ _ _ _ Path Rest)(conj Buf(conj J(conj Gap Bound))))).
Qed.
Theorem Yfrq input ctxt s0 k en gate written p u bs tx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yct en ->lreach Yct en Yjz gate ->Ya gate(strlit "written")written ->reached Yjz gate p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) /\w2n(YE bs)+64<=w2n written/\w2n(YE bs)+64<=w2n tx.
Proof.
intros D start Root Prefix W Here Bs Ts Positive.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
destruct(Yfrp start en gate written M(Qav.Yae _ _ _ D)Root Prefix W)as(st&key&log&Visit&Path&Buf&J&Gap&Fit).
pose proof(Yn _ _ _ _ _ _ Path Here)as Full.
destruct(YCy input ctxt s0 k st p u bs tx D Visit Full Bs Ts Positive)as(j&Lo&Hi&_).
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(base&BG&Key).
rewrite Key in Buf;injection Buf as<-.
pose proof(YP _ _(proj1 M)_ _ Visit)as C.
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Full)),BG in Bs;injection Bs as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
rewrite(proj2(Yal _ _ Keeps _ _ _ _ C Stable Full));split;[exact Key|lia].
Qed.
Definition Yfrr {F}(s:state 64 F)written second a d:=exists bs tx msg fence first owns,Y7 s bs tx msg fence first owns/\
(exists bytes,52<=bytes/\owns(YE bs)bytes) /\
forall row,List.In row[auth_row written a;auth_row second d] ->forall c k,YZ row c k ->exists b n,owns b n/\w2n b<=w2n c/\w2n c+k<=w2n b+n.
Theorem Yfrs input ctxt s0 k en gate written second p u a d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yct en ->lreach Yct en Yjz gate ->Ya gate(strlit "written")written ->reached Yjz gate p u ->Yfrr u written second a d ->Yfmn u written second a d.
Proof.
intros D start Root Prefix W Here(bs&tx&msg&fence&first&owns&Tables& (bytes&Len&Buf) &Cover).
pose proof Tables as(h&os&fs&ws&_&_&_&Pos&_&_&_&_&B&T&_).
destruct(Yfrq input ctxt s0 k en gate written p u bs tx D Root Prefix W Here B T Pos)as(Sk&Old&Before).
set(addr:=YE bs).
exists bs,tx,msg,fence,first,(fun b n=>owns b n \/(b=addr/\n=52)),addr.
split;[exact(Yfrd u bs tx msg fence first owns addr bytes 52 Tables Buf ltac:(lia))|].
split;[exact Sk|split;[unfold addr;lia|split;[unfold addr;lia|split;[right;auto|]]]].
intros peer I c width Seg;destruct(Cover peer I c width Seg)as(b&n&O&Lo&Hi);exists b,n;auto.
Qed.
End QbKl.
Module QbKm.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QtI Qd0 Qeq Qbc Qab Q0O Qah Qbe QJ Qaf QN QT SiteTracker Qci Qor QMS QdI Qam Qeb QsL Qaa QQ Qbb Qae QaC Qaw QbQ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst arithmetic_reader arithmetic_read_only.
Import Qnq QbKi Qas QoX QbI2 Qao Q5O QaR Ql7 Qae QmI QaI QaW Qbq QAe QbT Qoy QZ Qaq Qak QY QaH Qab QaQ QU Qad Qb1 Qbo Qa9 QWY Qar QbF.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QgK QRu Qd6 Qaz Qjn QGM QbA Qdc QCc QIw QbKE QbKl QbKe QbJ0.
Lemma Yfrt {F}(s t:state 64 F)bs tx msg fence first owns bytes:Y7 s bs tx msg fence first owns ->owns(YE bs)bytes ->52<=bytes ->w2n(YE bs)+52<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n(YE bs))52 ->Y7 t bs tx msg fence first owns.
Proof.
intros Tabs O Len Gap G D B W;pose proof Tabs as(hp&os&fs&ws&H&A&Cap&Bs&Tx&Fence&Msg&Bound&_).
pose proof(YlR bs ltac:(lia))as KLow.
destruct(Yzp s bs tx msg fence first hp owns Tabs H)as(old&fresh&warm&_&_&_&Group&Frame).
apply(Frame t hp);try solve[unfold Yo;now rewrite G|exact A|lia|now rewrite G|exact D|exact B].
intros a Cell;apply W;destruct Cell as[Old|[New|[Mslot|(r&b&n&I&Seg&Word)]]].
- left;unfold YB in Old;lia.
- right;unfold YB in New;lia.
- right;unfold YB in Mslot;lia.
- pose proof(proj2(proj1 Group r I)_ _ _ _ O Seg)as Apart.
unfold YB in Word;unfold YV in Apart;lia.
Qed.
Lemma Yfru {F}(s u:state 64 F)ls q xs hp written second a d buf:mapped s ->w2n written<=w2n second ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n written ->lreach getcode s q u ->YN q(strlit "htab_set")xs ->let e:=set_locals ls(dec_clock u)in Yo e hp ->YdQ e hp(YsS Yml written)[auth_row written a;auth_row second d] ->Yo s hp/\YdQ s hp(YsS Yml written)[auth_row written a;auth_row second d].
Proof.
intros M Order Sk End Lex Call e H Group.
destruct(Yfrn s u q xs buf M Sk ltac:(pose proof(w2n_lt written);lia)Lex Call)as(_&_&G&D&B&W).
split;[unfold Yo in*;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in H;now rewrite G in H|].
apply(Yxd e s hp hp _ _ Group(N.le_refl _) (eq_sym D)(eq_sym B)).
intros row c n cell I Seg Inside;pose proof(proj1(Yde e hp row c n(proj1(proj1 Group row I))Seg))as Low.
symmetry;apply W;right;unfold YB in Inside;destruct I as[<-|[<-|[]]];cbn[auth_row Yx]in Low;lia.
Qed.
End QbKm.
Module QbKn.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIO QbIN QbID QbI5 QbI6 QtK QbIC QcR Qm8 SiteEm SiteTracker Qci QJ Qao Qaf QG QQ QT QN Qab QmI Qd0.
Open Scope N_scope.
Local Opaque evaluate.
Import QbIP QbIS QaxA QaxB Qcl Qax Qam QiA Qaa.
Import Qak.
Definition Yfrv(p:prog 64):=match p with|panLang.Call _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_)
|DecCall _ _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_)_=>bool_decide(f=strlit "htab_set")&&bool_decide(g=strlit "ts")&&bool_decide(off=n2w 40)
|_=>false end.
Example delegated_code_check:forallb(fun p=>negb(Yfrv p))(subs Yct)=true/\
forallb(fun g=>bool_decide(g=strlit "get_code") ||forallb(fun p=>negb(Yfrv p))(subs(bodyof g)))YPb=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yfrw {F} mark(en s:state 64 F)site:forallb(fun p=>negb(mark p))(subs Yct)=true ->forallb(fun g=>bool_decide(g=strlit "get_code") ||forallb(fun p=>negb(mark p))(subs(bodyof g)))YPb=true ->code en=Yh ->reached Yct en site s ->mark site=true ->exists u,reached Yct en(Yi guestFn_get_code)u/\ lreach(Yi guestFn_get_code)u site s.
Proof.
intros No Class C Visit Mark;destruct delegation_update_scope as(A&B&_).
pose(YfkZ:=fun f I=>Yru f YPb(proj1(forallb_forall _ _)A f I)).
pose(child_member:=fun g f Ig I=>Yru f YPb(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig)f I)).
destruct(YNo _ _ _ _ Visit)as[L|(p&u&g&xs&b&ls&sh&Prior&Here&Enter&L)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g YPb).
{ destruct(Ydjx Yct en YPb C YfkZ child_member _ _ Prior)as[P|(f&If&Ip)].
- exact(YfkZ g(YKc _ _ _ _(lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(YKc _ _ _ _ Ip Here)). }
pose proof(YbN _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _(YP _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+apply bool_decide_spec in K;subst g;exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+subst b;pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End QbKn.
Module QbKo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QYO Qbu QdN Qah Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.
Import QOv QgI Qbe QcD QN QT QaV Qbn QaU QcR Qbg Qam.
Local Opaque evaluate Yh guestAst.
Import QtK QO0 QU QY.
Import QpQ SiteTracker.
Import Q18 Qci Q1u QbIy QCc QbIf Qae Qad Qas Qao.
Definition Yfrx(f:funname):=existsb(fun g=>bool_decide(f=g))(map strlit["recover_authority";"warm_address";"validate_authorization_checks"]).
Example selector_end_quote:YeN Ylr Yfrx YC7=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfry {F}(s chosen:state 64 F)written second tab key:mapped s ->Yip s written second ->(tab=written \/tab=second) ->Ya s(strlit "authority")(n2w 0) ->evaluate(YC7,s)=(None,chosen) ->Ya chosen(strlit "authority")key ->key<>n2w 0 ->Yxb chosen tab=Yxb s tab ->Yxb chosen tab<=w2n key.
Proof.
intros M(hp&a&b&Ptr&A&Cap&Pair)Table Zero Run K NZ Frame.
destruct(Yfmh s chosen key M Zero Run K NZ)as(ls&z&_&_&Recover&_).
assert(Nonzero:ValWord key<>ValWord(n2w 0))by(intros Eq;injection Eq as Eq;contradiction).
destruct(YfY5(set_locals ls(dec_clock s))z hp _ M Ptr A Cap Recover Nonzero)as(Eq&_);injection Eq as Eq;subst key.
rewrite Frame;destruct Table as[->| ->].
- exact(YflM s hp(auth_row written a)(proj1(proj1 Pair _(or_introl eq_refl)))).
- exact(YflM s hp(auth_row second b)(proj1(proj1 Pair _(or_intror(or_introl eq_refl))))).
Qed.
End QbKo.
Module QbKp.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QdN Qbu Qah QpQ Qao Qci Qeq SiteTracker QN QJ Qaf Qbn QaU QhC QbIe QbIy QgI.
Section Prefix.
Variables(mark leaf:prog 64->bool)(callee:funname->bool).
Definition Yfrz(p:prog 64):=existsb mark(subs p).
Fixpoint before_setter(p:prog 64):bool:=if Yfrz p then match p with|Dec _ _ _ a=>before_setter a|DecCall _ _ f _ a=>negb(mark p) &&callee f&&before_setter a|Seq a b=>before_setter a&&before_setter b&&(negb(Yfrz b)||(negb(Yfrz a) &&YeN leaf callee a))
|If _ a b=>before_setter a&&before_setter b|Call(Some(_,None))_ _=>true|_=>false end else true.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall x y,Yy y=Yy x ->P x ->P y.
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0063.QhC.YwE root start P p.
Hypothesis calls:forall p f xs,mark p=false ->callee f=true ->YN p f xs ->Yhn root start P p f xs.
Lemma Yfs0 p s q(u:state 64 F):lreach p s q u ->mark q=true ->Yfrz p=true.
Proof. intros R Hit;apply existsb_exists;exists q;split;[exact(lreach_sub _ _ _ _ R)|exact Hit]. Qed.
Theorem Yfs1 p:before_setter p=true ->forall s q u,lreach root start p s ->P s ->lreach p s q u ->mark q=true ->P u.
Proof.
induction p;intros Check st q u At Live Path Hit;pose proof(Yfs0 _ _ _ _ Path Hit)as Seen;cbn[before_setter]in Check;rewrite Seen in Check;try discriminate Check;destruct(lreach_first _ _ _ _ Path)as[(_& ->)|(v&z&Step&Rest)];try exact Live;pose proof(lrs _ _ _ _ _ _ At Step)as Next.
- inversion Step;subst;eapply IHp;[exact Check|exact Next|exact(same st(set_var m val st)eq_refl Live)|exact Rest|exact Hit].
- repeat rewrite andb_true_iff in Check;destruct Check as((L&R) &Pre);inversion Step;subst.
+eapply IHp1;eassumption.
+pose proof(Yfs0 _ _ _ _ Rest Hit)as InR;rewrite InR in Pre;cbn in Pre.
eapply IHp2;[exact R|exact Next| |exact Rest|exact Hit].
apply andb_true_iff in Pre as(Absent&Full);apply negb_true_iff in Absent.
assert(Left:lreach root start p1 st)by(eapply lrs;[exact At|apply l_seql]).
refine(YevR p1 st P same leaf callee _ _ p1 Full st None _(lr0 _ _)Live _ Logic.I);[| |assumption].
*intros node Ok x o endp Local;exact(leaves node Ok x o endp(Yp0 _ _ _ _ _ _ Left Local)).
*intros node f xs Ok Here x body ls rt o endp Local.
assert(Off:mark node=false)by(destruct(mark node)eqn:Test;[pose proof(Yfs0 _ _ _ _ Local Test);congruence|reflexivity]).
exact(calls node f xs Off Ok Here x body ls rt o endp(Yp0 _ _ _ _ _ _ Left Local)).
- apply andb_true_iff in Check as(L&R);inversion Step;subst;match type of Rest with lreach(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst[h|]]|];try discriminate;inversion Step.
- repeat rewrite andb_true_iff in Check;destruct Check as((Off&C) &B);apply negb_true_iff in Off;inversion Step;subst.
eapply IHp;[exact B|exact Next| |exact Rest|exact Hit].
lazymatch type of At with lreach _ _ ?site _=>lazymatch goal with E:QJ.entry_call st ?f ?xs ?body ?ls ?rt,Bdy:evaluate(_,_)=(Some(panSem.Return ?rv),?fin) |- P ?dst=>exact(same fin dst eq_refl(calls site f xs Off C(conj eq_refl eq_refl)st body ls rt _ fin At Live E Bdy Logic.I))end end.
Qed.
End Prefix.
Definition Yfs2(name:mlstring)(p:prog 64):=match p with|Call _ f(Var Local k::_)|DecCall _ _ f(Var Local k::_)_=>bool_decide(f=strlit "htab_set") &&bool_decide(k=name)
|_=>false end.
Definition Yfs3(f:funname):=existsb(fun n=>bool_decide(f=n))
(map strlit["account_exists";"charge_state_gas";"charge_gas";"htab_has"]).
Definition Yfs4(f:funname):=Yfs3 f||existsb(fun n=>bool_decide(f=n))
(map strlit["htab_set";"get_pre_state_account";"get_code";"is_valid_delegation";"memeq"]).
Example authority_setter_prefixes:before_setter(Yfs2(strlit "written"))Ylr Yfs3 YiA=true/\
before_setter(Yfs2(strlit "set_for"))Ylr Yfs4 YiA=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QbKo QbIf QCc QY Qbe QQ Qab Qaa Qao QcD QU QO0 Qd0.
Open Scope N_scope.
End QbKp.
Module QbKq.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIO QbIN QbID QbI5 QbI6 QtK QbIC QcR Qm8 SiteEm SiteTracker Qci QJ Qao Qaf QG QQ QT QN Qab QmI Qd0.
Open Scope N_scope.
Local Opaque evaluate.
Import QbIP QbIS QaxA QaxB Qcl Qax Qam QiA Qaa.
Import Qak Qeq QbIX QbIR Qvd QaR QbIU Qnq Qab Qae QbKg QbKn QbKe QbKd Qgg Qiw Qcl QbKp.
Definition read_mark(p:prog 64):=account_mark p||Yfrv p.
Definition Yfs5 g:=existsb(fun k=>bool_decide(g=k))Yfre||bool_decide(g=strlit "get_code").
Example query_mark_declarations:forallb(YqQ(Yfrz read_mark)Yfs5)(functions guestAst)=true/\
forallb(fun g=>negb(Yfrz read_mark(bodyof g)))YfrT=true/\
forallb(fun g=>forallb(fun p=>negb(Yfrv p))(subs(bodyof g)))Yfre=true/\
forallb(fun p=>negb(account_mark p))(subs(Yi guestFn_get_code))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfs6 {F} root(e s:state 64 F)q:Yfrz read_mark root=false ->code e=Yh ->reached root e q s ->read_mark q=true ->
(exists g,In g Yfre/\reached root e(bodyof g)s) \/exists getter,reached root e(Yi guestFn_get_code)getter/\lreach(Yi guestFn_get_code)getter q s.
Proof.
intros Off C At Mark;destruct query_mark_declarations as(Decl&_&Readers&Code).
assert(Has:forall p z,lreach p z q s ->Yfrz read_mark p=true).
{ intros p z Path;apply existsb_exists;exists q;split;[exact(lreach_sub _ _ _ _ Path)|exact Mark]. }
destruct(YNo _ _ _ _ At)as[L|(node&u&g&xs&b&ls&rt&Prior&Here&Enter&L)].
{ pose proof(Has _ _ L)as On;rewrite Off in On;discriminate On. }
pose proof(YP _ _ C _ _ Prior)as Cu.
pose proof(Yb2W(Yfrz read_mark)Yfs5 Decl _ _ _ _ _ _ Cu Enter(Has _ _ L))as Name.
pose proof(entry_body _ _ _ _ _ _ Cu Enter)as Body.
pose proof(YbN _ _ _ _ _ _ _ _ _ Prior Here Enter)as Visit;subst b.
unfold Yfs5 in Name;apply orb_true_iff in Name as[Acct|Lookup].
- apply existsb_exists in Acct as(k&I&Eq);apply bool_decide_spec in Eq;subst k.
pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Readers _ I)_(lreach_sub _ _ _ _ L))as No.
assert(M:account_mark q=true)by(unfold read_mark in Mark;change(negb(Yfrv q)=true)in No;apply negb_true_iff in No;rewrite No,orb_false_r in Mark;exact Mark).
pose proof(proj1(forallb_forall _ _)(proj2(proj2 account_mark_owners))_ I)as Head.
pose proof(Yfrg _ _ _ _ Head L M)as ->;left;exists g;auto.
- apply bool_decide_spec in Lookup;subst g;right;exists(set_locals ls(dec_clock u));auto.
Qed.
Lemma Yfs7 site args:YN site(strlit "htab_set")args ->existsb(fun d=>YcNa d args)YfrR=true ->read_mark site=true.
Proof.
intros Here Fields;apply existsb_exists in Fields as(field&Fld&Match).
rewrite(YcNc _ _ Match)in Here;destruct Fld as[<-|[<-|[<-|[]]]];destruct site;try contradiction;destruct Here as[-> ->];reflexivity.
Qed.
Lemma Yfs8 site args:YN site(strlit "htab_set")args ->YfrS site=false ->existsb(fun d=>YcNa d args)YfrR=true.
Proof.
intros Here Good;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];change(negb(existsb(fun d=>YcNa d args)YfrR)=false)in Good;now apply Bool.negb_false_iff in Good.
Qed.
Lemma Yfs9 {F} (root:prog 64)(e v:state 64 F):excludes_site YfrS YfrV root=true ->excludes_site(YhY YFT(fun _=>false))(fun _=>true)root=true ->YFT root=false ->Yfrz read_mark root=false ->code e=Yh ->reached root e(Yi guestFn_htab_set)v ->exists q u args ls,(reached root e q u/\YN q(strlit "htab_set")args/\v=set_locals ls(dec_clock u)) /\
((exists g,In g Yfre/\reached root e(bodyof g)u) \/exists getter,reached root e(Yi guestFn_get_code)getter/\lreach(Yi guestFn_get_code)getter q u).
Proof.
intros Exclude NoParents Off No C At;destruct setter_incoming_checked as(Decl&Parents).
destruct(Yf2 YFT(fun _=>false)YIS Decl Parents root e v(Yi guestFn_htab_set)C NoParents Off At eq_refl)as(site&x&V&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaU _ _(proj1 query_origin_quote)_ _ _ _ C Exclude V)as Good.
assert(M:existsb(fun d=>YcNa d args)YfrR=true).
{ exact(Yfs8 site args Here Good). }
exists site,x,args,ls;split;[auto|].
exact(Yfs6 root e x site No C V(Yfs7 site args Here M)).
Qed.
Lemma YfsA f:account_query f=true ->List.In f YfrT.
Proof.
unfold account_query;intros Q;apply existsb_exists in Q as(k&K&Eq).
apply bool_decide_spec in Eq;subst f;now apply in_map.
Qed.
Definition YfsB f:=YfrW f&&negb(Yfrz read_mark(bodyof f)).
Example quoted_reader_checks:forallb YfsB YfrT=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfsC a b c d:(a&&b&&negb c&&negb d)%bool=true ->a=true/\b=true/\c=false/\d=false.
Proof. destruct a,b,c,d;simpl;intuition discriminate. Qed.
Local Opaque bodyof excludes_site Yfrz YFT YfrV.
Theorem YfsD {F} f(e v:state 64 F):account_query f=true ->code e=Yh ->reached(bodyof f)e(Yi guestFn_htab_set)v ->exists q u args ls,(reached(bodyof f)e q u/\YN q(strlit "htab_set")args/\v=set_locals ls(dec_clock u)) /\
((exists g,In g Yfre/\reached(bodyof f)e(bodyof g)u) \/exists getter,reached(bodyof f)e(Yi guestFn_get_code)getter/\lreach(Yi guestFn_get_code)getter q u).
Proof.
intros Q C At.
pose proof(proj1(forallb_forall _ _)quoted_reader_checks f(YfsA f Q))as Check.
unfold YfsB,YfrW in Check.
destruct(YfsC _ _ _ _ Check)as(A&B&Off&No).
exact(Yfs9(bodyof f)e v A B Off No C At).
Qed.
End QbKq.
Module QbKr.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QtI Qd0 Qeq Qbc Qab Q0O Qah Qbe QJ Qaf QN QT SiteTracker Qci Qor QMS QdI Qam Qeb QsL Qaa QQ Qbb Qae QaC Qaw QbQ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst arithmetic_reader arithmetic_read_only.
Import Qnq QbKi Qas QoX QbI2 Qao Q5O QaR Ql7 Qae QmI QaI QaW Qbq QAe QbT Qoy QZ Qaq Qak QY QaH Qab QaQ QU Qad Qb1 Qbo Qa9 QWY Qar QbF.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QgK QRu Qd6 Qaz Qjn QGM QbA Qdc QCc QIw QbKE QbKl QbKe QbJ0.
Import SourceSemantics Parameters.
Import QbKm Qa7 Qbi Qag QG QbI8 Qav Qaj QtK QbIA Qaz Qbv.
Theorem YfsE input ctxt s0 k en gate written second s q u xs ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yct en ->lreach Yct en Yjz gate ->Ya gate(strlit "written")written ->w2n written<=w2n second ->reached Yjz gate getcode s ->lreach getcode s q u ->YN q(strlit "htab_set")xs ->
(forall hp a d,Yo s hp ->YdQ s hp(YsS Yml written)
[auth_row written a;auth_row second d] ->Yfrr s written second a d) ->YfrY(set_locals ls(dec_clock u))written second.
Proof.
intros D start Root Pre W Order Getter Path Here Rows hp a d Ptr Pair.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)(Yac _ _ _ _ Pre))Getter)as Mg.
destruct(Yfrp start en gate written M(Qav.Yae _ _ _ D)Root Pre W)as(st&key&log&At&Tail&Sk&J&Old&Top).
pose proof(YP _ _(proj1 M)_ _ At)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
assert(Key:FLOOKUP(globals s)sk_key=Some(ValWord key)).
{ rewrite(proj2(Yal _ _ Keeps _ _ _ _ Cs Stable(Yn _ _ _ _ _ _ Tail Getter)));exact Sk. }
destruct(Yfru s u ls q xs hp written second a d key Mg Order Key ltac:(lia)Path Here Ptr Pair)as(H&Before).
destruct(Rows hp a d H Before)as(bs&tx&msg&fence&first&owns&Tables& (bytes&Len&Buf) &Cover).
pose proof Tables as(h0&os&fs&ws&_&_&_&Pos&_&_&_&_&B&T&_).
destruct(Yfrq input ctxt s0 k en gate written _ s bs tx D Root Pre W Getter B T Pos)as(Sk0&_&End).
rewrite Key in Sk0;injection Sk0 as ->.
destruct(Yfrn s u q xs(YE bs)Mg Key ltac:(pose proof(w2n_lt tx);lia)Path Here)as(_&_&G&Dom&Byte&Words).
exists bs,tx,msg,fence,first,owns;split;[|exact Cover].
apply(Yfrt s(set_locals ls(dec_clock u))bs tx msg fence first owns bytes Tables Buf Len ltac:(lia)G Dom Byte Words).
Qed.
End QbKr.
Module QbKs.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbIb QIw Qcp QQW QY Qdc QdK QjC Q9E QbIz QbJ0 QbJ1 QbJ7 QbKc QbHk Qb3h QxK Qnm Qkx Qo3 QaU QyG Qco QaS QbKd.
Local Opaque arithmetic_reader arithmetic_read_only YeN bodyof Yh guestAst.
Lemma YfsF {F}(s t:state 64 F)f args body ls rt r written second:mapped s ->base_addr s=n2w sourceBase ->w2n written<=w2n second ->YfrI f=true ->QJ.entry_call s f args body ls rt ->YfrK body(set_locals ls(dec_clock s))written second ->Yip s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->Yip t written second.
Proof.
intros Ms Base Order Leaf Enter(Setters&Codes&Witness)Pair Run Good.
pose proof(entry_body _ _ _ _ _ _(proj1 Ms)Enter)as Id.
set(e:=set_locals ls(dec_clock s))in*;assert(Me:mapped e)by exact Ms.
pose proof(YYj s e written second Order eq_refl eq_refl eq_refl Pair)as Pe.
unfold YfrI in Leaf;repeat rewrite Bool.orb_true_iff in Leaf;destruct Leaf as[[Reader|Empty]|Special].
- destruct Enter as(vs&_&Look&_);rewrite(proj1 Ms)in Look.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YYj e t written second Order(YbV 8 f Reader _ _ _ _ Look e t r(proj1 Me)Run)D B Pe).
- apply bool_decide_spec in Empty;subst f;rewrite YfrL in Id;subst body.
exact(YfrP e t written second r Me Order Pe Run Good).
- unfold YfrH in Special;repeat rewrite Bool.orb_true_iff in Special;destruct Special as[[Setter|Code]|Ws].
+apply bool_decide_spec in Setter;subst f;rewrite YfrM in Id;subst body.
exact(YfrG s t args _ ls rt r written second Ms Order Pair Enter(Setters e(reached_root _ _))Run Good).
+apply bool_decide_spec in Code;subst f;rewrite YfrN in Id;subst body.
exact(YfrQ e t written second r Me Order Pe(fun hp a d=>Codes e hp a d(reached_root _ _))Run Good).
+apply bool_decide_spec in Ws;subst f;rewrite YfrO in Id;subst body.
pose proof Pe as(hp&a&d&H&A&Cap&Gr);pose proof(proj1(proj1(proj1 Gr _(or_introl eq_refl))))as BaseW;change(sourceBase<=w2n written)in BaseW;pose proof(Yuv e written second hp Pe H)as Floor;assert(Res:Y7z r)by(clear -Good;destruct r as[[| | | |v|tag err|event]|];cbn in*;tauto);destruct(YfiR e t hp r(proj1 Me)Base H ltac:(lia)A Cap Run Res)as(top&Pt&Al&Size);destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Bt&_);exact(YuJ e t written second hp top Pe H Pt Al Size Dom Bt(fun cell Low High=>Witness e t hp cell r(reached_root _ _)Pe H Low High Run Good)Order).
Qed.
Definition YfsG {F} root(en:state 64 F)written second(allow:funname->bool):=forall f site args s body ls rt r t,allow f=true ->reached root en site s ->YN site f args ->QJ.entry_call s f args body ls rt ->YfrK body(set_locals ls(dec_clock s))written second ->Yip s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->Yip t written second.
Lemma YfsH {F} root(en:state 64 F)written second(allow:funname->bool):mapped en ->w2n written<=w2n second ->YfsG root en written second allow ->forall f site args s body ls rt r t,YeN Ylr allow body=true ->reached root en site s ->YN site f args ->QJ.entry_call s f args body ls rt ->YfrK body(set_locals ls(dec_clock s))written second ->Yip s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->Yip t written second.
Proof.
intros M Order IH f site args s body ls rt r t Desc At Here Enter Layout Pair Run Good.
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(e:=set_locals ls(dec_clock s))in*;assert(Me:mapped e)by exact Ms.
pose proof(YRW _ _ _ _ _ _ _ _ _ At Here Enter _ _(reached_root _ _))as Full.
pose proof(YYj s e written second Order eq_refl eq_refl eq_refl Pair)as Pe.
destruct Layout as(Setters&Codes&Witness).
refine(YEt _ e(fun x=>Yip x written second)Ylr allow Me(fun x y _=>YYj x y written second Order)_ _ Desc r t Pe Run _).
+intros q Leaf x o z Lex Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
exact(YYj x z written second Order(Ydq no_reads Yhb q Leaf x z o(Yc2 _ _ _ _(proj1 Me)Lex)Ev)D B Live).
+intros q g xs Allow Call x b loc sh o z Lex Live Ent Ev Flow.
refine(IH g q xs x b loc sh o z Allow(Yn _ _ _ _ _ _ Full(Yac _ _ _ _ Lex))Call Ent _ Live Ev Flow).
pose proof(YRW _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Call Ent _ _(reached_root _ _))as Child.
split;[intros v V;exact(Setters _(Yn _ _ _ _ _ _ Child V))|split].
*intros v h a d V;exact(Codes _ h a d(Yn _ _ _ _ _ _ Child V)).
*intros v y h cell out V;exact(Witness _ y h cell out(Yn _ _ _ _ _ _ Child V)).
+destruct r;[exact Good|contradiction].
Qed.
Lemma YfsI d f:query_check(S d)f=true ->YfrI f=true \/YeN Ylr(query_check d)(bodyof f)=true.
Proof. exact(proj1(Bool.orb_true_iff _ _)). Qed.
Theorem YfsJ {F} root(en:state 64 F)written second depth:mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->YfsG root en written second(query_check depth).
Proof.
intros M Base Order.
assert(Leaves:YfsG root en written second YfrI).
{ intros f site args s body ls rt r t Ch At Here Enter Layout Pair Run Good.
exact(YfsF s t f args body ls rt r written second(path_mapped _ _ _ _ M At)
(eq_trans(YO1 _ _ _ _ At)Base)Order Ch Enter Layout Pair Run Good). }
induction depth as[|depth IH];intros f site args s body ls rt r t Ch At Here Enter Layout Pair Run Good.
- exact(Leaves _ _ _ _ _ _ _ _ _ Ch At Here Enter Layout Pair Run Good).
- destruct(YfsI depth f Ch)as[Leaf|Desc].
+exact(Leaves _ _ _ _ _ _ _ _ _ Leaf At Here Enter Layout Pair Run Good).
+pose proof(entry_body _ _ _ _ _ _(YP _ _(proj1 M)_ _ At)Enter)as Id.
rewrite<-Id in Desc;exact(YfsH root en written second(query_check depth)M Order IH f site args s body ls rt r t Desc At Here Enter Layout Pair Run Good).
Qed.
End QbKs.
Module QbKt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbIb QIw Qcp QQW QY Qdc QdK QjC QbJg Q9E QbIz QbJ0 QbJ1 QbJ7 QbKe QbKd QbKs QbJi QbJh QbHk QyG QbG Qvu Qya Qau Qc4 Qdx QbKc.
Definition YfsK {F} b(e:state 64 F)written second:=
(forall v,reached b e(Yi guestFn_htab_set)v ->YfrY v written second) /\
(forall v hp a d,reached b e(Yi guestFn_get_code)v ->Yo v hp ->YdQ v hp(YsS Yml written)[auth_row written a;auth_row second d] ->Yfmn v written second a d).
Theorem YfsL {F}(start parent gate e:state 64 F)written second f b:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct parent ->
(forall k,List.In k YzQ ->YhR start k) ->
(forall v,reached Yct parent YvV v ->Y8 v) ->lreach Yct parent Yjz gate ->Ya gate(strlit "written")written ->reached Yjz gate b e ->account_query f=true ->b=bodyof f ->YfsK b e written second ->YfrK b e written second.
Proof.
intros M Base Root Constants Arena Prefix W Path Q Id(Sets&Codes).
pose proof(Yac _ _ _ _ Prefix)as Begin.
pose proof(Yn _ _ _ _ _ _ Begin Path)as Child.
pose proof(Yn _ _ _ _ _ _ Root Child)as Source.
split;[|split;[exact Codes|]].
- intros v Visit;apply(YfrZ f e v written second Q(YP _ _(proj1 M)_ _ Source));
[rewrite<-Id;exact Visit|exact(Sets _ Visit)].
- intros v z hp cell out Visit Pv H Low High E Flow.
pose proof(Yn _ _ _ _ _ _ Path Visit)as ToV.
assert(Floor:YjJ(Yky(w2n cell+8))v).
{ destruct Pv as(h&a&d&P&_&Cap&_);unfold Yo in H,P;rewrite H in P;injection P as<-;exists hp;auto. }
refine(initialized_witness_word start parent gate v z written cell out M Base Root Prefix W ToV Low Floor _ E Flow).
exact(Yfot start v cell M Base Constants(Yn _ _ _ _ _ _ Source Visit)Floor(fun x V=>Arena _(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ Visit V)))).
Qed.
End QbKt.
Module QbKu.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QY QT QFQ QU QaD QQ Qa9 Qab Qac QJ QzI QEY QaI QTW QN Qas QaQ Qae QaW Qad.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation journal_set:= (Yi guestFn_jset).
Local Abbreviation table_set:= (Yi guestFn_htab_set).
Local Definition YfsM:=Build_record_table 16 20 24 32.
Theorem YfsN {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached commit en journal_set s ->evaluate(journal_set,s)=(Some(panSem.Return ret),t) ->exists inside last v hp row key value,reached commit en table_set inside/\evaluate(table_set,inside)=(Some(panSem.Return v),last) /\
Yl t=Yl last/\R inside/\Ybd inside hp row/\
Yo inside hp/\w2n hp<=w2n Yz/\
Yj inside tx 16=Word(Yx row) /\
Ya inside(strlit "t")(Yx row) /\Ya inside(strlit "key")key/\
Ya inside(strlit "value")value/\
(forall a,w2n Yz<=w2n a ->memory inside a=memory s a).
Proof.
intros R Map Layout Before After Log Cap Visit Run.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&Block&Ts&_).
destruct(YyK en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YeXL commit en s t bs pl rows n bo arr tx log builder msg fence first
tab key value ret Map Layout Before After Log Cap T K V Visit Run)as(inside&last&v&Seen&Eval&End&Live&Table&Key&Value&Old&High).
pose proof(eq_trans(Old 16 ltac:(lia))Field)as Fld.
destruct(YyY inside bs pl rows n bo arr tx log builder msg fence first
YfsM tab Live ltac:(unfold YfsM;cbn[tx_rows List.In];tauto)Fld)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
subst tab;exists inside,last,v,hp,row,key,value;repeat first[assumption|split].
Qed.
Theorem YfsO {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped en ->Yao s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached commit en journal_set s ->evaluate(journal_set,s)=(Some(panSem.Return ret),t) ->scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Layout Before After Log Cap Visit Run High.
destruct(YfsN en s t bs pl rows n bo arr tx log builder msg fence first
ret Map Layout Before After Log Cap Visit Run)as(inside&last&v&hp&row&key&value&Seen&Eval&End&_&Ready&Heap&Fit&_&Table&Key&Value&Older).
change(memory(Yl t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(YLl inside last hp row key value v Ready Heap Fit(path_mapped _ _ _ _ Map Seen)Table Key Value Eval a High).
exact(Older a High).
Qed.
End QbKu.
Module QKZ.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation jset:=(Yi guestFn_jset).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Fixpoint indexed_commit_callee(fuel:nat)(f:funname):bool:=commit_writer f||arithmetic_reader 10 f||match fuel with|O=>false|S k=>match FLOOKUP Yh f with|Some(_,(p,_))=>checked_frame_control(fun _=>false)(indexed_commit_callee k)p|None=>false
end
end.
Local Example commit_control:checked_frame_control(fun _=>false)(indexed_commit_callee 4)commit=true.
Proof. vm_compute;reflexivity. Qed.
Local Example commit_writer_decls:FLOOKUP Yh(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader.
Theorem YZX {F}(en t:state 64 F)(P:state 64 F->Prop)ret:mapped en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
(forall s z,Yl z=Yl s ->P s ->P z) ->
(forall s z,mapped s ->Yy z=Yy s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z) ->
(forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v) ->P en ->P t.
Proof.
intros Map Run Lift Same Step Start;pose proof(proj1 Map)as Code.
assert(Writers:Yxj commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
apply(Lift v(Yl v)eq_refl).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Step jset u v value(or_introl eq_refl)Visit Eval(Lift(Yl u)u eq_refl Inv)).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Step clear_storage u v value(or_intror eq_refl)Visit Eval(Lift(Yl u)u eq_refl Inv)). }
assert(Callees:forall fuel,Yxj commit en P(indexed_commit_callee fuel)).
{ induction fuel as[|fuel IH];intros f vs body ls rt Check Lookup u v value Visit Eval Inv;cbn[indexed_commit_callee]in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Write|Pure]|Nested].
all:try solve[exact(Writers f vs body ls rt Write Lookup u v value Visit Eval Inv)].
all:try solve[pose proof(YP _ _ Code _ _ Visit)as C;destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);apply(Lift v(Yl v)eq_refl);exact(Same u v(path_mapped _ _ _ _ Map Visit)
(@YbV F 10 f Pure vs body ls rt Lookup u v _ C Eval)D B(Lift(Yl u)u eq_refl Inv))].
- discriminate Nested.
- unfold lookup_code in Lookup;destruct(FLOOKUP Yh f)as[[ps[p sh]]|]eqn:Decl;[|discriminate Lookup].
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as<- _ _|discriminate Lookup].
exact(YLL commit en P Code(fun _=>false)(indexed_commit_callee fuel)IH ltac:(intros p' Impossible;discriminate Impossible)p Nested u v _ Visit Eval Logic.I Inv). }
apply(Lift(Yl t)t eq_refl).
exact(YLL commit en P Code(fun _=>false)(indexed_commit_callee 4)
(Callees 4%nat)ltac:(intros p Impossible;discriminate Impossible)commit commit_control en t _(reached_root _ _)Run Logic.I(Lift en(Yl en)eq_refl Start)).
Qed.
Import QbKu QiI.
Theorem YfsP {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)key ret:let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->Ya en(strlit "addr")key ->Yb6 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->scratchStart<=w2n a \/exists b len,owns b len/\YB b len a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+YJ)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->commit_rows t tx fence/\reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg Map Key Q Base Room Cover Away Before After IxLo FloorLo J Cap Init Rows Run.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>commit_rows s tx fence/\reg s/\forall a,watch a ->memory s a=memory en a).
assert(Lift:forall s z,Yl z=Yl s ->P s ->P z).
{ intros s z E(C&R&W);split;[change(commit_rows(Yl z)tx fence);now rewrite E|split].
- exact(Ygb s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)). }
assert(Same:forall s z,mapped s ->Yy z=Yy s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte((S&hp&H&A) &R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(YDo s z tx fence S Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yo;now rewrite Gl|].
apply(YU0 s z tx hp A Dom Byte);[unfold Yj;now rewrite Mem|intros;now rewrite Mem].
- refine(YgM s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- intros a Wa;rewrite Mem;exact(W a Wa). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval(C&R&W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(Ym9 en u commit jset(or_introl eq_refl)Code Visit)as Bind.
destruct(Yeri en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo ltac:(rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto])ltac:(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto])C Eval)as(C1&R1&Kept).
split;[exact C1|split;[exact R1|intros a Wa]];transitivity(memory u a);[|exact(W a Wa)].
destruct(Cover a Wa)as[High|(b&len&O&Fit)];[|exact(Kept b len a O Fit(Away a Wa))].
refine(YfsO en u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first value a
Map _ Before After _ _ Visit Eval High).
+exact(YdY u bs tx msg fence first owns _(fun b len B=>Base b len(or_introl B))(proj1 R)).
+rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto].
+rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto].
- pose proof(YPy u v value Mu(Y8Q u tx fence(proj1 C))Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same u v Mu Data D B(conj C(conj R W))). }
exact(YZX en t P ret Map Run Lift Same Writers(conj Rows(conj Init(fun _ _=>eq_refl)))).
Qed.
Theorem YfsQ {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)key ret:let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->Ya en(strlit "addr")key ->Yb6 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+YJ)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->commit_rows t tx fence/\reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg M Key Query Included Room Cover.
exact(YfsP en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key ret
M Key Query Included Room(fun a W=>or_intror(Cover a W))).
Qed.
End QKZ.
Module QbKv.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qhv Qcp QbQ QaU Qnm Q0h Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qoy Qip QaI Qlx Qah Qac Qnq QN QJ Ql7 Qfh Qaf.
Import lemmas.
Import Qb73 QaR Qbq Qa9 QaH QaQ QaW QaA Qax9 Qnm QqJ QwG Qci.
Import Q18 QbL Qcs Qi3 QaM Qco Qao QpD Qfl QfE QaS QdA Qax Qbj QfR QhC SiteTracker Qab Qaa QJ.
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Example commit_frontier_checks:YjY[]commit_body=true/\Yhm commit_body=true/\
excludes_site Yl1 Ymb commit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QKZ QcN Qc6 QgU QaD QWY Qar QZ Qdz QZi QaA QY Qbe QbF QdB QaR.
Definition YfsR {F}(en:state 64 F)written second:=forall hp a d,Yo en hp ->YdQ en hp(YsS Yml written)[auth_row written a;auth_row second d] ->exists bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key,Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
QZi.commit_rows en tx fence/\Ya en(strlit "addr")key/\Yb6 20 owns key/\
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\
w2n msg+176<=w2n packet/\Ybt en log/\YbO bs tx log bo arr floor/\
w2n log+YJ<=w2n written/\
forall row,List.In row[auth_row written a;auth_row second d] ->forall c k,YZ row c k ->exists b len,owns b len/\w2n b<=w2n c/\w2n c+k<=w2n b+len.
Theorem YfsS {F}(en t:state 64 F)written second rv:mapped en ->w2n written<=w2n second ->Yip en written second ->YfsR en written second ->evaluate(commit_body,en)=(Some(panSem.Return rv),t) ->Yip t written second.
Proof.
intros M Order Pair Reg Run;destruct Pair as(hp&a&d&H&A&Cap&Group).
destruct(Reg hp a d H Group)as(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&msg&fence&first&packet&stop&owns&key&R&Rows&Key&Owned&Included&Room& (J&JC) &Bounds&Before&Cover).
destruct Bounds as(BL&LB&BA&AT&AF).
set(watch:=fun cell=>exists row c k,List.In row[auth_row written a;auth_row second d] /\
YZ row c k/\YB c k cell).
assert(Protected:forall cell,watch cell ->exists b len,owns b len/\YB b len cell).
{ intros cell(row&c&k&I&Seg& (Lo&Hi));destruct(Cover row I c k Seg)as(b&len&O&L&U).
exists b,len;split;[exact O|unfold YB;lia]. }
assert(Away:forall cell,watch cell ->~(w2n log<=w2n cell<w2n log+YJ)).
{ intros cell(row&c&k&I&Seg& (Lo&Hi)).
pose proof(proj1(Yde en hp row c k(proj1(proj1 Group row I))Seg))as Low.
destruct I as[<-|[<-|[]]];cbn[auth_row Yx]in Low;lia. }
destruct(YfsQ en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key rv
M Key Owned Included Room Protected Away BL ltac:(lia)ltac:(lia)ltac:(lia)J JC R Rows Run)as(_& (Final&_) &Keep).
destruct commit_frontier_checks as(Mark&Pure&No).
destruct Final as(top&os&fs&ws0&Ptr&Al&Max&_).
assert(Init:YaJ(w2n hp)(globals en))by(exists hp;exact(conj H(conj(N.le_refl _)Cap))).
destruct(YVC _ _ _ _ _(proj1 M)Mark Pure No Init Run Logic.I)as(h&P&Size).
unfold Yo in Ptr;rewrite Ptr in P;injection P as<-.
exists top,a,d;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);apply(Yxd en t hp top _ _ Group(proj1 Size)D B).
intros row c k cell I Seg In;apply Keep;exists row,c,k;auto.
Qed.
End QbKv.
Module QbKw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbIb QIw Qcp QQW QY Qdc QdK QjC Q9E QbIz QbJ0 QbJ1 QbJ7 QbKc QbHk Qb3h QxK Qnm Qkx Qo3 QaU QyG Qco QaS QbKd.
Local Opaque arithmetic_reader arithmetic_read_only YeN bodyof Yh guestAst.
Import QbEC Qbo QbKs QbKv QjO Q0h.
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation nonce:=(Yi guestFn_increment_nonce).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Example authorization_getter_check:YeN Ylr(query_check 5)getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfsT {F}(en t:state 64 F)written second rv:mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->Yip en written second ->YfrK getter en written second ->evaluate(getter,en)=(Some(panSem.Return rv),t) ->Yip t written second.
Proof.
intros M Base Order Pair(Sets&Codes&Witness)Run.
refine(YEt getter en(fun v=>Yip v written second)Ylr(query_check 5)M(fun x y _=>YYj x y written second Order)_ _ authorization_getter_check _ t Pair Run Logic.I).
- intros q Leaf x o z Lex Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
exact(YYj x z written second Order(Ydq no_reads Yhb q Leaf x z o(Yc2 _ _ _ _(proj1 M)Lex)Ev)D B Live).
- intros q f xs Ch Here x b ls rt o z Path Live Ent E Flow;pose proof(Yac _ _ _ _ Path)as Visit.
refine(YfsJ getter en written second 5 M Base Order f q xs x b ls rt o z Ch Visit Here Ent _ Live E Flow).
pose proof(YRW _ _ _ _ _ _ _ _ _ Visit Here Ent _ _(reached_root _ _))as Enter.
split;[intros v V;exact(Sets _(Yn _ _ _ _ _ _ Enter V))|split].
+intros v h a d V;exact(Codes _ h a d(Yn _ _ _ _ _ _ Enter V)).
+intros v y h cell out V;exact(Witness _ y h cell out(Yn _ _ _ _ _ _ Enter V)).
Qed.
Definition YfsU:=Eval vm_compute in grow_preparation 14[strlit "increment_nonce"].
Definition YfsV f:=existsb(fun k=>bool_decide(f=k))YfsU.
Example nonce_avoids_evm:forallb(YaG Y6d YfsV)(functions guestAst)=true/\excludes_site Y6d YfsV nonce=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfsW {F}(en t:state 64 F)written second r:mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->Yip en written second ->
(forall x,reached nonce en getter x ->YfrK getter x written second) ->
(forall x,reached nonce en commit x ->YfsR x written second) ->evaluate(nonce,en)=(r,t) ->Yaf r ->Yip t written second.
Proof.
intros M Base Order Pair Get Commit Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- refine(YfXL en t rv(fun v=>Yip v written second)M Pair _ _ _ _ _ Run).
+intros x z E;change(Yip(Yl x)written second ->Yip(Yl z)written second);now rewrite E.
+intros x z v At Live E;exact(YfsT x z written second v(path_mapped _ _ _ _ M At)
(eq_trans(YO1 _ _ _ _ At)Base)Order Live(Get x At)E).
+intros x At(h&a&d&H&A&Cap&_);eauto.
+intros x z h top At Live Fr.
refine(YuJ x z written second h top Live(table_heap_before _ _ _ _ Fr)(table_heap_after _ _ _ _ Fr)
(table_heap_aligned _ _ _ _ Fr)(table_heap_span _ _ _ _ Fr)(table_memory_domain _ _ _ _ Fr)
(table_byte_order _ _ _ _ Fr) (fun c _ Hi=>table_older_words _ _ _ _ Fr c Hi)Order).
+intros x z v At Live E;exact(YfsS x z written second v(path_mapped _ _ _ _ M At)Order Live(Commit x At)E).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcCu(strlit "EvmErr")err(nonce,en)t Run)as(label&ex&v&At& -> &_).
pose proof(YaU _ _(proj1 nonce_avoids_evm)nonce en _ _(proj1 M)(proj2 nonce_avoids_evm)At)as Bad;discriminate Bad.
Qed.
End QbKw.
Module QbKx.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation jset:=(Yi guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=storage_before s tx fence/\exists hp,Yo s hp/\YPt s tx hp.
Import Qdz QiI.
End QbKx.
Module QbKy.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation jset:=(Yi guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=storage_before s tx fence/\exists hp,Yo s hp/\YPt s tx hp.
Import Qdz QiI Qb8R QeQ Qcp QI9.
Lemma YfsX {F}(s t:state 64 F)bs tx msg fence first owns h top spec dst log:Y7 s bs tx msg fence first owns ->Yo s h ->Yo t top ->w2n h<=w2n top ->owns log YJ ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word dst ->Yf38 s dst ->memaddrs t=memaddrs s ->be t=be s ->Yxo s t h log ->Yf38 t dst.
Proof.
intros(hp&os&fs&ws&Hp&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_)H T Span Own Member Field Strong Dom Byte Write.
pose proof(eq_trans(eq_sym Hp)H)as Equal;injection Equal as<-.
destruct(Ybn s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Sl) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq&Apart).
assert(Addr:Yx q=dst)by(congruence).
pose proof(Strong hp q Hp Addr Rq)as Ready.
assert(After:YaP t top q).
{ eapply YqT;[|exact Span].
apply(Yeq s t hp q(conj Rq Ready)Dom Byte).
intros b len a Seg[Lo Hi];pose proof(Apart _ _ _ _ Own Seg)as Far.
pose proof Rq as(Base&Width&Wide&Live).
pose proof(Ycw _ _ _ _ _ _ Live Base Wide b len Seg).
apply Write;unfold YV in Far;lia. }
intros p row Ptr Same Item;pose proof(eq_trans(eq_sym T)Ptr)as Ident;injection Ident as<-.
assert(row=q)by(apply(Ya8 t top top row q Item(proj1 After));congruence).
subst row;exact(proj2 After).
Qed.
End QbKy.
Module QbKz.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation jset:=(Yi guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=storage_before s tx fence/\exists hp,Yo s hp/\YPt s tx hp.
Import QbKx Qdz QbKy Qb8R Qb8S.
Theorem YfsY {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key val rv:let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped s ->(forall b len,base b len ->owns b len) ->Ybt s log ->YbO bs tx log bo arr floor ->List.In spec tx_rows ->record_offset spec<=64 ->Yj s tx(record_offset spec)=Word dst ->
~List.In(record_offset spec)[8;24;40;56] ->Yf38 s dst ->Yb6(record_key_size spec)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->reg s ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->reg t/\forall b len a,owns b len ->YB b len a ->
~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a.
Proof.
intros base reg Ms Base(J&Cap) (Before&Bo&Arr&Tx&Floor)Member Off Slot Mut Ready Query Tab K0 Value R Run.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
destruct(YYF jset s s t h log dst key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value(reached_root _ _)Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YJ)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YerQ s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before ltac:(lia)ltac:(lia)ltac:(lia)Jown Nm Dom Byte Write)as Ren.
assert(Strong:Yf38 en dst).
{ exact(YfsX s en bs tx msg fence first owns h top spec dst log(proj1 R)Ptr Top(proj1 Span)Jown Member Slot Ready Dom Byte Write). }
assert(Field:Yj en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
destruct(Yf3B false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key val v owns
Base(path_mapped _ _ _ _ Ms Visit)Ren Member Mut Strong Field(proj1 Query)(proj2 Query)T K V Exec)as(_&RF&Cells).
split;[exact(Ygb fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End RF)|].
intros b len a O Cell Away;change(memory(Yl t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
End QbKz.
Module QbL0.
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
Import QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qfh Qbm QaH Qad QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq QZ Qae Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 QuP SiteTracker Qet QawQ.
Import Permutation.
Import QawT QawS Qef Qeo QawU QawK Qfh Qdi.
Import lemmas.
Import QeW Q7Y Qs6 Qef QcQ Qi5 QgU QaD QaZp Qcq QY QaP.
Import QDo QIE Qcp Q7e QmF QnH Qt6 QtF Qp2 Q8n Q0a Qme QD0 Q9u Qawk QiN QeQ QI9 Qip Qab QyJ Ql7 QHl QFw Qawl QbJ QaB QEg Qaws Qawr.
Import Qawt Qawu Qaww Q8D QUe Qcn QbL Qcs Qax QfE QaS QG QzO Qax1 Qxm QnQ QeH QIX QdI QFs Qb07 Qb04 Qb09 Qax3 Qbe Qew Qah QaR Qa7 Qbv Qag.
Local Abbreviation destroy:=(Yi guestFn_destroy_storage).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation make_key:=(Yi guestFn_sk_make).
Local Abbreviation journal_del:=(Yi guestFn_jdel).
Definition destroy_callee f:=arithmetic_reader 10 f||bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "sk_make") ||bool_decide(f=strlit "jdel").
Example destroy_directory_checks:checked_frame_control(fun _=>false)destroy_callee destroy=true/\
FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)) /\
FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(make_key,One)) /\
FLOOKUP Yh(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh guestAst arithmetic_reader.
Import QaxL QHZ Qb0B Qb06 QSL QaxQ Qb05 QEX QaxS Qawg QGS QDL QCX.
End QbL0.
Module QbL1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qae Qad Qby Qap QZ QhF QdI Qbb Qas Qaq Qcp QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem YfsZ {F}(s t:state 64 F)floor child a b buf ret:code s=Yh ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=scratchStart ->
(forall r,r=a \/r=b ->forall base len,YZ r base len ->YV buf 64 base len) ->YH child ->YeV s floor child a b ->evaluate(Yi guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->YeV t floor child a b.
Proof.
intros C Buf High ApartBuf(Low&End&_) (Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&Bt&_).
destruct(Yjw s t buf ret C Buf ltac:(change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia)Run)as(_&W).
assert(P:forall r,(r=a \/r=b) ->YaP s floor r ->YaP t floor r).
{ intros r Bound R;apply(Yeq s t floor r R D Bt).
intros base len addr Seg(Lo&Hi);specialize(ApartBuf r Bound base len Seg);unfold YV in ApartBuf;apply W;lia. }
assert(H:forall off,off<=176 ->Yaa(memory t)child off=Yaa(memory s)child off).
{ intros off Small;unfold Yaa;f_equal;apply W;right;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YeV;rewrite !H by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a(or_introl eq_refl)Ra)(conj(P b(or_intror eq_refl)Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End QbL1.
Module QbL2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qae Qad Qby Qap QZ QhF QdI Qbb Qas Qaq Qcp QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaQ Qb9 QY QaR QwR QbQ QaH Qa9 Qaf.
Lemma Yfsa {F}(s:state 64 F)bs tx msg fence first owns child floor a b:Y7 s bs tx msg fence first owns ->YeV s floor child a b ->Yaa(memory s)child 168=Yaa(memory s)msg 152 ->Yaa(memory s)child 176=Yaa(memory s)msg 160 ->forall r,r=a \/r=b ->forall buf count base len,owns buf count ->YZ r base len ->YV buf count base len.
Proof.
intros(h&old&fresh&warm&H&Al&Limit&Bsf&Txf&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)C Ac St.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_&Sa) &_),Bb as((_&Sb) &_).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa&Pb&Wa&Wb&Ra&Rb&_);rewrite Ac in Pa;rewrite St in Pb.
unfold Yaa in Pa,Pb;unfold Yj in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yx a=Yx ?x=>set(account:=x)in*end.
lazymatch type of Pb with Yx b=Yx ?x=>set(storage:=x)in*end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Aeq:a=account)by(exact(Ya8 s floor h a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(Ya8 s floor h b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).
intros r[->| ->]buf n base len Own Seg.
- rewrite Aeq in Seg;exact(proj2(proj1 Group account Ia)buf n base len Own Seg).
- rewrite Beq in Seg;exact(proj2(proj1 Group storage Ib)buf n base len Own Seg).
Qed.
Import QbL1.
Theorem Yfsb {F}(s t:state 64 F)bs tx msg fence first owns child floor a b buf ret:Y7 s bs tx msg fence first owns ->owns buf 64 ->Yaa(memory s)child 168=Yaa(memory s)msg 152 ->Yaa(memory s)child 176=Yaa(memory s)msg 160 ->code s=Yh ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->YH child ->YeV s floor child a b ->evaluate(Yi guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->YeV t floor child a b.
Proof.
intros Group Own Ac St C B Fr Rows Run.
pose proof Group as(h&os&fs&ws&Hp&Al&Limit&Bs&Tx&Fence&Top&First&Gb&Gt&Or&Tr&Wr&Gr&Unique&Bounds).
pose proof(Bounds buf 64 Own)as(_&_&End).
apply(YfsZ s t floor child a b buf ret C B);[change(w2n Yz)with scratchStart in Limit;lia| |exact Fr|exact Rows|exact Run].
intros r One base len Seg;exact(Yfsa s bs tx msg fence first owns child floor a b Group Rows Ac St r One buf 64 base len Own Seg).
Qed.
End QbL2.
Module QbL3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qae Qad Qby Qap QZ QhF QdI Qbb Qas Qaq Qcp QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qbh QaR QbL2 Ql9 QgU QaD Qa3 QkA.
Theorem Yfsc {F}(s t:state 64 F)bs tx msg fence first owns child floor a b hp top log:Y7 s bs tx msg fence first owns ->Yo s hp ->owns log YJ ->Yaa(memory s)child 168=Yaa(memory s)msg 152 ->Yaa(memory s)child 176=Yaa(memory s)msg 160 ->YH child ->YeV s floor child a b ->w2n top<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->YQ4 s t hp top log ->YeV t hp child a b.
Proof.
intros Group Ptr Own Ac St(Low&End&Al)Rows Limit Dom Byte Frame.
pose proof(YxR s bs tx hp msg fence first owns child floor a b Group Ptr Rows Ac St)as At.
pose proof Group as(h&os&fs&ws&H&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds log YJ Own)as(_&_&LogEnd).
destruct At as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(P:forall r,(r=a \/r=b) ->YaP s hp r ->YaP t hp r).
{ intros r One R;apply(Yeq s t hp r R Dom Byte).
pose proof R as((Base&Width&Wide&Rep) &_);intros base len addr Seg(Lo&EndWord).
pose proof(Ycw s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Bound).
pose proof(Yfsa s bs tx msg fence first owns child floor a b Group Rows Ac St r One log YJ base len Own Seg)as Sep.
unfold YV in Sep;apply Frame;[left;lia|lia]. }
assert(C:forall off,off<=176 ->Yaa(memory t)child off=Yaa(memory s)child off).
{ intros off Small;unfold Yaa;f_equal;apply Frame;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yz)with scratchStart in Hi,Limit;[right;lia|lia]. }
unfold YeV;rewrite !C by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a(or_introl eq_refl)Ra)(conj(P b(or_intror eq_refl)Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End QbL3.
Module QbL4.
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
Import QQ Qak QaH QcQ QYq Qaf QaY Qaw QZ Qah Qbe QfI QT QN QGA Qbc QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ QG Qaa QxG Qds Qbu Qac QaO Qay QaV QaZY Qbm QcJ QKN QaN Qam QaB QaY QaX Qsb QaD QaP QZ Qad QaL QlJ QA1 QtH QaC Qfc QgA Qpm Qaah Qae Qi6 QdI Qbb Qaae.
Import QgU Qaai QbB Qaaj Qda.
Import alignment.
Import Qi5 QaxF QIu.
Definition Yfsd:=Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]:prog 64.
Theorem Yfse {F} root(start s t:state 64 F)hp log tab key n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->reached root start(Yi guestFn_jdel)s ->evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yy t=Yy s \/exists en fin rv next,reached root start(Yi guestFn_htab_del)en/\
evaluate(Yi guestFn_htab_del,en)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin/\
Ya en(strlit "t")tab/\Ya en(strlit "key")key/\
aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\
globals en=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s/\be en=be s/\YQ4 s en hp next log.
Proof.
intros M H Fit Bound J Cap T K N At Run.
destruct(YeMF root start s t hp log ret M H Fit Bound J Cap At Run)as[Same|(z&last&next&Site&Pub&Frame&Al&Size&G&D&B&Mem&L)];[left;exact Same|right].
destruct(YaD journal_increment(Seq Yfsd(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u&Inc&Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z)in*.
assert(AtCall:reached root start Yfsd u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaD Yfsd _ u last ret eq_refl Tail)as(after&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&rv&fin&Args&Look&Ev&_& ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _(or_introl eq_refl)),(L _(or_intror(or_introl eq_refl))),T,K in Args;now injection Args. }
subst vs;assert(C:code u=Yh).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite<-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP Yh(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_del,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(SiteEn:reached root start(Yi guestFn_htab_del)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key];split;[exact Args|split;[exact Look|exact(YkH _ _ _ _ Call)]]]. }
exists en,fin,rv,next;refine(conj SiteEn(conj Ev(conj Frame(conj eq_refl(conj eq_refl(conj Al(conj Size(conj _(conj D(conj B Mem)))))))))).
change(globals z|+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
Qed.
End QbL4.
Module QbL5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qae Qad Qby Qap QZ QhF QdI Qbb Qas Qaq Qcp QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qbh QaR QbL2 Ql9 QgU QaD Qa3 QkA QbL3 QQ QJ Qaf Qab Qaa Qac QDx Qi5 QbL4 Qaxa Qaxc QDL Qxm QaI QTX Qfh.
Section Journal.
Context {F}(s t:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop)(child tab hp log:word 64)(ret:panSem.v 64).
Hypothesis M:mapped s.
Hypothesis Fr:YH child.
Hypothesis Group:Y7 s bs tx msg fence first owns.
Hypothesis Ptr:Yo s hp.
Hypothesis Own:owns log YJ.
Hypothesis Ac:Yaa(memory s)child 168=Yaa(memory s)msg 152.
Hypothesis St:Yaa(memory s)child 176=Yaa(memory s)msg 160.
Hypothesis J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Hypothesis Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)).
Hypothesis T:Ya s(strlit "t")tab.
Context(floor:word 64)(a b row:table_instance).
Hypothesis Seed:YeV s floor child a b.
Hypothesis Target:Yx row=tab.
Hypothesis Ready:Ybd s hp row.
Hypothesis ApartA:Yaw(YZ a)row.
Hypothesis ApartB:Yaw(YZ b)row.
Hypothesis ApartLog:Yaw(fun p size=>p=log/\size=YJ)row.
Local Lemma Yfsf:w2n hp<=w2n Yz/\w2n log+YJ<=dimword 64.
Proof.
destruct Group as(h&os&fs&ws&H&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;pose proof(Bounds log YJ Own)as(_&_&Bound);pose proof(w2n_lt hp);lia.
Qed.
Local Lemma Yfsg en last rv top count:mapped en ->Ya en(strlit "t")tab ->w2n hp<=w2n top<=w2n Yz ->globals en=(globals s|+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord count) ->memaddrs en=memaddrs s ->be en=be s ->YQ4 s en hp top log ->
((exists k v,Ya en(strlit "key")k/\Ya en(strlit "value")v/\evaluate(Yi guestFn_htab_set,en)=(Some(panSem.Return rv),last)) \/evaluate(Yi guestFn_htab_del,en)=(Some(panSem.Return rv),last)) ->YeV last hp child a b.
Proof.
intros Mapped Tab(Grow&Hi)G D B W E.
pose proof(Yfsc s en bs tx msg fence first owns child floor a b hp top log Group Ptr Own Ac St Fr Seed Hi D B W)as R.
pose proof(YedT s en hp top log row Ready ApartLog Grow D B W)as Live.
assert(H:Yo en top)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
rewrite<-Target in Tab;exact(YeMu en last hp top child a b row rv R Fr Grow Live ApartA ApartB H Hi Mapped Tab E).
Qed.
Theorem Yfsh key value:Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->YeV t hp child a b.
Proof.
intros Key Value Run;destruct Yfsf as(Fit&Bound).
destruct(YDE _ s s t hp log tab key value ret M Ptr Fit Bound J Cap T Key Value(reached_root _ _)Run)as(en&last&rv&top&n&At&E&Frame&_&Tab&K&V&_&Size&_&G&D&B&W).
apply(YdEm last t hp child a b(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)).
apply(Yfsg en last rv top _(path_mapped _ _ _ _ M At)Tab Size G D B W);left;exists key,value;auto.
Qed.
End Journal.
End QbL5.
Module QbL6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qae Qad Qby Qap QZ QhF QdI Qbb Qas Qaq Qcp QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qbh QaR QbL2 Ql9 QgU QaD Qa3 QkA QbL3 QQ QJ Qaf Qab Qaa Qac QDx Qi5 QbL4 Qaxa Qaxc QDL Qxm QaI QTX Qfh QbL5 QaxZ QI4 Qt6 Qb9 QzO.
Section JournalEntry.
Context {F}(s t:state 64 F)(bs tx hp log buf msg fence first child tab kind:word 64)(outer:table_instance)(rows:list table_instance)(owns:word 64->N->Prop)(ret:panSem.v 64).
Hypothesis M:mapped s.
Hypothesis Fr:YH child.
Hypothesis Group:Y7 s bs tx msg fence first owns.
Hypothesis Tx:owns tx 72.
Hypothesis Log:owns log YJ.
Hypothesis Reg:forall r,List.In r rows ->forall b n,YZ r b n ->owns b n.
Hypothesis Dir:YmL s tx hp log buf outer rows.
Hypothesis Ac:Yaa(memory s)child 168=Yaa(memory s)msg 152.
Hypothesis St:Yaa(memory s)child 176=Yaa(memory s)msg 160.
Hypothesis Known:Ywg s tx(Yx outer)rows tab kind.
Hypothesis T:Ya s(strlit "t")tab.
End JournalEntry.
End QbL6.
Module QbL7.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QwT QaA QbF Qc0.
Import Qou Ql7 QCw Qkt QaI Qbh Qfh QbU QgH Qrj ProtectedGlobal Qag.
Import QVz QD0 QSl QcQ Qo0 Qcp Qap Qb9 QhF Qacr Qby QaR Ql9 Qb09 Qab QkA Qacv.
Theorem Yfsi {F}(start s t:state 64 F)bs tx msg fence first owns child ret:mapped start ->reached(Yi guestFn_destroy_storage)start(Yi guestFn_htab_set)s ->Y7 s bs tx msg fence first owns ->YH child ->Yaa(memory s)child 168=Yaa(memory s)msg 152 ->Yaa(memory s)child 176=Yaa(memory s)msg 160 ->YCY s child ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YCY t child.
Proof.
intros M Visit Group Fr Ac St(floor&a&b&Bound&Rows)Run.
pose proof Group as(hp&os&fs&ws&Ptr&Al&Lim&Bs&Tx&Fence&Top&First&Gb&Ts&O&T&W&Gr&Unique&Bounds).
destruct(Y07 start s tx(proj1 M)Visit Ts)as(tab&addr&_&Field&Tab&Key&Val).
pose proof(YxR s bs tx hp msg fence first owns child floor a b Group Ptr Rows Ac St)as At.
exists hp,a,b;split;[exact Bound|].
apply(YdCn s t bs tx msg fence first owns child hp a b transaction_fields(Build_record_table 24 52 56 32)tab addr(n2w 1)ret Group Ptr At Fr Ac St);[discriminate|unfold owner_rows,tx_rows;cbn;tauto|exact Field|exact(path_mapped _ _ _ _ M Visit)|exact Tab|exact Key|exact Val|exact Run].
Qed.
End QbL7.
Module QbL8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qew QJ Qac Qah Qbe Qaf QN QT.
Open Scope N_scope.
Local Definition set_body:=Yi guestFn_set_account.
Local Definition delete_storage_body:=Yi guestFn_destroy_storage.
Local Definition destroy_body:=Yi guestFn_destroy_account.
Local Definition commit_body:=Yi guestFn_modify_state_commit.
Local Definition account_writes f:bool:=bool_decide(f=strlit "set_account")||bool_decide(f=strlit "destroy_storage").
Local Definition commit_calls f:bool:=account_writes f||bool_decide(f=strlit "destroy_account")||arithmetic_reader 8 f.
Local Example commit_control_checked:checked_frame_control(fun _=>false)account_writes destroy_body=true/\
checked_frame_control(fun _=>false)commit_calls commit_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example commit_leaf_declarations:FLOOKUP Yh(strlit "set_account")=Some([(strlit "addr",One);(strlit "a",One)],(set_body,One)) /\
FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(delete_storage_body,One)) /\
FLOOKUP Yh(strlit "destroy_account")=Some([(strlit "addr",One)],(destroy_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yh evaluate.
Import QkA Qfw.
Section Rows.
Context {F}(s t:state 64 F)(child:word 64)(ret:panSem.v 64).
Local Abbreviation P:=(fun u:state 64 F=>YCY u child).
Hypothesis C:code s=Yh.
Hypothesis Leaves:forall b en last rv,
(b=set_body \/b=delete_storage_body) ->reached commit_body s b en ->evaluate(b,en)=(Some(panSem.Return rv),last) ->P en ->P last.
End Rows.
End QbL8.
Module QbL9.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY Qak QU QN QT QJ QtH QA1 Qawg Qt6 Qas.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import alignment.
Import QQ Qawk Q0a Qcp QmF QnH Qme QcQ Qad QZ QaP QawU Qab Qae QiN Qac Qp2 QbA Qa9 Qbh Qawq QIX QzO Qag Qxm Ql7 QnQ QZW Ql5 QeH Qa7 QI9 QeQ Qax2 QIf QGS QaD QkZ Qax3.
Import QKm Qax4 Qawh QJa Qa0 ProtectedGlobal Qi6.
Import QKw Qds Qaf QaB QJ7 QI4 Qax5 Qaq Qaa.
Import QKU QEX QIm.
Import QaQ QaH.
Import QHZ Qbf.
Import QaxR.
Import QaxS QaxT.
Import Qax6 Qax8 QaxU QaxV Qax7.
Import QCX QDL Qax9 QaR QaW Qa3 QazT QaxQ QaxL QazU.
Import Parameters.
Import QazV QJS QFw QDo Qxm QzO QazW QaI Qbm QfS Qag QazX Qaaj QazY Qawu Qazd Qazf Qazg Qazh Qazj Qax1 Qazl QvJ QeH Qvd Qazv Qazw QEg Qawr Qaws QaS Qaww QUe QK9 Qax0 Qcn QG QgU QIX Qb07 Qi5 QI4 Qb08 Qb0B Qb0D Qb0E QTX QyJ QbL4 Qkt Qah.
Theorem Yfsj {F}(s t:state 64 F)tx hp log buf outer rows n tab addr ret:mapped s ->w2n tx+72<=w2n hp ->88<=w2n tx ->88<=w2n log ->w2n log+YJ<=w2n tx ->YmL s tx hp log buf outer rows ->YedM s tx hp log outer rows n ->Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->Ywg s tx(Yx outer)rows tab hp ->YeLi s tx hp log outer rows ->YAz(Yi guestFn_jdel)s log ->evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t) ->exists top c,w2n hp<=w2n top/\(c=n \/w2n c=w2n n+1) /\YmL t tx top log buf outer rows/\YedM t tx top log outer rows c.
Proof.
intros M End Tx Low Hi D Hist T K Good(r&Target&Ready&Apart)U Run.
unfold Ya in Target;rewrite T in Target;injection Target as Id;subst tab.
pose proof D as(_&_&_&_&H&Fit&Log&Limit&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&BE&_).
destruct(Yfse _ s s t hp log(Yx r)addr n ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit T K(proj1 Hist)(reached_root _ _)Run)as[Same|(en&fin&rv&next&At&Ev&Exit&Te&Ke&Al&Size&G&Dom&Byte&Mem)].
- pose proof(f_equal snd Same:globals t=globals s)as Names;pose proof(f_equal fst Same:memory t=memory s)as Memory.
assert(Final:Yo t hp)by(unfold Yo;rewrite Names;exact H).
assert(Dt:YmL t tx hp log buf outer rows).
{ apply(YeLO s t tx hp hp log buf outer rows D End Final(proj1(proj2(proj2(proj2 D))))ltac:(lia));[intros;rewrite Names;reflexivity|exact Domain|exact BE|intros;rewrite Memory;reflexivity]. }
destruct(YedR true s t tx hp hp log buf outer rows n(Yx r)addr ret M End Low D Hist T K Good U Run Final ltac:(intros;rewrite Memory;reflexivity))as(c&Choice&Last).
exists hp,c;exact(conj(N.le_refl _) (conj Choice(conj Dt Last))).
- destruct(YedS s en tx hp next log buf outer rows(n+n2w 1)%w D End Hi Al Size G Dom Byte Mem)as(Dir&Words).
assert(Re:Ybd en next r).
{ refine(YedT s en hp next log r Ready _(proj1 Size)Dom Byte Mem).
intros b len d k Own Seg;exact(Apart b len d k(or_intror Own)Seg). }
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YeLj en fin tx next log buf outer rows rv Dir Tx ltac:(lia)Low ltac:(lia)Me(ex_intro _ r(conj Te(conj Re Apart)))(or_intror Ev))as(top&Grow&Done&_).
pose proof(YeLX fin t _ _ _ _ _ _ Exit Done)as Dt.
pose proof Dt as(_&_&_&_&Ht&_).
assert(Word:forall a,YB tx 72 a ->memory t a=memory s a).
{ intros a Cell;rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(Words a Cell).
apply(YvN en fin r next rv Re(proj1 Me)Te Ev).
intros(b&len&Seg&L&R);pose proof(Apart tx 72 b len(or_introl(or_introl(conj eq_refl eq_refl)))Seg)as Gap;unfold YV in Gap;unfold YB in Cell;lia. }
destruct(YedR true s t tx hp top log buf outer rows n(Yx r)addr ret M End Low D Hist T K Good U Run Ht Word)as(c&Choice&Last).
exists top,c;split;[lia|exact(conj Choice(conj Dt Last))].
Qed.
End QbL9.
Module QbLA.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY Qak QU QN QT QJ QtH QA1 Qawg Qt6 Qas.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import alignment.
Import QQ Qawk Q0a Qcp QmF QnH Qme QcQ Qad QZ QaP QawU Qab Qae QiN Qac Qp2 QbA Qa9 Qbh Qawq QIX QzO Qag Qxm Ql7 QnQ QZW Ql5 QeH Qa7 QI9 QeQ Qax2 QIf QGS QaD QkZ Qax3.
Import QKm Qax4 Qawh QJa Qa0 ProtectedGlobal Qi6.
Import QKw Qds Qaf QaB QJ7 QI4 Qax5 Qaq Qaa.
Import QKU QEX QIm.
Import QaQ QaH.
Import QHZ Qbf.
Import QaxR.
Import QaxS QaxT.
Import Qax6 Qax8 QaxU QaxV Qax7.
Import QCX QDL Qax9 QaR QaW Qa3 QazT QaxQ QaxL QazU.
Import Parameters.
Import QazV QJS QFw QDo Qxm QzO QazW QaI Qbm QfS Qag QazX Qaaj QazY Qawu Qazd Qazf Qazg Qazh Qazj Qax1 Qazl QvJ QeH Qvd Qazv Qazw QEg Qawr Qaws QaS Qaww QUe QK9 Qax0 Qcn QG QgU QIX Qb07 Qi5 QI4 Qb08 Qb0B Qb0D Qb0E QTX QyJ QbL4 Qkt Qah Qb0F QbL9 QaxZ QaxB QaxA QbB.
Import list.
Lemma Yfsk {F}(deleting:bool)(start s:state 64 F):let body:=if deleting then Yi guestFn_jdel else Yi guestFn_jset in
code start=Yh ->reached QG.entry_call start body s ->exists tab key,Ya s(strlit "t")tab/\Ya s(strlit "key")key/\
(deleting=false ->exists val,Ya s(strlit "value")val).
Proof.
intros body C At.
assert(Kind:body=Yi guestFn_jset \/body=Yi guestFn_jdel)by(destruct deleting;auto).
destruct(YeM1 start s body C Kind At)as(k&f&x&xs&caller&ls&rt&Path&N&_& (vs&Args&Lookup&Tick) & ->).
unfold journal_name in N;apply Bool.orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;unfold lookup_code in Lookup;rewrite(YP _ _ C _ _ Path)in Lookup.
- assert(D:FLOOKUP Yh(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool eqn:Shape in Lookup;[injection Lookup as Ebody Els Ert;subst ls|discriminate Lookup].
apply andb_true_iff in Shape as(_&Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
inversion Rest2 as[|? c ? ? V Rest3];subst.
inversion Rest3;subst.
destruct(Yfh a(eq_sym A))as(tab& ->).
destruct(Yfh b(eq_sym B))as(key& ->).
destruct(Yfh c(eq_sym V))as(value& ->).
exists tab,key;split;[reflexivity|split;[reflexivity|intro;exists value;reflexivity]].
- assert(D:FLOOKUP Yh(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_jdel,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool eqn:Shape in Lookup;[injection Lookup as BodyEq Els Ert;subst ls|discriminate Lookup].
assert(Del:deleting=true)by(destruct deleting;[reflexivity|discriminate BodyEq]).
apply andb_true_iff in Shape as(_&Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
inversion Rest2;subst.
destruct(Yfh a(eq_sym A))as(tab& ->).
destruct(Yfh b(eq_sym B))as(key& ->).
exists tab,key;split;[reflexivity|split;[reflexivity|discriminate]].
Qed.
End QbLA.
Module QbLB.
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
Import QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qfh Qbm QaH Qad QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq QZ Qae Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 QuP SiteTracker Qet QawQ.
Import Permutation.
Import QawT QawS Qef Qeo QawU QawK Qfh Qdi.
Import lemmas.
Import QeW Q7Y Qs6 Qef QcQ Qi5 QaZp Qcq QY QaP.
Import QDo QIE Qcp Q7e QmF QnH Qt6 QtF Qp2 Q8n Q0a Qme QD0 Q9u Qawk QiN QeQ QI9 Qip Qab QyJ Ql7 QHl QFw Qawl QbJ QaB QEg Qaws Qawr.
Import Qawt Qawu Qaww Q8D QUe Qcn QbL Qcs Qax QfE QaS QG QzO Qax1 Qxm QnQ QeH Qag Qa7 QIX QFd QAD Qay QaR QapK Qb1 Qbq Qbd.
Import QI4 QaQ QacU QaA QaD QaH QaW.
Import QaxA Qax9 Qao.
Import QDL QaxB QiA QSL QaT QbB QaxQ QEX QaxL QgU QkZ QtH.
Lemma Yfsl {F}(s:state 64 F)f x xs ls rt:code s=Yh ->journal_name f=true ->QJ.entry_call s f(x::xs)(Yi guestFn_jset)ls rt ->f=strlit "jset" /\exists tab,Ya(set_locals ls(dec_clock s))(strlit "t")tab/\eval s x=Some(ValWord tab).
Proof.
intros C Name(vs&Args&Lookup&Tick).
change(extra.OPT_MMAP(eval s)(x::xs)=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;destruct(eval s x)as[v|]eqn:E in Args;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)xs)as[tail|]in Args;[|discriminate Args];injection Args as<-.
unfold journal_name in Name;apply Bool.orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f;unfold lookup_code in Lookup;rewrite C in Lookup.
- assert(D:FLOOKUP Yh(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool eqn:G in Lookup;[injection Lookup as<- <-|discriminate Lookup].
apply andb_true_iff in G as(_&Types);apply bool_decide_spec in Types;inversion Types as[|a b aa bb Sh Rest];subst.
destruct(Yfh v(eq_sym Sh))as(tab& ->);split;[reflexivity|exists tab;destruct tail as[|a[|b rest]];split;congruence||reflexivity].
- assert(D:FLOOKUP Yh(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_jdel,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;discriminate Lookup.
Qed.
End QbLB.
Module QbLC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import panLang.
Import Ast.
Import QN QT QU Qae Qad Qby Qap QZ QhF QdI Qbb Qas Qaq Qcp QeQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qbh QaR QbL2 Ql9 QgU QaD Qa3 QkA QbL3 QQ QJ Qaf Qab Qac QDx Qi5 QbL4 Qaxa Qaxc QDL Qxm QaI QTX Qfh QbL5 QaxZ QI4 Qt6 Qb9 QzO QbL6 QG QbLA QaxA Qbm Qaa QaxB QbLB QK9 Qax3.
Local Abbreviation direct_set off key value:=(panLang.Call(Some(None,None))(strlit "jset")[YeLx off;key;value]).
End QbLC.
Module QbLD.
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
Import QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qfh Qbm QaH Qad QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq QZ Qae Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 QuP SiteTracker Qet QawQ.
Import Permutation.
Import QawT QawS Qef Qeo QawU QawK Qfh Qdi.
Import lemmas.
Import QeW Q7Y Qs6 Qef QcQ Qi5 QgU QaD QaZp Qcq QY QaP.
Import QDo QIE Qcp Q7e QmF QnH Qt6 QtF Qp2 Q8n Q0a Qme QD0 Q9u Qawk QiN QeQ QI9 Qip Qab QyJ Ql7 QHl QFw Qawl QbJ QaB QEg Qaws Qawr.
Import Qawt Qawu Qaww Q8D QUe Qcn QbL Qcs Qax QfE QaS QG QzO Qax1 Qxm QnQ QeH QIX QdI QFs Qb07 Qb04 Qb09 Qax3 Qbe Qew Qah QaR Qa7 Qbv Qag.
Local Abbreviation destroy:=(Yi guestFn_destroy_storage).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation make_key:=(Yi guestFn_sk_make).
Local Abbreviation journal_del:=(Yi guestFn_jdel).
Import QaxL QHZ Qb0B Qb06 QSL QaxQ Qb05 QEX QaxS Qawg QGS QDL QCX QbL0 QbL6 QbL7 QbL2 QkA QhF Qby Qap QbL8 Qaa QG.
Import alignment.
Import Qvd QiN QIX QZD Ql9 Qa0 Qbf Qbg QbLC QaxA QiO QaC Qqo Ql3 Qaw.
Import lemmas.
Definition Yfsm:prog 64:=panLang.Call(Some(None,None))(strlit "jset")[YeLx 48;Var Local(strlit "h");Var Local(strlit "sl")].
Definition Yfsn:prog 64:=Seq(Store(Var Local(strlit "sl"))(Var Local(strlit "code")))
(Seq(Store(increment(strlit "sl")(n2w 8))(Var Local(strlit "code_len")))Yfsm).
Definition YH3:prog 64:=DecCall(strlit "sl")One(strlit "alloc")[Const(n2w 16)]Yfsn.
Local Lemma Yfso {F}(s t:state 64 F)de ve addr word:eval s de=Some(ValWord addr) ->eval s ve=Some(ValWord word) ->evaluate(Store de ve,s)=(None,t) ->locals t=locals s/\globals t=globals s/\forall p,p<>addr ->memory t p=memory s p.
Proof.
intros D V E;pose proof(Yabs s t de ve addr(panSem.Word word)D V E)as W.
destruct(store_step de ve s t None E)as[(X&_)|(_&d&v&m&_&_&_& ->)];[discriminate X|exact(conj eq_refl(conj eq_refl W))].
Qed.
End QbLD.
Module QHM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba FrameIterationWork Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 Qcl QaT QcP QbE Qbx Qrv Qao Qax QaX Qdm QPM Qcv QdM QpK Qbz Qiq QQh QAJ QdY Qde QbZ QkA Qew Qfw QdR Qns Qag Qcc QN4 QBK Qjr QRo Qbg Qbf.
Import QbU QQo Qbt ProtectedGlobal Qa2 Qak.
Import Qae QOx Qyk Qbm Qay QZ Qad QhF QZD Qpm Qbb QDx QaH QJ QaL.
Import lemmas.
Import extra.
Import QaZ QfH QeA Q4g Qcd Qzk QsK QaP Qb07 Qas Qa3 Qbh Qcp QeQ Qby Qql.
Definition YiJ:=match Yi guestFn_set_code with|DecCall _ _ _ _(Seq _(DecCall _ _ _ _ updates))=>updates|_=>panLang.Skip end.
End QHM.
Module Q5u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ Qaf Qaa QQ QZ Qap QkA QbLD QHM QcA Qpj QbJ QU Qay Qyk Qew.
Import asm.
Import Q7R.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Y49:exp 64:=Cmp Equal(Var Local(strlit "eq")) (panLang.Const(n2w 0)).
Definition Yfsp:=match YiJ with Seq _(DecCall _ _ _ _ body)=>body|_=>panLang.Skip end.
End Q5u.
Module QbLE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba FrameIterationWork Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 Qcl QaT QcP QbE Qbx Qrv Qao Qax QaX Qdm QPM Qcv QdM QpK Qbz Qiq QQh QAJ QdY Qde QbZ QkA Qew Qfw QdR Qns Qag Qcc QN4 QBK Qjr QRo Qbg Qbf.
Import QbU QQo Qbt ProtectedGlobal Qa2 Qak.
Import Qae QOx Qyk Qbm Qay QZ Qad QhF QZD Qpm Qbb QDx QaH QJ QaL.
Import lemmas.
Import extra.
Import QagO QiO.
Definition YYP:prog 64:=Seq(Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")])
(Seq(Store(increment(strlit "a")(n2w 48))(Var Local(strlit "h")))
(Seq(Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])(panLang.Return(Const(n2w 0))))).
End QbLE.
Module Q6B.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba FrameIterationWork Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 Qcl QaT QcP QbE Qbx Qrv Qao Qax QaX Qdm QPM Qcv QdM QpK Qbz Qiq QQh QAJ QdY Qde QbZ QkA Qew Qfw QdR Qns Qag Qcc QN4 QBK Qjr QRo Qbg Qbf.
Import QbU QQo Qbt ProtectedGlobal Qa2 Qak.
Import Qae QOx Qyk Qbm Qay QZ Qad QhF QZD Qpm Qbb QDx QaH QJ QaL.
Import lemmas.
Import extra.
Import QagO QiO.
Import QbLE Qait Qbo QbLD Qac Qpj.
Local Definition copy_a:prog 64:=Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Local Example copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)copy_a)[strlit "bal_accounts";strlit "bal_idx_accts"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfsq {F}(s t:state 64 F)hp hash ret:mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Ya s(strlit "h")hash ->evaluate(YYP,s)=(Some(panSem.Return ret),t) ->exists en fin value,reached YYP s(Yi guestFn_modify_state_commit)en/\
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) /\
Ya en(strlit "a")hp/\table_heap_frame s en hp(Yab hp(n2w 56)) /\
(forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(Yi guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\Yl t=Yl fin/\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold YYP in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydv q rest s _ _(Ymq q eq_refl)Run)as(u&Copy&Tail);pose proof(reached_child YYP s _ _ _ _(reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(Ydd2 s u(strlit "a")hp M H Al Fit Copy)as(Au&End&_&Fm&HighCopy).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(YlD(strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydv q rest u _ _(Ymq q eq_refl)Tail)as(v&Put&Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(Ybe u _ _ _ Au)).
destruct(QbLD.Yfso u v(increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc&G&W).
destruct(evaluate_invariants _ _ _ _ Put)as(D&_&Bt&_).
assert(Updated:table_heap_frame s v hp(Yab hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold Yo;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite Yq in Bound by(pose proof(w2n_lt Yz);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydv q rest v _ _(Ymq q eq_refl)Next)as(z&Commit&Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(Yc5 v z None _ _ Commit)as(p&ls&sh&value&fin&Ent&Body&Last&Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args&Get&Look&Tick).
assert(Fs:FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(Yi guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:Ya v(strlit "a")hp)by(unfold Ya;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as<-|discriminate Get].
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
pose proof(Ypj _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _(conj Body(conj Last _))))))).
- intros key Key;unfold Ya in Key;rewrite Loc,(YlD(strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as<-;reflexivity.
- eapply(Yd4w s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
pose proof copy_names as All;rewrite forallb_forall in All;exact(YbI key _(Ybx key 5)copy_a(All key K)s u None(proj1 M)Copy).
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(Yab hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yfsr {F}(s t:state 64 F)hp hash ret:mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Ya s(strlit "h")hash ->evaluate(YYP,s)=(Some(panSem.Return ret),t) ->exists en fin value,reached YYP s(Yi guestFn_modify_state_commit)en/\
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) /\
Ya en(strlit "a")hp/\table_heap_frame s en hp(Yab hp(n2w 56)) /\
(forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(Yi guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\Yl t=Yl fin.
Proof.
intros M HP Al Fit Hash Run;destruct(Yfsq s t hp hash ret M HP Al Fit Hash Run)as(en&fin&v&At&Key&A&Heap&Names&E&Last&_).
exists en,fin,v;auto 12.
Qed.
Import Qvi Qi3 Qax QfR.
End Q6B.
Module QbLF.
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
Import QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qfh Qbm QaH Qad QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq QZ Qae Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 QuP SiteTracker Qet QawQ.
Import Permutation.
Import QawT QawS Qef Qeo QawU QawK Qfh Qdi.
Import lemmas.
Import QeW Q7Y Qs6 Qef QcQ Qi5 QgU QaD QaZp Qcq QY QaP.
Import QDo QIE Qcp Q7e QmF QnH Qt6 QtF Qp2 Q8n Q0a Qme QD0 Q9u Qawk QiN QeQ QI9 Qip Qab QyJ Ql7 QHl QFw Qawl QbJ QaB QEg Qaws Qawr.
Import Qawt Qawu Qaww Q8D QUe Qcn QbL Qcs Qax QfE QaS QG QzO Qax1 Qxm QnQ QeH QIX QdI QFs Qb07 Qb04 Qb09 Qax3 Qbe Qew Qah QaR Qa7 Qbv Qag.
Local Abbreviation destroy:=(Yi guestFn_destroy_storage).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation make_key:=(Yi guestFn_sk_make).
Local Abbreviation journal_del:=(Yi guestFn_jdel).
Import QaxL QHZ Qb0B Qb06 QSL QaxQ Qb05 QEX QaxS Qawg QGS QDL QCX QbL0 QbL6 QbL7 QbL2 QkA QhF Qby Qap QbL8 Qaa QG.
Import alignment.
Import Qvd QiN QIX QZD Ql9 Qa0 Qbf Qbg QbLC QaxA QiO QaC Qqo Ql3 Qaw.
Import lemmas.
Import QbLD Qam QbLB QaxB Qbm Qbo Qjn Qac.
Theorem Yfss {F}(s t:state 64 F)hp tx hash codeptr n:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")codeptr ->Ya s(strlit "code_len")n ->evaluate(YH3,s)=(None,t) ->exists en fin val tab,reached YH3 s(Yi guestFn_jset)en/\
Ya en(strlit "t")tab/\Ya en(strlit "key")hash/\Ya en(strlit "value")hp/\
Yj en tx 48=Word tab/\table_heap_frame s en hp(Yab hp(n2w 16)) /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
evaluate(Yi guestFn_jset,en)=(Some(panSem.Return val),fin) /\Yl t=Yl fin/\forall a,w2n Yz<=w2n a ->memory en a=memory s a.
Proof.
intros Ms H Fit Ts Hs Code Len Run;pose proof(reached_root YH3 s)as At.
destruct(Yhf _ _ _ _ _ s t Run)as(args&p&ls&sh&val&z&last&Args&Look&Al&Stores& ->).
change(Some[ValWord(n2w 16)]=Some args)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
assert(Tick:clock s<>0)by(exact(YIk _ _ _ _ _ s _ Run)).
assert(Ent:QJ.entry_call s(strlit "alloc")[Const(n2w 16)]p ls sh)by(exists[ValWord(n2w 16)];auto).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(YdU en z(n2w 16)val(proj1 Ms)eq_refl Al)as(base&P&Size&Hi& -> &Mem&G)end.
change(Yo s base)in P;unfold Yo in H,P;rewrite H in P;injection P as<-;specialize(Size Fit);change(w2n hp+16<=w2n(Yab hp(n2w 16)))in Size.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent Al eq_refl eq_refl))as Start.
lazymatch type of Stores with evaluate(_,?entry)=_=>set(b:=entry)in*end.
assert(Sl:Ya b(strlit "sl")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cb:Ya b(strlit "code")codeptr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Code).
assert(Nb:Ya b(strlit "code_len")n)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
destruct(Ya3 _ _ _ _ Stores)as(u&S0&Tail);destruct(Ya3 _ _ _ _ Tail)as(v&S8&Put).
destruct(QbLD.Yfso b u(Var Local(strlit "sl"))(Var Local(strlit "code"))hp codeptr Sl Cb S0)as(Lu&Gu&W0).
assert(Su:Ya u(strlit "sl")hp)by(unfold Ya;rewrite Lu;exact Sl).
assert(Nu:Ya u(strlit "code_len")n)by(unfold Ya;rewrite Lu;exact Nb).
destruct(QbLD.Yfso u v(increment(strlit "sl")(n2w 8))(Var Local(strlit "code_len")) (hp+n2w 8)%w n(Ybe _ _ _ _ Su)Nu S8)as(Lv&Gv&W8).
pose proof(reached_child _ _ _ _ _ _ Start(seq_right_run _ _ _ _ S0))as Next.
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _ S8))as Visit.
assert(Global:globals v=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 16))))by(rewrite Gv,Gu;exact G).
assert(Ptr:Yo v(Yab hp(n2w 16)))by(unfold Yo;rewrite Global,FLOOKUP_UPDATE;reflexivity).
pose proof(Qbf.YbD _ _ _ _ Visit)as D.
pose proof(Qbg.reached_byte_order _ _ _ _ Visit)as B.
assert(Keep:forall addr,w2n addr+8<=w2n hp \/scratchStart<=w2n addr ->memory v addr=memory s addr).
{ intros addr Bound;rewrite W8,W0;[exact(f_equal(fun m=>m addr)Mem)|intro Eq;subst addr;change(w2n Yz)with scratchStart in Hi;lia|intro Eq;subst addr;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;change(w2n Yz)with 2952790016 in Hi;lia);change(w2n Yz)with scratchStart in Hi;lia]. }
destruct(Yc5 v last None _ _ Put)as(pc&env&rt&value&fin&EntJ&Body&Last&_).
pose proof(reached_child _ _ _ _ _ _ Visit(called_run _ _ _ _ _ _ _ EntJ))as Enter.
pose proof(YP _ _(proj1 Ms)_ _ Visit)as Cv.
assert(Fs:FLOOKUP Yh(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_jset,One)))by(vm_compute;reflexivity).
pose proof EntJ as(vs&Av&Lk&_);pose proof(Yaj v _ _ _ _ _ _ _ _ Cv Fs Lk)as ->.
destruct(Yfsl v(strlit "jset")(YeLx 48)[Var Local(strlit "h");Var Local(strlit "sl")]env rt Cv eq_refl EntJ)as(_&tab&Tab&Tv).
assert(Hv:Ya v(strlit "h")hash).
{ unfold Ya;rewrite Lv,Lu;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hs. }
assert(Sv:Ya v(strlit "sl")hp)by(unfold Ya;rewrite Lv;exact Su).
change(extra.OPT_MMAP(eval v)[YeLx 48;Var Local(strlit "h");Var Local(strlit "sl")]=Some vs)in Av.
cbn[extra.OPT_MMAP]in Av;rewrite Tv in Av;cbn[eval]in Av;rewrite Hv,Sv in Av;injection Av as<-.
unfold lookup_code in Lk;rewrite Cv,Fs in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <-|discriminate Lk].
assert(TvName:FLOOKUP(globals v)(strlit "ts")=Some(ValWord tx))by(rewrite Global,FLOOKUP_UPDATE;exact Ts).
pose proof(YeM2 v tx 48 tab TvName Tv)as Slot.
eexists;exists fin,value,tab;refine(conj Enter(conj Tab(conj eq_refl(conj eq_refl(conj(proj2 Slot)(conj _(conj _(conj Body(conj Last _))))))))).
- constructor;[exact H|exact Ptr|apply Ylx|lia| | |exact D|exact B|intros;apply Keep;auto];lazymatch goal with|- _=FLOOKUP(globals s)?k=>change(FLOOKUP(globals v)k=FLOOKUP(globals s)k);rewrite Global,FLOOKUP_UPDATE;reflexivity end.
- intros k Ne;change(FLOOKUP(globals v)k=FLOOKUP(globals s)k);rewrite Global,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros a High;apply Keep;right;exact High.
Qed.
Theorem Yfst {F}(s t:state 64 F)hp tx hash codeptr n:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")codeptr ->Ya s(strlit "code_len")n ->evaluate(YH3,s)=(None,t) ->exists en fin val tab,reached YH3 s(Yi guestFn_jset)en/\
Ya en(strlit "t")tab/\Ya en(strlit "key")hash/\Ya en(strlit "value")hp/\
Yj en tx 48=Word tab/\table_heap_frame s en hp(Yab hp(n2w 16)) /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
evaluate(Yi guestFn_jset,en)=(Some(panSem.Return val),fin) /\Yl t=Yl fin.
Proof.
intros M HP Max Ts Hash Code Len Run;destruct(Yfss s t hp tx hash codeptr n M HP Max Ts Hash Code Len Run)as(en&fin&v&tab&V&T&K&N&Slot&Heap&Names&E&Last&_).
exists en,fin,v,tab;auto 12.
Qed.
End QbLF.
Module QbLG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ Qaf Qaa QQ QZ Qap QkA QbLD QHM QcA Qpj QbJ QU Qay Qyk Qew.
Import asm.
Import Q7R.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Q5u Q6B QbLF Qbo Qac QY Qpj QU Qab Qad Qae QZ QbLE.
Open Scope N_scope.
Section Updates.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=YiJ.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,Yl y=Yl x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yo x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->
(forall k,List.In k[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(Yi guestFn_jset)x ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yj x tx 48=Word tab ->P x ->evaluate(Yi guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=Yi guestFn_get_account \/b=Yi guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.
Theorem Yfsu t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")n ->evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If Y49 YH3 panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]Yfsp).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall(u v:state 64 F)w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(Ydv g q s t ret Exit Run)as(u&Test&Rest).
pose proof(reached_root YiJ s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(Yqs _ _ _ _ Test)as[(flag&V&NZ&Install)| ->];[|exact Ps].
assert(Site:reached root s YH3 s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run Y49 YH3 panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp&H&Al&Max).
destruct(Yfst s u hp tx hash ptr n M H Max Ts Hash Code Len Install)as(x&fin&v&tab&Visit&T&K&Val&Slot&Fm&G&Ev&Back).
apply(Same fin u Back).
exact(Publish x fin v tab hp(Yn _ _ _ _ _ _ Site Visit)T K Val Slot(Transfer s x _ _ M Fm ltac:(intros k[<-|[<-|[]]];apply G;discriminate)Ps)Ev). }
assert(Address:forall key,Ya s(strlit "addr")key ->Ya u(strlit "addr")key)by(intros key K;unfold Ya;rewrite(YlD(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(YlD(strlit "h")g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&p&ls&sh&val&z&last&A&Look&Site&Ev&Body&E& ->).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Key:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as<-;reflexivity. }
pose proof(Account _ en z val(or_introl eq_refl)Site Key(Same u en eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(Pc:P c)by(exact(Same z c eq_refl Pz)).
assert(Hc:Ya c(strlit "h")hash)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,Ya s(strlit "addr")key ->Ya c(strlit "addr")key)by(intros key K;unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp&Ptr&Al&Max).
destruct(Yfsr c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)as(x&fin&v&Visit&Addr&Fresh&Frame&Keys&Exec&Back).
eapply(Same fin);[exact Back|].
exact(Account _ x fin v(or_intror eq_refl) (Yn _ _ _ _ _ _ Body Visit)
(fun key K=>Addr key(Ac key K)) (Transfer c x _ _(path_mapped _ _ _ _ M Body)Frame Keys Pc)Exec).
Qed.
End Updates.
End QbLG.
Module QbLH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qhv Qcp QbQ QaU Qnm Q0h Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qoy Qip QaI Qlx Qah Qac Qnq QN QJ Ql7 Qfh Qaf.
Import lemmas.
Import Qb73 Qbq Qa9 QaH QaQ QaW Qax9 Qnm QqJ QwG Qci.
Import Q18 QbL Qcs Qi3 QaM Qco Qao QpD Qfl QfE QaS QdA Qax Qbj QfR QhC SiteTracker Qab Qaa QJ.
Import QKZ QcN Qc6 QgU QaD QWY Qar QZ Qdz QZi QaA QY Qbe QbF QdB QaR.
Import QbKz QbKy Qb8R QbLG QHM Qbo QbKw QbKs.
Local Abbreviation publish:=(Yi guestFn_jset).
Local Abbreviation code_row:=(Build_record_table 48 32 32 8).
Example publish_frontier_checks:YjY[]publish=true/\Yhm publish=true/\
excludes_site Yl1 Ymb publish=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Yfsv {F}(en:state 64 F)written second tx dst key:=forall hp a d,Yo en hp ->YdQ en hp(YsS Yml written)[auth_row written a;auth_row second d] ->exists bs pl rows n bo arr log buf ws dir floor msg fence first packet stop owns,Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
Yf38 en dst/\Yb6 32 owns key/\
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\
Ybt en log/\YbO bs tx log bo arr floor/\w2n log+YJ<=w2n written/\
forall row,List.In row[auth_row written a;auth_row second d] ->forall c k,YZ row c k ->exists b len,owns b len/\w2n b<=w2n c/\w2n c+k<=w2n b+len.
Import QbKv QbI8 Qac QbKd.
End QbLH.
Module Q6C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba FrameIterationWork Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 Qcl QaT QcP QbE Qbx Qrv Qao Qax QaX Qdm QPM Qcv QdM QpK Qbz Qiq QQh QAJ QdY Qde QbZ QkA Qew Qfw QdR Qns Qag Qcc QN4 QBK Qjr QRo Qbg Qbf.
Import QbU QQo Qbt ProtectedGlobal Qa2 Qak.
Import Qae QOx Qyk Qbm Qay QZ Qad QhF QZD Qpm Qbb QDx QaH QJ QaL.
Import lemmas.
Import extra.
Import QaZ QfH QeA Q4g Qcd Qzk QsK QaP Qb07 Qas Qa3 Qbh Qcp QeQ Qby Qql QHM Qac QbP.
Local Definition deposit_hash_statement:=discard "keccak256"[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")].
Local Definition named:=strlit "heap_ptr"::[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].
Local Example hash_globals_checked:forallb(fun key=>call_global_check key(preserves_key key 6)deposit_hash_statement)named=true.
Proof. vm_compute;reflexivity. Qed.
Import alignment.
Lemma Yfsw {F} (s t:state 64 F)src len dst st pad out n a:code s=Yh ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->w2n out+32<=dimword 64 ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D L As Ap Rs Rp Ro Fit E.
pose proof(w2n_lt a)as Room.
apply(Ybmo s t src len dst st pad out n C St Pad D L As Ap ltac:(lia)ltac:(lia)Fit E(YiE a(memory s a))).
- unfold Yx3,Yin,YnF;cbn[YiE cells];destruct Ro;repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem Yfsx {F}(s t:state 64 F)hp n st pad frontier ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "code_len")n ->Yb5 s st pad frontier ->evaluate(Yi guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin,reached(Yi guestFn_set_code)s YiJ en/\
Ya en(strlit "h")hp/\Ya en(strlit "code_len")n/\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
Yo en(Yab hp(n2w 32)) /\w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yz/\
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
memaddrs en=memaddrs s/\be en=be s/\
(forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\
evaluate(YiJ,en)=(Some(panSem.Return ret),fin) /\Qac.Yl t=Qac.Yl fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&val&z&last&Args&Look&_&Al&At&Tail& ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(YdU en z(n2w 32)val(proj1 M)eq_refl Al)as(p&P&Grow&Limit& -> &Mem&G)end.
change(Yo s p)in P;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-.
specialize(Grow Fit);change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in*;destruct(Ydv q rest c last ret(Ymq q eq_refl)Tail)as(u&Hash&Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:Ya c(strlit "h")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "code_len")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:Yb5 c st pad frontier).
{ destruct Scratch as(St&Pd&Rest);unfold Yb5;unfold c;cbn[set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
destruct(Yc5 c u None _ _ Hash)as(hbody&hls&hsh&hval&hfin&Hen&Hrun&Hframe&Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs&pc&ls&sh&v&mid&fin&_&L&_&Eq&Hit&Updates& ->).
pose proof(YP _ _(proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(YPF(strlit "memeq")eq_refl vs pc ls sh L(set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(V:forall k w,k<>strlit "eq" ->Ya c k w ->Ya en k w).
{ intros k w Ne H;unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm&_&Bm&_).
assert(Keys:forall k,List.In k named ->FLOOKUP(globals u)k=FLOOKUP(globals c)k).
{ intros k K;pose proof hash_globals_checked as All;rewrite forallb_forall in All.
exact(YbI k _(@Ybx F k 6)deposit_hash_statement(All k K)c u None(YP _ _(proj1 M)_ _ At)Hash). }
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du&_&Bu&_).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V(strlit "h")hp ltac:(discriminate)D)|split;[exact(V(strlit "code_len")n ltac:(discriminate)Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold Yo;rewrite Ge,(Keys _(or_introl eq_refl));change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+intros k K;rewrite Ge,(Keys k(or_intror K));change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[cbn in K;intuition congruence|reflexivity].
+split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St&Pad&Ast&Ap&Sp&Pf).
eapply(Yfsw c u(Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h"))st pad hp n a(YP _ _(proj1 M)_ _ At)St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt Yz);lia.
Qed.
Theorem Yfsy {F}(s t:state 64 F)hp n st pad frontier ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "code_len")n ->Yb5 s st pad frontier ->evaluate(Yi guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin,reached(Yi guestFn_set_code)s YiJ en/\
Ya en(strlit "h")hp/\Ya en(strlit "code_len")n/\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
Yo en(Yab hp(n2w 32)) /\w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yz/\
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
memaddrs en=memaddrs s/\be en=be s/\
(forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a) /\
evaluate(YiJ,en)=(Some(panSem.Return ret),fin) /\Qac.Yl t=Qac.Yl fin.
Proof.
intros M HP Max Narg Layout Run.
destruct(Yfsx s t hp n st pad frontier ret M HP Max Narg Layout Run)as(en&fin&Hit&Hash&Len&Names&Ptr&Room&Keys&Dom&Byte&Mem&Updates&Last).
exists en,fin;refine(conj Hit(conj Hash(conj Len(conj Names(conj Ptr(conj Room(conj Keys(conj Dom(conj Byte(conj _(conj Updates Last))))))))))).
intros addr Low Bound;exact(Mem addr Low(or_introl Bound)).
Qed.
End Q6C.
Module Q19.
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
Import QT QN QJ Qax Qad Qcd Qan QG Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qbj Qkc Qcd Qav Qgu Qqs Qj1 Qix Qcw Qai Qau QbE QcG QfR.
Local Definition code_mark(p:prog 64):=match p with|DecCall k _ f _(Seq(panLang.Call _ name _)_)=>bool_decide(k=strlit "h" /\f=strlit "alloc" /\name=strlit "keccak256")
|_=>false end.
Example early_set_code_exclusion:forallb(YaG code_mark YJx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfsz {F} a b(s dest:state 64 F)p:code s=Yh ->excludes_site code_mark YJx a=true ->code_mark p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaU _ _ early_set_code_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem Yft0 {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->code_mark p=true ->reached QG.entry_call s p u ->Yb5 u Yc9 Yc8 YG.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yi guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yh)by exact(proj1 M).
destruct(Yfsz Yf3 _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Yfsz Ymr _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Yfsz YmX _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y7u entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Corollary Yft1 {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s(Yi guestFn_set_code)u ->Yb5 u Yc9 Yc8 YG.
Proof. intros M B Site;exact(Yft0 s u(Yi guestFn_set_code)M B eq_refl Site). Qed.
End Q19.
Module QbLI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbIb QIw Qcp QQW QY Qdc QdK QjC Q9E QbIz QbJ0 QbJ1 QbJ7 QbKc QbHk Qb3h QxK Qnm Qkx Qo3 QaU QyG Qco QaS QbKd.
Local Opaque arithmetic_reader arithmetic_read_only YeN bodyof Yh guestAst.
Import QbEC Qbo QbKs QbKv QjO Q0h.
Import QbLH QHM Q6C Q19 Qcd Qan Qkc Qqs Qj1.
Local Abbreviation YrY:=(Yi guestFn_set_code).
Definition code_family:=Eval vm_compute in grow_preparation 14[strlit "set_code"].
Definition code_member f:=existsb(fun k=>bool_decide(f=k))code_family.
Example code_avoids_evm:forallb(YaG Y6d code_member)(functions guestAst)=true/\excludes_site Y6d code_member YrY=true.
Proof. vm_compute;split;reflexivity. Qed.
End QbLI.
Module QbLJ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbKd QbKs QyG Qab QQ QJ Qaf Qaa Qao QdN QhC QpQ Qah Qac Qbe QcD QgI QaU Qci QU QN QT Qbt SiteTracker.
Local Opaque evaluate Yh guestAst arithmetic_reader arithmetic_read_only YeN bodyof.
Section Query.
Context {F}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Definition Yft2(allow:funname->bool):=forall site f xs u b ls rt o t,allow f=true ->reached root en site u ->YN site f xs ->QJ.entry_call u f xs b ls rt ->P u ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->Yaf o ->P t.
Theorem Yft3 depth:mapped en ->(forall x y:state 64 F,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->Yft2 YfrI ->Yft2(query_check depth).
Proof.
intros M Same Leaves;induction depth as[|depth IH];[exact Leaves|].
intros q f xs u b ls rt o t Ch At Here Ent Inv Ev Good.
destruct(YfsI depth f Ch)as[Leaf|Desc];[exact(Leaves q f xs u b ls rt o t Leaf At Here Ent Inv Ev Good)|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Ent)as Id;rewrite<-Id in Desc.
pose proof(YRW _ _ _ _ _ _ _ _ _ At Here Ent _ _(reached_root _ _))as Full.
set(e:=set_locals ls(dec_clock u))in*;assert(Me:mapped e)by exact Mu.
refine(YEt b e P Ylr(query_check depth)Me(fun x y _=>Same x y)_ _ Desc o t(Same u e eq_refl eq_refl eq_refl Inv)Ev ltac:(destruct o;[exact Good|contradiction])).
- intros site Check x r z Path Live Run Flow;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Same x z(Ydq no_reads Yhb site Check x z r(Yc2 _ _ _ _(proj1 Me)Path)Run)D B Live).
- intros site g args Allow Call x body loc sh r z Path Live Enter Run Flow.
exact(IH site g args x body loc sh r z Allow(Yn _ _ _ _ _ _ Full(Yac _ _ _ _ Path))Call Enter Live Run Flow).
Qed.
End Query.
End QbLJ.
Module QbLK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIf QbJg QCc QGM QbA Qaq Qa3 QZ QU QaB Qad QY Qas QJ Qaf QG QQ QtK QbI9 QhC SiteTracker QdK QjC QbHj QaU QN QT.
Import Qae Qao QbI8 Ql7 Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma Yft4 {F}(s t:state 64 F)written second hp tab:Yip s written second ->Yo s hp ->w2n written<=w2n second ->
(tab=written \/tab=second) ->
(forall c,w2n written<=w2n c ->w2n c+8<=w2n hp ->memory t c=memory s c) ->Yxb t tab=Yxb s tab.
Proof.
intros(h&a&d&H&A&Cap&G)P Order Which Keep.
unfold Yo in H,P;rewrite H in P;injection P as<-.
assert(Span:forall r,List.In r[auth_row written a;auth_row second d] ->w2n(Yx r)+88<=w2n h).
{ intros r I;exact(proj2(Yde s h r(Yx r)88(proj1(proj1 G r I))(or_introl(conj eq_refl eq_refl)))). }
assert(Range:w2n written<=w2n tab/\w2n tab+88<=w2n h).
{ destruct Which as[->| ->];split;try lia;[exact(Span _(or_introl eq_refl))|exact(Span _(or_intror(or_introl eq_refl)))]. }
apply YflN;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
Theorem Yft5 {F}(start parent gate:state 64 F)site xs written second tab:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct parent ->lreach Yct parent Yjz gate ->Ya gate(strlit "written")written ->FLOOKUP(globals start)Yhy=Some(ValWord(n2w 0)) ->YN site(strlit "recover_authority")xs ->w2n written<=w2n second ->(tab=written \/tab=second) ->forall u b ls rt o t,lreach Yjz gate site u ->Yip u written second ->QJ.entry_call u(strlit "recover_authority")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->Yaf o ->Yxb t tab=Yxb u tab.
Proof.
intros M Base Root Pre W Zero Here Order Which u b ls rt o t At Pair Ent E Good.
pose proof Pair as(hp&a&d&Ptr&_).
exact(Yft4 u t written second hp tab Pair Ptr Order Which(Yfoj start parent gate site xs written second M Base Root Pre W Zero Here
u b ls rt o t hp At Ent Pair Ptr E Good)).
Qed.
Import QbKo QbIa Q9E QbIy QpQ QdN QhC Qbe Qah Qac QcD Q1u Q18 QgI.
Theorem Yft6 {F}(start parent gate before chosen:state 64 F)written second tab key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct parent ->lreach Yct parent Yjz gate ->Ya gate(strlit "written")written ->FLOOKUP(globals start)Yhy=Some(ValWord(n2w 0)) ->lreach Yjz gate YC7 before ->w2n written<=w2n second ->(tab=written \/tab=second) ->Yip before written second ->Ya before(strlit "authority")(n2w 0) ->evaluate(YC7,before)=(None,chosen) ->Ya chosen(strlit "authority")key ->key<>n2w 0 ->
(forall site f xs u b ls rt o t,(f=strlit "warm_address" \/f=strlit "validate_authorization_checks") ->lreach YC7 before site u ->YN site f xs ->Yip u written second ->QJ.entry_call u f xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->Yaf o ->Yip t written second/\Yxb t tab=Yxb u tab) ->Yip chosen written second/\Yxb chosen tab<=w2n key.
Proof.
intros M Base Root Pre W Zero Select Order Which Pair K0 Run K Pos Other.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Pre))as Gate.
pose proof(path_mapped _ _ _ _ M Gate)as Mg.
pose proof(path_mapped _ _ _ _ Mg(Yac _ _ _ _ Select))as Mb.
set(P:=fun x:state 64 F=>Yip x written second/\Yxb x tab=Yxb before tab).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq Dom Byte(Rows&End);split;[exact(YYj x y written second Order Eq Dom Byte Rows)|].
rewrite<-End;apply YflN;unfold Yj;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Final:P chosen).
{ refine(YEt YC7 before P Ylr Yfrx Mb(fun x y _=>Same x y)_ _ selector_end_quote
None chosen(conj Pair eq_refl)Run Logic.I).
- intros q Leaf x o z Here Live Ev Good;destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
exact(Same x z(Ydq no_reads Yhb q Leaf x z o(Yc2 _ _ _ _(proj1 Mb)Here)Ev)D B Live).
- intros q f xs Write Here x b ls rt o z Path(Rows&End)Ent E Good.
unfold Yfrx in Write;apply existsb_exists in Write as(g&In&Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|In].
+pose proof(Yp0 _ _ _ _ _ _ Select Path)as Full.
split;[|rewrite<-End;exact(Yft5 start parent gate q xs written second tab M Base Root Pre W Zero Here
Order Which x b ls rt o z Full Rows Ent E Good)].
exact(YflF _ gate q xs written second Mg(eq_trans(YO1 _ _ _ _ Gate)Base)Order(Yfoj start parent gate q xs written second M Base Root Pre W Zero Here)x b ls rt o z Full Rows Ent E Good).
+assert(Kind:g=strlit "warm_address" \/g=strlit "validate_authorization_checks")by(destruct In as[<-|[<-|[]]];auto).
destruct(Other q g xs x b ls rt o z Kind Path Here Rows Ent E Good)as(Rows' &Keep);exact(conj Rows'(eq_trans Keep End)). }
destruct Final as(Final&End);exact(conj Final(Yfry before chosen written second tab key Mb Pair Which K0 Run K Pos End)).
Qed.
End QbLK.
Module QbLL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbIf QCc QGM QbA Qae Qao QJ Qaf QT QN QbI8 QQ QhC SiteTracker QbJ7 QbJ1 Qci Qab Qb9 Qcj Qas Qdc Ql7 Qa3 Qaq Qdy QaU Qjn QpQ QtK QU Qaa Qfh.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma Yft7 {F}(s t:state 64 F)hp top r:YaB s hp r ->YaB t top r ->Yxb t(Yx r)=Yxb s(Yx r).
Proof.
intros R T;unfold Yxb;rewrite(YqV _ _ _(YaQ _ _ _ R)),
(YqV _ _ _(YaQ _ _ _ T));reflexivity.
Qed.
Theorem Yft8 {F}(parent gate:state 64 F)written second site xs tab:mapped parent ->lreach Yct parent Yjz gate ->Yfn1 parent ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->(tab=written \/tab=second) ->YN site(strlit "warm_address")xs ->forall u b ls rt o t,lreach Yjz gate site u ->Yip u written second ->QJ.entry_call u(strlit "warm_address")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->Yaf o ->Yip t written second/\Yxb t tab=Yxb u tab.
Proof.
intros M Prefix Reg W S Which Here u b ls rt o t Path(hp&a&d&H&A&Cap&G)Ent E Good.
pose proof(Yac _ _ _ _(Yp0 _ _ _ _ _ _ Prefix Path))as At.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Ent)as Id.
change(b=Yi guestFn_warm_address)in Id;subst b.
set(e:=set_locals ls(dec_clock u))in*.
destruct(Reg site u xs _ ls rt At Here Ent)as(h&child&warm&Ptr&Max&Ev&Slot&Ready&Peers).
change(Yo u h)in Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Ge:YdQ e hp(YsS Yml written)[auth_row written a;auth_row second d]).
{ apply(Yxd u e hp hp _ _ G ltac:(lia)eq_refl eq_refl);reflexivity. }
destruct(Yfms e t child warm hp written second a d o Mu Ev Slot Ready H A Cap Ge(Peers gate written second a d Prefix Path W S G)E Good)as(top&Pt&Al&Size&New).
split;[exists top,a,d;auto|].
destruct Which as[->| ->].
- exact(Yft7 u t hp top _(proj1(proj1 G _(or_introl eq_refl)))(proj1(proj1 New _(or_introl eq_refl)))).
- exact(Yft7 u t hp top _(proj1(proj1 G _(or_intror(or_introl eq_refl))))(proj1(proj1 New _(or_intror(or_introl eq_refl))))).
Qed.
Import SourceSemantics Parameters.
Import QG QbLK Q1u QbIy QdK QjC.
Theorem Yft9 {F}(start parent gate before chosen:state 64 F)written second tab key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct parent ->lreach Yct parent Yjz gate ->Yfn1 parent ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->FLOOKUP(globals start)Yhy=Some(ValWord(n2w 0)) ->lreach Yjz gate YC7 before ->w2n written<=w2n second ->(tab=written \/tab=second) ->Yip before written second ->Ya before(strlit "authority")(n2w 0) ->evaluate(YC7,before)=(None,chosen) ->Ya chosen(strlit "authority")key ->key<>n2w 0 ->
(forall site xs u b ls rt o t,lreach YC7 before site u ->YN site(strlit "validate_authorization_checks")xs ->Yip u written second ->QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->Yaf o ->Yip t written second/\Yxb t tab=Yxb u tab) ->Yip chosen written second/\Yxb chosen tab<=w2n key.
Proof.
intros M Base Root Pre Reg W S Zero Select Order Which Pair K0 Run K Pos Validate.
refine(Yft6 start parent gate before chosen written second tab key M Base Root Pre W Zero Select Order Which Pair K0 Run K Pos _).
intros site f xs u b ls rt o t[->| ->]At Here Rows Ent E Good.
- exact(Yft8 parent gate written second site xs tab(path_mapped _ _ _ _ M Root)Pre Reg W S Which Here
u b ls rt o t(Yp0 _ _ _ _ _ _ Select At)Rows Ent E Good).
- exact(Validate site xs u b ls rt o t At Here Rows Ent E Good).
Qed.
End QbLL.
Module QbLM.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QdN Qbu Qds Qir QJ Qaf Qao Qbn Qah QN SiteTracker QfN QaU QDU.
Open Scope N_scope.
Import QhC QQ Qab Qaa Qbg.
Local Opaque evaluate Yh.
Import QbKp.
Theorem YftA {F} root(start:state 64 F)(P:state 64 F->Prop)mark leaf allow:mapped start ->
(forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->ProofBatch0063.QhC.YwE root start P q) ->
(forall q f xs,mark q=false ->allow f=true ->YN q f xs ->Yhn root start P q f xs) ->before_setter mark leaf allow root=true ->forall q t,P start ->lreach root start q t ->mark q=true ->P t.
Proof.
intros M Move Leaves Calls Check.
set(Lift:=fun x:state 64 F=>exists u,mapped u/\be u=be start/\P u/\Yy x=Yy u).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->Lift x ->Lift y).
{ intros x y Eq(u&Mu&B&Pu&E);exists u;repeat split;try apply Mu;auto;congruence. }
assert(Get:forall x:state 64 F,mapped x ->be x=be start ->Lift x ->P x).
{ intros x Mx Bx(u&Mu&B&Pu&E);apply(Move u x Mu E);[rewrite(proj2 Mx),(proj2 Mu);reflexivity|congruence|exact Pu]. }
assert(Pack:forall x:state 64 F,mapped x ->be x=be start ->P x ->Lift x)by(intros;exists x;auto).
intros q t Init Path Hit;pose proof(Yac _ _ _ _ Path)as Re.
apply(Get t(path_mapped _ _ _ _ M Re)(reached_byte_order _ _ _ _ Re)).
refine(Yfs1 mark leaf allow root start Lift Same _ _ root Check start q t(lr0 _ _) (Pack start M eq_refl Init)Path Hit).
- intros node Ok x r z At Live E Flow;pose proof(Yac _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack z(YQ _ _ _ _ E Mx)(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Leaves node Ok x r z At(Get x Mx B Live)E Flow).
- intros node f xs Off Ok Here x body ls rt r z At Live En E Flow;pose proof(Yac _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack z(YQ _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))
(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Calls node f xs Off Ok Here x body ls rt r z At(Get x Mx B Live)En E Flow).
Qed.
End QbLM.
Module QbLN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbIb QIw Qcp QQW QY Qdc QdK QjC Q9E QbIz QbJ0 QbJ1 QbJ7 QbKc QbHk Qb3h QxK Qnm Qkx Qo3 QaU QyG Qco QaS QbKd.
Local Opaque arithmetic_reader arithmetic_read_only YeN bodyof Yh guestAst.
Import Q0h QbLJ QbIf QbLK QbLL.
Lemma YftB {F}(s t:state 64 F)f args body ls rt r written second tab:mapped s ->w2n written<=w2n second ->(tab=written \/tab=second) ->YfrI f=true ->QJ.entry_call s f args body ls rt ->YfrK body(set_locals ls(dec_clock s))written second ->Yip s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->Yxb t tab=Yxb s tab.
Proof.
intros M Order Which Leaf Enter(Sets&Codes&Witness)Pair Run Good.
pose proof(entry_body _ _ _ _ _ _(proj1 M)Enter)as Id.
set(e:=set_locals ls(dec_clock s))in*.
pose proof Pair as(hp&a&d&H&A&Cap&G).
assert(Ge:YdQ e hp(YsS Yml written)[auth_row written a;auth_row second d]).
{ apply(Yxd s e hp hp _ _ G ltac:(lia)eq_refl eq_refl);reflexivity. }
assert(Fixed:forall top,YdQ t top(YsS Yml written)[auth_row written a;auth_row second d] ->Yxb t tab=Yxb s tab).
{ intros top New;destruct Which as[->| ->].
- exact(Yft7 s t hp top _(proj1(proj1 G _(or_introl eq_refl)))(proj1(proj1 New _(or_introl eq_refl)))).
- exact(Yft7 s t hp top _(proj1(proj1 G _(or_intror(or_introl eq_refl))))(proj1(proj1 New _(or_intror(or_introl eq_refl))))). }
unfold YfrI in Leaf;repeat rewrite Bool.orb_true_iff in Leaf;destruct Leaf as[[Reader|Empty]|Special].
- destruct Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
pose proof(YbV 8 f Reader _ _ _ _ Look e t r(proj1 M)Run)as Data.
apply YflN;unfold Yj;rewrite(f_equal fst Data:memory t=memory e);reflexivity.
- apply bool_decide_spec in Empty;subst f;rewrite YfrL in Id;subst body.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
+refine(Yft4 s t written second hp tab Pair H Order Which _).
intros c L U;exact(YWv e t hp rv M H Cap Run c ltac:(lia)).
+change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcCu(strlit "EvmErr")err _ _ Run)as(label&ex&v&At& -> &_).
pose proof(YaU Y6d YoO dispatch_nonfee_closed(Yi guestFn_acct_empty)e(Raise(strlit "EvmErr")ex)v(proj1 M)ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
- unfold YfrH in Special;repeat rewrite Bool.orb_true_iff in Special;destruct Special as[[Setter|Code]|Ws].
+apply bool_decide_spec in Setter;subst f;rewrite YfrM in Id;subst body.
destruct(YfrF s t args _ ls rt r written second hp a d M Order H A Cap G Enter(Sets e(reached_root _ _))Run Good)as(top&_&_&_&New);exact(Fixed top New).
+apply bool_decide_spec in Code;subst f;rewrite YfrN in Id;subst body.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
*destruct(Yfmo e t hp written second a d rv M Order H A Cap Ge(Codes e hp a d(reached_root _ _)H Ge)Run)as(top&_&_&_&New);exact(Fixed top New).
*change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcCu(strlit "EvmErr")err _ _ Run)as(label&ex&v&At& -> &_).
pose proof(YaU Y6d YoO dispatch_nonfee_closed(Yi guestFn_get_code)e(Raise(strlit "EvmErr")ex)v(proj1 M)ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
+apply bool_decide_spec in Ws;subst f;rewrite YfrO in Id;subst body.
refine(Yft4 s t written second hp tab Pair H Order Which _).
intros c L U;exact(Witness e t hp c r(reached_root _ _)(ex_intro _ hp(ex_intro _ a(ex_intro _ d(conj H(conj A(conj Cap Ge))))))H L U Run Good).
Qed.
Import QbKs.
Theorem YftC {F} root(en t:state 64 F)written second tab depth r:mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->(tab=written \/tab=second) ->YeN Ylr(query_check depth)root=true ->YfrK root en written second ->Yip en written second ->evaluate(root,en)=(r,t) ->Yaf r ->Yip t written second/\Yxb t tab=Yxb en tab.
Proof.
intros M Base Order Which Check Layout Pair Run Good.
set(P:=fun x:state 64 F=>Yip x written second/\Yxb x tab=Yxb en tab).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte(Rows&End);split;[exact(YYj x y written second Order Data Dom Byte Rows)|].
rewrite<-End;apply YflN;unfold Yj;now rewrite(f_equal fst Data:memory y=memory x). }
assert(Leaves:Yft2 root en P YfrI).
{ intros q f xs u b ls rt o z Leaf At Here Ent(Rows&End)E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(YRW _ _ _ _ _ _ _ _ _ At Here Ent _ _(reached_root _ _))as V.
assert(Sub:YfrK b(set_locals ls(dec_clock u))written second).
{ destruct Layout as(Sets&Codes&Witness);split;[|split].
- intros x X;exact(Sets _(Yn _ _ _ _ _ _ V X)).
- intros x h a d X;exact(Codes _ h a d(Yn _ _ _ _ _ _ V X)).
- intros x y h c o' X;exact(Witness _ y h c o'(Yn _ _ _ _ _ _ V X)). }
split;[exact(YfsF u z f xs b ls rt o written second Mu(eq_trans(YO1 _ _ _ _ At)Base)Order Leaf Ent Sub Rows E Flow)|].
exact(eq_trans(YftB u z f xs b ls rt o written second tab Mu Order Which Leaf Ent Sub Rows E Flow)End). }
refine(YEt root en P Ylr(query_check depth)M(fun x y _=>Same x y)_ _ Check r t(conj Pair eq_refl)Run ltac:(destruct r;[exact Good|contradiction])).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same x z(Ydq no_reads Yhb q Leaf x z o(Yc2 _ _ _ _(proj1 M)Path)E)D B Live).
- intros q f xs Allow Here x b ls rt o z Path Live Ent E Flow.
exact(Yft3 root en P depth M Same Leaves q f xs x b ls rt o z Allow(Yac _ _ _ _ Path)Here Ent Live E Flow).
Qed.
Example validate_end_quote:YeN Ylr(query_check 5)(Yi guestFn_validate_authorization_checks)=true.
Proof. vm_compute;reflexivity. Qed.
Import QbIy QbKt Qvu QbG Qya Qau.
Theorem YftD {F}(start parent gate before chosen:state 64 F)written second tab key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct parent ->lreach Yct parent Yjz gate ->Yfn1 parent ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->FLOOKUP(globals start)Yhy=Some(ValWord(n2w 0)) ->lreach Yjz gate YC7 before ->w2n written<=w2n second ->(tab=written \/tab=second) ->Yip before written second ->Ya before(strlit "authority")(n2w 0) ->evaluate(YC7,before)=(None,chosen) ->Ya chosen(strlit "authority")key ->key<>n2w 0 ->
(forall k,List.In k YzQ ->YhR start k) ->
(forall v,reached Yct parent YvV v ->Y8 v) ->
(forall site xs u b ls rt,lreach YC7 before site u ->YN site(strlit "validate_authorization_checks")xs ->QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->YfsK b(set_locals ls(dec_clock u))written second) ->Yip chosen written second/\Yxb chosen tab<=w2n key.
Proof.
intros M Base Root Pre Reg W S Zero Select Order Which Pair K0 Run K Pos Constants Arena Validate.
refine(Yft9 start parent gate before chosen written second tab key M Base Root Pre Reg W S Zero Select
Order Which Pair K0 Run K Pos _).
intros site xs u b ls rt o t Path Here Rows Ent E Good.
pose proof(Yac _ _ _ _(Yp0 _ _ _ _ _ _ Select Path))as At.
pose proof(YRW _ _ _ _ _ _ _ _ _ At Here Ent _ _(reached_root _ _))as V.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _(Yac _ _ _ _ Pre)At))as U.
pose proof(entry_body _ _ _ _ _ _(YP _ _(proj1 M)_ _ U)Ent)as Id.
pose proof(YfsL start parent gate _ written second(strlit "validate_authorization_checks")b M Base Root Constants Arena Pre W V
ltac:(change(account_query(strlit "validate_authorization_checks")=true);vm_compute;reflexivity)Id(Validate site xs u b ls rt Path Here Ent))as Layout.
assert(B:bodyof(strlit "validate_authorization_checks")=Yi guestFn_validate_authorization_checks)by(vm_compute;reflexivity).
rewrite B in Id;subst b.
exact(YftC _(set_locals ls(dec_clock u))t written second tab 5 o(path_mapped _ _ _ _ M U)
(eq_trans(YO1 _ _ _ _ U)Base)Order Which validate_end_quote Layout(YYj u _ written second Order eq_refl eq_refl eq_refl Rows)E Good).
Qed.
End QbLN.
Module QbLO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ.
Import QbIb QbLK QbIf.
Theorem YftE {F}(en gate:state 64 F)ev written second tab site f xs:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->lreach Yct en Yjz gate ->w2n written<=w2n second ->(tab=written \/tab=second) ->Yo4 f=true ->forall u b ls rt r t,lreach Yjz gate site u ->Yip u written second ->QJ.entry_call u f xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yip t written second/\Yxb t tab=Yxb u tab.
Proof.
intros M Ev Low Room Prefix Order Which Fee u b ls rt r t Path Pair Enter Run.
pose proof(Yac _ _ _ _(Yp0 _ _ _ _ _ _ Prefix Path))as At.
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ en _ _(proj1 M)delegation_keeps_active At))as G.
assert(Member:fee_member f=true)by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(YAn _ _ charge_heap_check _ _ _ _ _ _ C Enter Member)as Stable.
pose proof(Yar _ _ charge_heap_check(_,set_locals ls(dec_clock u))C Stable _ _ Run)as HPtr.
pose proof Pair as(hp&a&d&Ptr&Al&Max&_).
assert(Top:Yo t hp)by(unfold Yo;rewrite HPtr;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Keep:forall cell,w2n written<=w2n cell ->w2n cell+8<=w2n hp ->memory t cell=memory u cell).
{ intros cell _ Below.
assert(Away:forall i,List.In i[64;72;184;192] ->cell<>(ev+n2w i)%w).
{ intros i In Eq;assert(Small:i<280)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
subst cell;rewrite Yq in Below by lia;change(w2n hp<=scratchStart)in Max;lia. }
pose proof(YRB u f xs b ls rt ev cell C(eq_trans G Ev)Away Fee Enter)as Safe.
exact(Yg3 b(set_locals ls(dec_clock u))cell C Safe(_,set_locals ls(dec_clock u))(reached_root _ _)(checked_callee u f xs b ls rt C Enter)_ _ Run). }
split;[exact(YuJ u t written second hp hp Pair Ptr Top Al ltac:(lia)D B Keep Order)|exact(Yft4 u t written second hp tab Pair Ptr Order Which Keep)].
Qed.
End QbLO.
Module QbLP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbIb QIw Qcp QQW QY Qdc QdK QjC Q9E QbIz QbJ0 QbJ1 QbJ7 QbKc QbHk Qb3h QxK Qnm Qkx Qo3 QaU QyG Qco QaS QbKd.
Local Opaque arithmetic_reader arithmetic_read_only YeN bodyof Yh guestAst.
Import Q0h QbLJ QbIf QbLK QbLL.
Import QbLM QbLN QbIy QbKp QbLO QbKt Qvu QbG Qya Qau.
Example account_exists_end_quote:YeN Ylr(query_check 5)(Yi guestFn_account_exists)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YftF {F}(start parent gate chosen u:state 64 F)ev written second site(key:word 64):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct parent ->FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->lreach Yct parent Yjz gate ->Ya gate(strlit "written")written ->lreach Yjz gate YiA chosen ->w2n written<=w2n second ->Yip chosen written second ->Yxb chosen written<=w2n key ->lreach YiA chosen site u ->Yfs2(strlit "written")site=true ->
(forall k,List.In k YzQ ->YhR start k) ->
(forall v,reached Yct parent YvV v ->Y8 v) ->
(forall q xs x b ls rt,lreach YiA chosen q x ->YN q(strlit "account_exists")xs ->QJ.entry_call x(strlit "account_exists")xs b ls rt ->YfsK b(set_locals ls(dec_clock x))written second) ->Yip u written second/\Yxb u written<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Prefix W Suffix Order Pair Bound Site Hit Constants Arena Reg.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prefix))as Gate.
pose proof(Yn _ _ _ _ _ _ Gate(Yac _ _ _ _ Suffix))as Chosen.
pose proof(path_mapped _ _ _ _ M Chosen)as Mc.
set(P:=fun x:state 64 F=>Yip x written second/\Yxb x written<=w2n key).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte(Rows&End);split;[exact(YYj x y written second Order Data Dom Byte Rows)|].
assert(Keep:Yxb y written=Yxb x written).
{ apply YflN;unfold Yj;now rewrite(f_equal fst Data:memory y=memory x). }
now rewrite Keep. }
refine(YftA YiA chosen P(Yfs2(strlit "written"))Ylr Yfs3
Mc(fun x y _=>Same x y)_ _(proj1 authority_setter_prefixes)site u(conj Pair Bound)Site Hit).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same x z(Ydq no_reads Yhb q Leaf x z o(Yc2 _ _ _ _(proj1 Mc)Path)E)D B Live).
- intros q f xs Off Ok Here x b ls rt o z Path(Rows&End)Ent E Good.
pose proof(Yp0 _ _ _ _ _ _ Suffix Path)as Full.
pose proof(Yn _ _ _ _ _ _ Gate(Yac _ _ _ _ Full))as ToX.
pose proof(path_mapped _ _ _ _ M ToX)as Mx.
destruct(Yo4 f)eqn:Fee.
+destruct(YftE parent gate ev written second written q f xs(path_mapped _ _ _ _ M Root)Ev EvLo EvHi
Prefix Order(or_introl eq_refl)Fee x b ls rt o z Full Rows Ent E)as(Pz&Keep);split;[exact Pz|now rewrite Keep].
+destruct(arithmetic_reader 8 f)eqn:Read.
*destruct Ent as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same x z(YbV 8 f Read _ _ _ _ Look(set_locals ls(dec_clock x))z o(proj1 Mx)E)D B(conj Rows End)).
*assert(Name:f=strlit "account_exists").
{ unfold Yfs3 in Ok;apply existsb_exists in Ok as(g&In&Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]];try reflexivity;vm_compute in Fee,Read;congruence. }
subst f;pose proof(entry_body _ _ _ _ _ _(proj1 Mx)Ent)as Id.
pose proof(YRW _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Full)Here Ent _ _(reached_root _ _))as V.
pose proof(YfsL start parent gate _ written second(strlit "account_exists")b M Base Root Constants Arena Prefix W V
ltac:(vm_compute;reflexivity)Id(Reg q xs x b ls rt Path Here Ent))as Layout.
assert(B:bodyof(strlit "account_exists")=Yi guestFn_account_exists)by(vm_compute;reflexivity).
rewrite B in Id;subst b.
destruct(YftC _(set_locals ls(dec_clock x))z written second written 5 o Mx(eq_trans(YO1 _ _ _ _ ToX)Base)Order(or_introl eq_refl)account_exists_end_quote Layout(YYj x _ written second Order eq_refl eq_refl eq_refl Rows)E Good)as(Pz&Keep);split;[exact Pz|rewrite Keep;exact End].
Qed.
End QbLP.
Module QbLQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbIb QIw Qcp QQW QY Qdc QdK QjC Q9E QbIz QbJ0 QbJ1 QbJ7 QbKc QbHk Qb3h QxK Qnm Qkx Qo3 QaU QyG Qco QaS QbKd.
Local Opaque arithmetic_reader arithmetic_read_only YeN bodyof Yh guestAst.
Import Q0h QbLJ QbIf QbLK QbLL.
Import QbLM QbLN QbIy QbKp QbLO QbKt Qvu QbG Qya Qau.
Import Q1u QO0 QbLP.
Lemma YftG {F} root(gate before chosen:state 64 F)key:lreach root gate Y0v before ->evaluate(YC7,before)=(None,chosen) ->Ya chosen(strlit "authority")key ->key<>n2w 0 ->lreach root gate YC7 before/\lreach root gate YiA chosen.
Proof.
intros P Run K NZ;destruct selection_shapes as(_&_&_&_&Shape&_);rewrite Shape in P.
split;[exact(lrs _ _ _ _ _ _ P(l_seql _ _ _))|].
pose proof(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Run))as Tail.
pose proof(lrs _ _ _ _ _ _ Tail(l_seql _ _ _))as IfAt.
assert(Guard:eval chosen YfmW=Some(ValWord(n2w 1))).
{ cbn[YfmW eval];rewrite K;change(Some(ValWord(if negb(bool_decide(key=n2w 0))then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));destruct(bool_decide(key=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|reflexivity]. }
exact(lrs _ _ _ _ _ _ IfAt(l_branch _ _ _ _ _ Guard)).
Qed.
Definition YftH {F}(gate:state 64 F)written second:=forall q f xs u b ls rt,lreach Yjz gate q u ->account_query f=true ->YN q f xs ->QJ.entry_call u f xs b ls rt ->YfsK b(set_locals ls(dec_clock u))written second.
End QbLQ.
Module QbLR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbIb QIw Qcp QQW QY Qdc QdK QjC QbJg Q9E QbIz QbJ0 QbJ1 QbJ7 QbKe QbKd QbKs QbJi QbJh QbHk QyG QbG Qvu Qya Qau Qc4 Qdx QbKc QbKt QbKw QbKv QbLI QbLH QHM QbEB QbLQ QbIe Qiw.
Definition YftI F:=prog 64 ->state 64 F ->word 64 ->word 64 ->Prop.
Definition YftJ F:=prog 64 ->state 64 F ->prog 64 ->list(exp 64) ->word 64 ->word 64 ->Prop.
Definition YftK {F}(query:YftI F)root(gate:state 64 F)site f xs written second:=forall u b ls rt,lreach root gate site u ->QJ.entry_call u f xs b ls rt ->let e:=set_locals ls(dec_clock u)in
query b e written second.
Definition YftL {F}:=YftK(@YfsK F).
Local Opaque arithmetic_reader arithmetic_read_only YeN guestAst Yh.
Lemma YftM f:account_query f=true ->query_check 5 f=true.
Proof.
intros Q;unfold account_query in Q;apply existsb_exists in Q as(k&K&Eq).
apply bool_decide_spec in Eq;subst f.
pose proof YfrJ as C;rewrite forallb_forall in C.
apply C;now apply in_map.
Qed.
Definition YftN F:=state 64 F ->word 64 ->Prop ->Prop.
Definition YftO {F}:YftN F:=fun _ _ claim=>claim.
Definition YftP {F}(guard:YftN F)(query:YftI F)root(gate:state 64 F)site xs written second:=forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "increment_nonce")xs b ls rt ->let e:=set_locals ls(dec_clock u)in(forall x,reached b e(Yi guestFn_get_account)x ->query(Yi guestFn_get_account)x written second) /\
(forall x,reached b e(Yi guestFn_modify_state_commit)x ->guard x written(YfsR x written second)).
Definition YftQ {F}(guard:YftN F)(query:YftI F)root(gate:state 64 F)site xs written second:=forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "set_code")xs b ls rt ->let e:=set_locals ls(dec_clock u)in
exists tx,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
(forall v x tab hash,reached b e YiJ v ->Ya v(strlit "h")hash ->reached YiJ v(Yi guestFn_jset)x ->Ya x(strlit "key")hash ->Yj x tx 48=Word tab ->guard x written(Yfsv x written second tx tab hash)) /\
(forall x,reached b e(Yi guestFn_get_account)x ->query(Yi guestFn_get_account)x written second) /\
(forall x,reached b e(Yi guestFn_modify_state_commit)x ->guard x written(YfsR x written second)).
Lemma YftR f:Yfl7 f=true ->Yo4 f=false ->account_query f=false ->f<>strlit "warm_address" ->bool_decide(f=strlit "get_code")=false ->bool_decide(f=strlit "htab_set")=false ->bool_decide(f=strlit "recover_authority")=false ->bool_decide(f=strlit "increment_nonce")=false ->f=strlit "set_code".
Proof.
intros W;unfold Yfl7 in W;apply existsb_exists in W as(k&K&Eq);apply bool_decide_spec in Eq;subst f.
repeat destruct K as[<-|K];try contradiction;vm_compute;intuition congruence.
Qed.
Definition YftS {F}(guard:YftN F)(lookup:YftJ F)(query:YftI F)(en:state 64 F):=forall gate written second,lreach Yct en Yjz gate ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->forall site f xs,Yfl7 f=true ->Yo4 f=false ->YN site f xs ->f<>strlit "warm_address" ->if bool_decide(f=strlit "get_code")then lookup Yjz gate site xs written second
else if bool_decide(f=strlit "htab_set")then True
else if bool_decide(f=strlit "recover_authority")then True
else if account_query f then YftK query Yjz gate site f xs written second
else if bool_decide(f=strlit "increment_nonce")then YftP guard query Yjz gate site xs written second
else YftQ guard query Yjz gate site xs written second.
Example no_loop_get_account:allcalls(strlit "get_account")Yjz=[].
Proof. vm_compute;reflexivity. Qed.
End QbLR.
Module QbLS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbT Qag Qax QaT QcG Qa7 Qbi QQ Qaf QJ Qaa QG Qbv Qc1 QeL Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yh.
Import lemmas.
Import alignment.
Import QbJa QbI3 QVw QM3 QbKf QbKe QCc QGM QbI8 Qjn QbJ0 QtK QEy QgJ QaR QaD QeH Qc4 Qdx Qav Qaj Qaz Qcl Qb7 Qc9 Qts SiteTracker QcG QQ Qa6 QaA Qaq Qas Qar.
Import QbKk QU Qd0 Qad Qao.
Local Opaque evaluate Yh guestAst Yfc YfjG.
Import QbKl Qdz QcN QbLH QbKv QbF QZi QjH QL8 QiG Qb8R QdB QaI QaP.
Lemma YftT {F}(start en gate u:state 64 F)written p log:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct en ->lreach Yct en Yjz gate ->Ya gate(strlit "written")written ->reached Yjz gate p u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ybt u log/\w2n log+YJ<=w2n written.
Proof.
intros M Base Root Prefix W Here J.
destruct(Yfrp start en gate written M Base Root Prefix W)as(st&key&j&Visit&Path&_&Initial&_&Old).
pose proof(Yn _ _ _ _ _ _ Path Here)as Full.
assert(Keep:forall k,Y5t k ->FLOOKUP(globals u)k=FLOOKUP(globals st)k).
{ intros k[Stable All];exact(proj2(Yal _ _ All _ _ _ _(YP _ _(proj1 M)_ _ Visit)Stable Full)). }
destruct journal_globals_fixed as(Journal&Capacity).
rewrite(Keep _ Journal),Initial in J;injection J as<-.
destruct(YAU start st M Base Visit)as(buf&actual&stop& (_&_&Cap&_) &_).
split;[unfold Ybt;rewrite(Keep _ Journal),(Keep _ Capacity);auto|exact Old].
Qed.
Lemma YftU {F}(u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->forall hp a d,Yo u hp ->YdQ u hp(YsS Yml written)[auth_row written a;auth_row second d] ->Ybs u bs pl rows n bo arr tx log buf ws dir floor msg fence first(Ym0 owns[auth_row written a;auth_row second d])packet(w2n stop-w2n packet).
Proof.
intros Layout hp a d Ptr Pair;split.
- exact(Yfrb u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair).
- destruct Layout as(h&aa&dd&X&_&_&_&_&_&_&_&Scan&_).
destruct Scan as(T&h0&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q& ((Packet&_) &_) &IX).
exists h0,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.
Lemma YftV size(owns:word 64->N->Prop)peers key:Yb6 size owns key ->Yb6 size(Ym0 owns peers)key.
Proof.
intros(Fit&Words);split;[exact Fit|intros c At].
destruct(Words c At)as(b&n&O&Cell);exists b,n;split;[left;exact O|exact Cell].
Qed.
Theorem YftW {F}(start en gate u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct en ->lreach Yct en Yjz gate ->Ya gate(strlit "written")written ->reached Yjz gate(Yi guestFn_modify_state_commit)u ->Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->QZi.commit_rows u tx fence ->Ya u(strlit "addr")key ->Yb6 20 owns key ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n msg+176<=w2n packet ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->YbO bs tx log bo arr floor ->YfsR u written second.
Proof.
intros M Base Root Prefix W At Layout Rows Key Owned Regions Room J Geometry hp a d Ptr Pair.
destruct(YftT start en gate u written _ log M Base Root Prefix W At J)as(Names&Old).
exists bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,msg,fence,first,packet,stop,(Ym0 owns[auth_row written a;auth_row second d]),key.
split;[exact(YftU u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair)|].
split;[exact Rows|split;[exact Key|split;[apply YftV;exact Owned|]]].
split;[intros b len R;left;exact(Regions b len R)|split;[exact Room|split;[exact Names|split;[exact Geometry|split;[exact Old|]]]]].
intros row I c k Seg;exists c,k;split;[right;exists row;auto|lia].
Qed.
Theorem YftX {F}(u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->forall hp a d,Yo u hp ->YdQ u hp(YsS Yml written)[auth_row written a;auth_row second d] ->Yfrr u written second a d.
Proof.
intros Layout Regions hp a d Ptr Pair.
exists bs,tx,msg,fence,first,(Ym0 owns[auth_row written a;auth_row second d]).
split;[exact(Yfrb u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair)|].
split;[exists 64;split;[lia|left;apply Regions;left;apply QgJ.active_key_region]|].
intros row I c k Seg;exists c,k;split;[right;exists row;auto|lia].
Qed.
End QbLS.
Module QbLT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbIb QIw Qcp QQW QY Qdc QdK QjC QbJg Q9E QbIz QbJ0 QbJ1 QbJ7 QbKe QbKd QbKs QbJi QbJh QbHk QyG QbG Qvu Qya Qau Qc4 Qdx QbKc QbKt QbKw QbKv QbLI QbLH QHM QbEB QbLQ QbIe Qiw QbLR QbKl Qnm.
Definition YftY {F} root(gate:state 64 F)site xs written second:=forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "get_code")xs b ls rt ->forall hp a d,Yo u hp ->YdQ u hp(YsS Yml written)
[auth_row written a;auth_row second d] ->Yfrr(set_locals ls(dec_clock u))written second a d.
Definition YftZ {F} b(e:state 64 F)written second:=
(forall v,reached b e(Yi guestFn_htab_set)v ->YfrY v written second) /\
(forall v hp a d,reached b e(Yi guestFn_get_code)v ->Yo v hp ->YdQ v hp(YsS Yml written)[auth_row written a;auth_row second d] ->Yfrr v written second a d).
Import QbLS Qdz QaD.
Definition Yfta {F}(s:state 64 F)(written:word 64):=forall log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ybt s log/\ w2n log+YJ<=w2n written.
Definition Yftb {F}:YftN F:=fun s written claim=>Yfta s written ->claim.
Definition Yftc {F}:=YftS(@Yftb F) (@YftY F)(@YftZ F).
Local Opaque evaluate arithmetic_reader bodyof guestAst Yh.
End QbLT.
Module QbLU.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QtI Qd0 Qeq Qbc Qab Q0O Qah Qbe QJ Qaf QN QT SiteTracker Qci Qor QMS QdI Qam Qeb QsL Qaa QQ Qbb Qae QaC Qaw QbQ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst arithmetic_reader arithmetic_read_only.
Import Qnq QbKi Qas QoX QbI2 Qao Q5O QaR Ql7 Qae QmI QaI QaW Qbq QAe QbT Qoy QZ Qaq Qak QY QaH Qab QaQ QU Qad Qb1 Qbo Qa9 QWY Qar QbF.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QgK QRu Qd6 Qaz Qjn QGM QbA Qdc QCc QIw QbKE QbKl QbKe QbJ0.
Import SourceSemantics Parameters.
Import QbKm Qa7 Qbi Qag QG QbI8 Qav Qaj QtK QbIA Qaz Qbv.
Import QbKq QbKr QbKd Qci QbKg QbLT Qvd.
Definition Yftd {F} root(e:state 64 F)written second:=
(forall g u,In g Yfre ->reached root e(bodyof g)u ->YfrY u written second) /\
(forall u hp a d,reached root e getcode u ->Yo u hp ->YdQ u hp(YsS Yml written)[auth_row written a;auth_row second d] ->Yfrr u written second a d).
Lemma Yfte {F}(s:state 64 F)ls written second:YfrY s written second ->YfrY(set_locals ls(dec_clock s))written second.
Proof.
intros Rows hp a d H Group;set(e:=set_locals ls(dec_clock s))in*.
assert(G0:YdQ s hp(YsS Yml written)[auth_row written a;auth_row second d]).
{ apply(Yxd e s hp hp _ _ Group(N.le_refl _)eq_refl eq_refl);reflexivity. }
destruct(Rows hp a d H G0)as(bs&tx&msg&fence&first&owns&Tables&Cover).
exists bs,tx,msg,fence,first,owns;split;[|exact Cover].
pose proof Tables as(top&os&fs&ws&P&Al&Cap&_).
apply(YFN s e bs tx msg fence first top top owns Tables P P Al ltac:(lia));reflexivity.
Qed.
Theorem Yftf input ctxt s0 k en gate written second f e:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yct en ->lreach Yct en Yjz gate ->Ya gate(strlit "written")written ->w2n written<=w2n second ->reached Yjz gate(bodyof f)e ->account_query f=true ->Yftd(bodyof f)e written second ->YftZ(bodyof f)e written second.
Proof.
intros D start Root Pre W Order Visit Q(Accounts&Codes);split;[|exact Codes].
assert(C:code e=Yh)by exact(YP QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _(Yac _ _ _ _ Pre)Visit))).
intros v Hit;destruct(YfsD f e v Q C Hit)as(q&u&xs&ls& (At&Here& ->) & [Acct|Code]).
- destruct Acct as(g&Name&Entry);exact(Yfte u ls written second(Accounts g u Name Entry)).
- destruct Code as(getter&Enter&Path).
refine(YfsE input ctxt s0 k en gate written second getter q u xs ls D Root Pre W Order(Yn _ _ _ _ _ _ Visit Enter)Path Here _).
intros hp a d H G;exact(Codes getter hp a d Enter H G).
Qed.
End QbLU.
Module QbLV.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QtI Qd0 Qeq Qbc Qab Q0O Qah Qbe QJ Qaf QN QT SiteTracker Qci Qor QMS QdI Qam Qeb QsL Qaa QQ Qbb Qae QaC Qaw QbQ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst arithmetic_reader arithmetic_read_only.
Import Qnq QbKi Qas QoX QbI2 Qao Q5O QaR Ql7 Qae QmI QaI QaW Qbq QAe QbT Qoy QZ Qaq Qak QY QaH Qab QaQ QU Qad Qb1 Qbo Qa9 QWY Qar QbF.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QgK QRu Qd6 Qaz Qjn QGM QbA Qdc QCc QIw QbKE QbKl QbKe QbJ0.
Import SourceSemantics Parameters.
Import QbKm Qa7 Qbi Qag QG QbI8 Qav Qaj QtK QbIA Qaz Qbv.
Import QbKq QbKr QbKd Qci QbKg QbLT Qvd.
Import QbLU QyG QbLR QbIb Q9n QbJ7 QbLS QeJ Qar QaA QaI.
Definition Yftg {F}(en:state 64 F):=forall gate written second,lreach Yct en Yjz gate ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->Yftd Yjz gate written second.
End QbLV.
Module QbLW.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QbV.
Import lemmas.
Import Qpm QeA Qbb QakI Q6l QcX QjU Qv3 QaZ QaC.
Definition output_window {F}(s:state 64 F)(rec:word 64):=exists size,Ya s(strlit "out_size")size/\(size=n2w 0 \/exists base off,eval s(Ya9(strlit "ev")24)=Some(ValWord base) /\Ya s(strlit "out_start")off/\
w2n(base+off)%w+w2n size<=w2n rec).
Lemma copied_message_output {F}(s t:state 64 F)ev rec tail:code s=Yh ->Yjo ev rec tail ->output_window s rec ->evaluate(Yso,s)=(None,t) ->forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros C Geo(size&Size&Window)Run.
destruct(Yhf _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&Args&Look&Call&Body& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "out_size");Yk4 128]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Size in Args.
destruct(eval s(Yk4 128))as[loaded|]eqn:Read;[|discriminate Args].
destruct(Yg4 _ _ _ Read)as(len& ->);injection Args as<-.
rewrite C in Look;change(strlit "min")with(Yad7 true)in Look.
pose proof(Yad9 true size len _ _ _(dec_clock s)z val Look Call)as ->.
unfold lookup_code in Look;rewrite Yad8 in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(@YCt F _(fun x=>x) (fun _=>false)ltac:(intros f Bad;discriminate Bad)
(Yi guestFn_min)eq_refl(set_locals ls(dec_clock s))z _ C Call)as Same.
set(actual:=YRA true size len)in*.
set(st:=set_var(strlit "actual")(ValWord actual)(set_locals(locals s)z))in*.
assert(Mem:memory st=memory s)by exact(f_equal(@memory 64 F)Same).
assert(Fr:Yl st=Yl s)by exact Same.
assert(A:Ya st(strlit "actual")actual)by(unfold Ya,st;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Bound:w2n actual<=w2n size)by(unfold actual;rewrite YadA;apply N.le_min_l).
rewrite evaluate_eqn in Body;cbn[evaluate_body eval]in Body;rewrite A in Body;cbn[ValWord word_cmp]in Body.
destruct(decide(actual=n2w 0))as[Z|NZ].
- subst actual;rewrite Z in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;injection Body as<-;intros a I;change(memory st a=memory s a);rewrite Mem;reflexivity.
- assert(T:bool_decide(actual=n2w 0)=false)by(unfold bool_decide;destruct(decide _);congruence).
rewrite T in Body;cbn iota in Body.
destruct Window as[Z|(base&off&Base&Off&W)].
+rewrite Z in Bound;change(w2n actual<=0)in Bound;exfalso;apply NZ;rewrite<-(n2w_w2n actual);f_equal;lia.
+assert(Here:Ya st(strlit "out_start")off)by(unfold st,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Bs:eval st(Ya9(strlit "ev")24)=Some(ValWord base))by(change(eval(Yl st)(Ya9(strlit "ev")24)=Some(ValWord base));rewrite Fr;exact Base).
assert(Cs:code st=Yh)by(change(code(Yl st)=Yh);rewrite Fr;exact C).
pose proof(YaL6 st(Ya9(strlit "ev")24)(Var Local(strlit "out_start"))base off Bs Here)as Dst.
intros a I;change(memory u a=memory s a);rewrite<-Mem.
apply(Ydfy st u ev rec tail _(Ya9(strlit "ev")144)(Var Local(strlit "actual")) (base+off)%w(w2n actual)Cs Geo Dst);[rewrite n2w_w2n;exact A|lia|exact Body|exact I].
Qed.
End QbLW.
Module QNS.
Import QDb.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QbV.
Import lemmas.
Import Qpm QeA Qbb QakI QaZ QaC QbLW Qv3 Q6A Q6l QcX QjU Qac.
Import Qeq Qd0 QDC SiteTracker.
 
Definition copy_call:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")
[Op asm.Add[Ya9(strlit "ev")24;Var Local(strlit "out_start")];Ya9(strlit "ev")144;Var Local(strlit "actual")].
Lemma cc_eq:Yso=DecCall(strlit "actual")One(strlit "min")[Var Local(strlit "out_size");Yk4 128]
(If(Cmp NotEqual(Var Local(strlit "actual"))(panLang.Const(n2w 0)))copy_call panLang.Skip).
Proof. reflexivity. Qed.
Lemma Yfth {F}(s u:state 64 F)q args size:code s=Yh ->Ya s(strlit "out_size")size ->lreach Yso s q u ->YN q(strlit "memcpy")args ->forall d src n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord src;ValWord n] ->exists len,eval s(Yk4 128)=Some(ValWord len) /\
w2n n=N.min(w2n size)(w2n len) /\0<w2n n/\
forall base off,eval s(Ya9(strlit "ev")24)=Some(ValWord base) ->Ya s(strlit "out_start")off ->d=(base+off)%w.
Proof.
intros C Size R Here.
rewrite cc_eq in R.
destruct(Yl0 _ _ _ _ _ _ _ _ R)as[(-> &_)|(b&ls&rt&val&z&En&Call&Sh&R1)];[notsite Here|].
pose proof En as(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Size in Args.
destruct(eval s(Yk4 128))as[loaded|]eqn:Read;[|discriminate Args].
destruct(Yg4 _ _ _ Read)as(len& ->);injection Args as<-.
rewrite C in Look;change(strlit "min")with(Yad7 true)in Look.
pose proof(Yad9 true size len _ _ _(dec_clock s)z val Look Call)as ->.
unfold lookup_code in Look;rewrite Yad8 in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(@YCt F _(fun x=>x) (fun _=>false)ltac:(intros f Bad;discriminate Bad)
(Yi guestFn_min)eq_refl(set_locals ls(dec_clock s))z _ C Call)as Same.
set(actual:=YRA true size len)in*.
set(st:=set_var(strlit "actual")(ValWord actual)(set_locals(locals s)z))in*.
assert(Fr:Yl st=Yl s)by exact Same.
assert(A:FLOOKUP(locals st)(strlit "actual")=Some(ValWord actual))by(unfold st;exact(YnN _ _ _)).
assert(Bound:w2n actual=N.min(w2n size)(w2n len))by(unfold actual;rewrite YadA;reflexivity).
destruct(YdOR _ _ _ _ _ _ R1)as[(-> &_)|(gw&Gw&Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply YK1 in Rb;[subst q;notsite Here|intros rr ww LL;inversion LL]. }
change(lreach copy_call st q u)in Rb;unfold copy_call in Rb;apply YFC in Rb;destruct Rb as(-> & ->).
cbn[YN]in Here;destruct Here as[_<-].
intros d src n Av;destruct(mmap3 _ _ _ _ _ _ _ Av)as(A1&_&A3).
cbn[eval]in A3;rewrite A in A3;injection A3 as<-.
exists len;split;[reflexivity|split;[exact Bound|split]].
- destruct(N.eq_dec(w2n actual)0)as[Zero|Pos];[|lia].
assert(A0:actual=n2w 0)by(rewrite<-(n2w_w2n actual),Zero;reflexivity).
cbn[eval]in Gw;rewrite A,A0 in Gw;vm_compute in Gw;injection Gw as<-;vm_compute in Nz;discriminate Nz.
- intros base off Base Off.
assert(Ho:Ya st(strlit "out_start")off)by(unfold st,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Bs:eval st(Ya9(strlit "ev")24)=Some(ValWord base))by(change(eval(Yl st)(Ya9(strlit "ev")24)=Some(ValWord base));rewrite Fr;exact Base).
pose proof(YaL6 st(Ya9(strlit "ev")24)(Var Local(strlit "out_start"))base off Bs Ho)as Dst;rewrite Dst in A1;now injection A1.
Qed.
Theorem Yfti {F}(s u:state 64 F)q f args rec:code s=Yh ->output_window s rec ->lreach Yso s q u ->YN q f args ->bulk_f f=true ->YfWl u f args rec.
Proof.
intros C(size&Size&Window)R Here Bf.
destruct(YfWm f Bf)as[->| ->];[exfalso;pose proof(YfF _ _ _ _ _ _ R Here)as I;vm_compute in I;exact I|].
split;[intro Q;discriminate Q|intros _ d src n Av].
destruct(Yfth s u q args size C Size R Here d src n Av)as(len&_&Min&Pos&Dst).
destruct Window as[->|(base&off&Base&Off&Bound)].
- change(w2n(n2w 0:word 64))with 0 in Min;lia.
- rewrite(Dst base off Base Off);lia.
Qed.
Ltac skipseq P R Here:=let P':=fresh "P" in let R':=fresh "R" in
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[?Rl|(?w& ?Ew&P' &R')]];
[notsite Here|exfalso;match goal with Rl:lreach _ _ _ _|- _=>pose proof(YfF _ _ _ _ _ _ Rl Here)as I;vm_compute in I;exact I end|];clear P R;rename P' into P;rename R' into R.
Import Qrq QxF QmG.
Local Opaque evaluate Yh guestAst.
Lemma Yftj {F} (ds s:state 64 F):evaluate(If(Cmp NotEqual(Yk4 160)(panLang.Const(n2w 0)))YjF Yld,ds)=(None,s) ->exists arm,(arm=YjF \/arm=Yld) /\evaluate(arm,ds)=(None,s).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval ds _)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb(bool_decide(w=n2w 0)))in Run;eauto.
Qed.
Lemma YZA {F} key e(s t:state 64 F):evaluate(Assign Global key e,s)=(None,t) ->memory t=memory s/\ locals t=locals s.
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[v|]in Run;[|discriminate];destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-;split;reflexivity|discriminate].
Qed.
Lemma Yftk {F} (s mid:state 64 F)w:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=false ->evaluate(Ycs,s)=(None,mid) ->mid=s.
Proof.
intros Test Message Run;apply Bool.negb_false_iff in Message;apply bool_decide_spec in Message;subst w.
set(yes:=match Ycs with If _ a _=>a|_=>panLang.Skip end).
pose proof(Yawz _ yes panLang.Skip s mid None Test Run)as Skip.
rewrite evaluate_eqn in Skip;injection Skip as<-;reflexivity.
Qed.
Lemma Yftl {F}(en:state 64 F)actual ch value rec parent:eval en(Var Global(strlit "cur_cont"))=Some actual ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Yj en rec 0=panSem.Word parent ->eval(set_var(strlit "child")ch(set_var(strlit "rec")actual en))(YaXd 0)=Some value ->value=ValWord parent.
Proof.
intros R Cur Cell Read;change(FLOOKUP(globals en)(strlit "cur_cont")=Some actual)in R;rewrite Cur in R;injection R as<-.
lazymatch type of Read with eval ?st _=_=>apply(YEC st rec 0 parent value);[|exact Cell|exact Read]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yftm {F}(sn mid ds:state 64 F)e parent:Ya sn(strlit "parent")parent ->evaluate(Assign Global(strlit "ev")(Var Local(strlit "parent")),sn)=(None,mid) ->evaluate(Assign Global(strlit "cur_cont")e,mid)=(None,ds) ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent).
Proof.
intros Par A B;rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;rewrite Par in A.
destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate].
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;destruct(eval _ e)as[v|]in B;[|discriminate].
destruct(is_valid_value _ _ _ _)in B;[injection B as<-|discriminate].
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Ltac keepseq P R Here E:=let P':=fresh "P" in let R':=fresh "R" in
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[?Rl|(?w&E&P' &R')]];
[notsite Here|exfalso;match goal with Rl:lreach _ _ _ _|- _=>pose proof(YfF _ _ _ _ _ _ Rl Here)as I;vm_compute in I;exact I end|];clear P R;rename P' into P;rename R' into R.
Lemma Yftn {F}(e u:state 64 F)q args:lreach(Yi guestFn_finish_child)e q u ->YN q(strlit "memcpy")args ->exists ds arm s,lreach(Yi guestFn_finish_child)e Yd5 ds/\
memory ds=memory e/\(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\(arm=YjF \/arm=Yld) /\ evaluate(arm,ds)=(None,s) /\
lreach(Yi guestFn_finish_child)e Yso s/\lreach Yso s q u.
Proof.
intros R Here.
pose proof(SiteTracker.lr0(Yi guestFn_finish_child)e)as P.
unfold Yi in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yi guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(YfF _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ exfalso;pose proof(YfF _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Rl2|(w3z&Arm&P3&R3)]];[notsite Here| |].
{ exfalso;pose proof(YfF _ _ _ _ _ _ Rl2 Here)as I;vm_compute in I;exact I. }
lazymatch type of Arm with evaluate(_,?ds)=_=>destruct(Yftj ds w3z Arm)as(arm&Which&Run);exists ds,arm,w3z;split;[exact P|split;[|split;[|exact(conj Which(conj Run(conj P3 R3)))]]]end.
all:destruct(YZA _ _ _ _ SetRec)as(Mrec&Lrec).
all:destruct(YZA _ _ _ _ SetEv)as(Mev&Lev).
all:pose proof(YlD(strlit "kind")Ycs eq_refl _ _ None Create Logic.I)as K.
all:cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
all:lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>pose proof(Yftk sn mid gwz Test Message Create)as Same end.
- now rewrite Mrec,Mev,Same.
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(Yftm _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Yftl e v v0 v1 rec parent Ev Cur Word Ev1).
Qed.
Lemma Yfto {F}(e u:state 64 F)q args:lreach(Yi guestFn_finish_child)e q u ->YN q(strlit "memcpy")args ->exists ds arm s,lreach(Yi guestFn_finish_child)e Yd5 ds/\
memory ds=memory e/\ (arm=YjF \/arm=Yld) /\ evaluate(arm,ds)=(None,s) /\
lreach(Yi guestFn_finish_child)e Yso s/\lreach Yso s q u.
Proof.
intros Site Here;destruct(Yftn e u q args Site Here)as(ds&arm&s&D&Mem&_&Which&Run&Scope&Copy);exists ds,arm,s;auto 8.
Qed.
Lemma Yftp {F}(e u:state 64 F)q args:lreach(Yi guestFn_finish_child)e q u ->YN q(strlit "memcpy")args ->exists s,lreach(Yi guestFn_finish_child)e Yso s/\lreach Yso s q u.
Proof.
intros Site Here;destruct(Yfto e u q args Site Here)as(ds&arm&s&_&_&_&_&Scope&Copy);now exists s.
Qed.
 
Import Parameters.
Import QQ3 QPY.
End QNS.
Module QRa.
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
Import QNS QvL SiteTracker QDb Qeq QDC Qd0 Qpz Qjr Qrq QxF QmG QyS QBr QY QpU Qap QaF Qao QdZ Qei QQ Qce QbD Qae QN QT QJ Qpj QU.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Lemma call_leaf {F} o f xs(s u:state 64 F)q:lreach(panLang.Call o f xs)s q u ->match o with Some(_,Some _)=>False|_=>True end ->q=panLang.Call o f xs/\u=s.
Proof.
intros R H;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&_)];[exact E|exfalso].
inversion L;subst;exact H.
Qed.
Lemma Yftq {F} key ex(s t:state 64 F):evaluate(Assign Global key ex,s)=(None,t) ->
(exists v,eval s ex=Some v/\FLOOKUP(globals t)key=Some v) /\(forall k,k<>key ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s ex)as[v|]eqn:V in Run;[|discriminate].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate].
split;[exists v;split;[exact V|cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]]|].
intros k N;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[subst;contradiction|reflexivity].
Qed.
Definition Yftr {F}(ds u:state 64 F):=
(exists a b c,evaluate(Yh0,ds)=(None,a) /\evaluate(YUW,a)=(None,b) /\
evaluate(YpL,b)=(None,c) /\evaluate(YoJ,c)=(None,u)) \/
(exists a,evaluate(Ydb,ds)=(None,a) /\evaluate(YoJ,a)=(None,u)).
Lemma Yfts {F}(e u:state 64 F)q args:lreach(Yi guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->
(exists ds w,lreach(Yi guestFn_finish_child)e Yd5 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/exists ds,lreach(Yi guestFn_finish_child)e Yd5 ds/\memory ds=memory e/\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
Yftr ds u.
Proof.
intros R Here.
pose proof(SiteTracker.lr0(Yi guestFn_finish_child)e)as P.
unfold Yi in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yi guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(YfF _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Rl2|(w3z&Arm&P3&R3)]];[notsite Here| |].
2:{ exfalso;pose proof(YfF _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(YZA _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(YZA _ _ _ _ SetEv)as(Mev&Lev).
pose proof(YlD(strlit "kind")Ycs eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>pose proof(Yftk sn mid gwz Test Message Create)as Same end.
destruct(Yftq _ _ _ _ SetRec)as(_&Krec).
destruct(Yftq _ _ _ _ SetEv)as(_&Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(Yftm _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Yftl e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold Yftr.
+left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(YfF _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(b&Eb&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(YfF _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|[Rx|(c&Ec&Pa3&Ra3)]];[notsite Here|exfalso;pose proof(YfF _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> &_)|[Rx|(x&Ex&Pa4&Ra4)]];[notsite Here|exfalso;pose proof(YfF _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra4 Logic.I)as(_& ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|exact Ex]]].
+right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(YfF _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(x&Ex&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(YfF _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra2 Logic.I)as(_& ->).
exists a;split;[exact Ea|exact Ex].
Qed.
Import Qab Qaa.
Lemma Yftt {F}(s t:state 64 F)ev:memory t=memory s ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr") ->FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->Ygu s ev ->Ygu t ev.
Proof.
intros Mem Fp Sp(base&sp&cap&fp&top&C8&C16&C232&Rest).
exists base,sp,cap,fp,top;unfold Yj in*;rewrite Mem,Fp,Sp;auto.
Qed.
 
Theorem Yftu {F}(e u:state 64 F)q args(rec parent prev hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->YH parent ->Ygu e parent ->YqY e parent prev ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yo e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yi guestFn_finish_child)e Yd5 ds ->memory ds=memory e ->evaluate(Yh0,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yi guestFn_finish_child)e Yd5 ds ->memory ds=memory e ->evaluate(Ydb,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->lreach(Yi guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->
(exists ds w,lreach(Yi guestFn_finish_child)e Yd5 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/YF u parent/\Ygu u parent/\YdAN u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(Yfts e u q args Site Here)as[Creation|(ds&Pds&Mem&EvF&Keys&Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Ygu ds parent)by(apply(Yftt e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Roomd:YqY ds parent prev)by exact(YfU3 e ds parent prev Mem Room).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&Ea&Ex)].
- assert(Acc:evaluate(YnM,a)=(None,c)).
{ unfold YnM;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yo ds hp)by(unfold Yo;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YfTz ds a c u parent prev hp ew Ms Evds Fr Roomd Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea)Acc Ex)as(W&K).
destruct(YfTw ds u parent Pds' W K)as(Pu&Wu).
exact(conj(YIf _ _ _ K Evds)(conj Pu Wu)).
- destruct(Merge ds a Pds Mem Ea)as(Pa&hp' &Hp' &Hpl').
destruct(YfU0 ds a u parent prev hp' ew Ms Evds Fr Roomd Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W&K).
destruct(YfTw ds u parent Pds' W K)as(Pu&Wu).
exact(conj(YIf _ _ _ K Evds)(conj Pu Wu)).
Qed.
Theorem Yftv {F}(e u:state 64 F)q args(rec parent prev hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->YH parent ->Ygu e parent ->YqY e parent prev ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yo e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yi guestFn_finish_child)e Yd5 ds ->memory ds=memory e ->YF ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) ->evaluate(Yh0,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yi guestFn_finish_child)e Yd5 ds ->memory ds=memory e ->YF ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) ->evaluate(Ydb,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->lreach(Yi guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->
(exists ds w,lreach(Yi guestFn_finish_child)e Yd5 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/YF u parent/\Ygu u parent/\YdAN u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(Yfts e u q args Site Here)as[Creation|(ds&Pds&Mem&EvF&Keys&Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Ygu ds parent)by(apply(Yftt e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Roomd:YqY ds parent prev)by exact(YfU3 e ds parent prev Mem Room).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&Ea&Ex)].
- assert(Acc:evaluate(YnM,a)=(None,c)).
{ unfold YnM;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yo ds hp)by(unfold Yo;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YfTz ds a c u parent prev hp ew Ms Evds Fr Roomd Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Evds Kf Ea)Acc Ex)as(W&K).
destruct(YfTw ds u parent Pds' W K)as(Pu&Wu).
exact(conj(YIf _ _ _ K Evds)(conj Pu Wu)).
- destruct(Merge ds a Pds Mem Evds Kf Ea)as(Pa&hp' &Hp' &Hpl').
destruct(YfU0 ds a u parent prev hp' ew Ms Evds Fr Roomd Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W&K).
destruct(YfTw ds u parent Pds' W K)as(Pu&Wu).
exact(conj(YIf _ _ _ K Evds)(conj Pu Wu)).
Qed.
End QRa.
Module QQz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QxL QRO QQk QHa QMF Q0s QPa QDg Qbu Qbn QaU QaF QbD QU QN QT QJ Qaf Qab QQ QoF Qdv Qag QaD QkZ QY QaJ ProtectedGlobal QP2 QoD QcR Qao QaA Qar QbU Qhy Qnr Ql3 QbG Qbe Qae Qad QaH Qac Qap.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QPY Qb5F Q9M QO9 QaP QgQ QYh Q42 Qby Q9v Qb5G Qb5H QAv QOw Qak QcX QaN Qah QbDB Qfb Qax Qag Qdu Qci Qhr QcR Q0s QJ.
 
Import SiteTracker Q6h Qaa Q8H Qpz Qjr QaO Q5L QAf.
Import lemmas.
 
Import QAK Qao.
 
Fixpoint lsub(p:prog 64):list(prog 64):=p::match p with|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>lsub b|Seq a b|If _ a b=>lsub a++lsub b|panLang.Call(Some(_,Some(_,(_,h))))_ _=>lsub h|_=>[]end.
Lemma Yftw:forall root p,List.In p(lsub root) ->forall r,List.In r(lsub p) ->List.In r(lsub root).
Proof.
fix IH 1;intros root p I r J.
destruct root as[|x sh e b|vk x e|x pop es|ea eb|ea eb|ea eb|a b|e a b|e b| | |o f l|x sh f l b|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];cbn[lsub]in I|-*;destruct I as[<-|I];try exact J;right;try contradiction.
- exact(IH b p I r J).
- apply in_or_app;apply in_app_or in I as[I|I];[left;exact(IH a p I r J)|right;exact(IH b p I r J)].
- apply in_or_app;apply in_app_or in I as[I|I];[left;exact(IH a p I r J)|right;exact(IH b p I r J)].
- exact(IH b p I r J).
- destruct o as[[d[[t[k h]]|]]|];try contradiction;exact(IH h p I r J).
- exact(IH b p I r J).
Qed.
Lemma Yftx p:List.In p(lsub p).
Proof. destruct p;left;reflexivity. Qed.
Lemma lchild_sub {F} p(s:state 64 F)q u:lchild p s q u ->List.In q(lsub p).
Proof.
intros L;destruct L;cbn[lsub];first[left;reflexivity|right;first[exact(Yftx _)|apply in_or_app;left;exact(Yftx _)|apply in_or_app;right;exact(Yftx _)
|destruct(negb _);apply in_or_app;[left|right];exact(Yftx _)]].
Qed.
Lemma lreach_sub {F} root(start u:state 64 F)q:lreach root start q u ->List.In q(lsub root).
Proof.
intros R;induction R as[|p s q u R IH L];[destruct root;left;reflexivity|].
exact(Yftw root p IH q(lchild_sub p s q u L)).
Qed.
Definition Yfty(p:prog 64):bool:=match p with|panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "frame_exception") |_=>false end.
Example finish_no_exception_call:forallb(fun p=>negb(Yfty p))(lsub(Yi guestFn_finish_child))=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yftz {F}(fin u:state 64 F)q args:lreach(Yi guestFn_finish_child)fin q u ->YN q(strlit "frame_exception")args ->False.
Proof.
intros R H;pose proof(lreach_sub _ _ _ _ R)as I.
pose proof finish_no_exception_call as All;rewrite forallb_forall in All;specialize(All q I).
destruct q;cbn[YN]in H;try contradiction;destruct H as[->_];cbn[Yfty]in All;rewrite(proj2(bool_decide_spec _)eq_refl)in All;discriminate All.
Qed.
End QQz.
Module QSO.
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
Import QNS QvL QRa QQz SiteTracker QDb Qeq QDC Qd0 Qpz Qjr Qv3 Qrq QxF QmG QyS QBr QY QpU Qap QaF Qao QdZ Qei QQ Qce QbD Qae QN QT QJ Qpj QU Qab Qaa QcX Qby Qd3.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Fixpoint psize(p:prog 64):N:=match p with|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>1+psize b|Seq a b|If _ a b=>1+psize a+psize b|panLang.Call(Some(_,Some(_,(_,h))))_ _=>1+psize h|_=>1 end.
Lemma Yfu0:forall p r,List.In r(lsub p) ->psize r<=psize p.
Proof.
fix IH 1;intros p r I.
destruct p as[|x sh e b|vk x e|x pop es|ea eb|ea eb|ea eb|a b|e a b|e b| | |o f l|x sh f l b|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];cbn[lsub]in I;destruct I as[<-|I];try lia;try contradiction.
- pose proof(IH b r I);cbn[psize];lia.
- apply in_app_or in I as[I|I];[pose proof(IH a r I)|pose proof(IH b r I)];cbn[psize];lia.
- apply in_app_or in I as[I|I];[pose proof(IH a r I)|pose proof(IH b r I)];cbn[psize];lia.
- pose proof(IH b r I);cbn[psize];lia.
- destruct o as[[d[[t[k h]]|]]|];try contradiction;pose proof(IH h r I);cbn[psize];lia.
- pose proof(IH b r I);cbn[psize];lia.
Qed.
Lemma Yfu1 {F} X(s u:state 64 F)q:N.ltb(psize X)(psize q)=true ->~lreach X s q u.
Proof. intros L R;apply N.ltb_lt in L;pose proof(Yfu0 X q(lreach_sub X s u q R));lia. Qed.
Ltac szdiff E:=apply(f_equal psize)in E;vm_compute in E;discriminate E.
Ltac dstep P R1 R2:=let P1:=fresh "P" in let Ra:=fresh "R" in let Rb:=fresh "R" in let v:=fresh "v" in let v':=fresh "v" in
let E:=fresh "E" in let E':=fresh "E" in let Hv:=fresh "Hv" in
destruct(tdecl _ _ _ _ _ _ _ _ _ P R1)as[(E&_)|(v&E&P1&Ra)];[exfalso;szdiff E|];destruct(tdecl _ _ _ _ _ _ _ _ _ P R2)as[(E' &_)|(v' &E' &_&Rb)];[exfalso;szdiff E'|];rewrite E in E';injection E' as Hv;subst v';clear P R1 R2;rename P1 into P;rename Ra into R1;rename Rb into R2.
Ltac sstep P R1 R2:=let P1:=fresh "P" in let Ra:=fresh "R" in let Rb:=fresh "R" in let w:=fresh "w" in let w':=fresh "w" in
let E:=fresh "E" in let E':=fresh "E" in let Rl:=fresh "Rl" in let Hw:=fresh "Hw" in
destruct(tseq _ _ _ _ _ _ _ P R1)as[(E&_)|[Rl|(w&E&P1&Ra)]];
[exfalso;szdiff E|exfalso;refine(Yfu1 _ _ _ _ _ Rl);vm_compute;reflexivity|];destruct(tseq _ _ _ _ _ _ _ P R2)as[(E' &_)|[Rl|(w' &E' &_&Rb)]];
[exfalso;szdiff E'|exfalso;refine(Yfu1 _ _ _ _ _ Rl);vm_compute;reflexivity|];rewrite E in E';injection E' as Hw;subst w';clear P R1 R2;rename P1 into P;rename Ra into R1;rename Rb into R2.
Theorem Yfu2 {F}(e d1 d2:state 64 F):lreach(Yi guestFn_finish_child)e Yd5 d1 ->lreach(Yi guestFn_finish_child)e Yd5 d2 ->d1=d2.
Proof.
intros R1 R2.
pose proof(SiteTracker.lr0(Yi guestFn_finish_child)e)as P.
unfold Yi in R1,R2;cbn[guestFn_finish_child body]in R1,R2.
match type of R1 with lreach ?bd _ _ _=>change(lreach(Yi guestFn_finish_child)e bd e)in P end.
do 11 dstep P R1 R2.
do 3 sstep P R1 R2.
destruct(tseq _ _ _ _ _ _ _ P R1)as[(_& ->)|[Rl|(wz&_&_&Rr)]];
[|exfalso;refine(Yfu1 _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yfu1 _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(tseq _ _ _ _ _ _ _ P R2)as[(_& ->)|[Rl|(wz&_&_&Rr)]];
[reflexivity|exfalso;refine(Yfu1 _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yfu1 _ _ _ _ _ Rr);vm_compute;reflexivity].
Qed.
 
Lemma Yfu3 {F}(e s:state 64 F)q args:lreach(Yi guestFn_finish_child)e q s ->YN q(strlit "min")args ->exists ds,lreach(Yi guestFn_finish_child)e Yd5 ds/\memory ds=memory e/\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
exists w,FLOOKUP(globals ds)(strlit "cur_cont")=Some(ValWord w).
Proof.
intros R Here.
pose proof(SiteTracker.lr0(Yi guestFn_finish_child)e)as P.
unfold Yi in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yi guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(YfF _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ exfalso;pose proof(YfF _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
destruct(YZA _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(YZA _ _ _ _ SetEv)as(Mev&Lev).
pose proof(YlD(strlit "kind")Ycs eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>pose proof(Yftk sn mid gwz Test Message Create)as Same end.
destruct(Yftq _ _ _ _ SetRec)as((cv&Cv&Cc) &Krec).
destruct(Yftq _ _ _ _ SetEv)as(_&Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(Yftm _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Yftl e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- destruct(Yg4 _ _ _ Cv)as(cw& ->);exists cw;exact Cc.
Qed.
Corollary Yfu4 {F}(e s:state 64 F):lreach(Yi guestFn_finish_child)e Yso s ->exists ds,lreach(Yi guestFn_finish_child)e Yd5 ds/\memory ds=memory e/\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
exists w,FLOOKUP(globals ds)(strlit "cur_cont")=Some(ValWord w).
Proof. intros R;refine(Yfu3 e s _ _ R _);rewrite cc_eq;split;reflexivity. Qed.
 
Theorem Yfu5 {F}(fin:state 64 F)(rec0 parent0 prev hp ew:word 64):mapped fin ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec0) ->Yj fin rec0 0=panSem.Word parent0 ->YH parent0 ->Ygu fin parent0 ->YqY fin parent0 prev ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent0 ->Yo fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yi guestFn_finish_child)fin Yd5 ds ->memory ds=memory fin ->evaluate(Yh0,ds)=(None,a) ->parent_fields ds a parent0) ->
(forall ds a,lreach(Yi guestFn_finish_child)fin Yd5 ds ->memory ds=memory fin ->evaluate(Ydb,ds)=(None,a) ->parent_fields ds a parent0/\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->forall ds arm s len parent rec,lreach(Yi guestFn_finish_child)fin Yd5 ds ->memory ds=memory fin ->YF ds parent ->
(arm=YjF \/arm=Yld) ->evaluate(arm,ds)=(None,s) ->lreach(Yi guestFn_finish_child)fin Yso s ->eval s(Yk4 128)=Some(ValWord len) ->0<w2n len ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->0<w2n(Yaa(memory fin)rec 80) ->Yj s parent 24=Yj ds parent 24.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge ds arm s len parent rec Dispatch Mem A Which Run Scope _ _ _ _.
destruct(Yfu4 fin s Scope)as(d&Pd&_&EvF&Kf&cw&Cw).
pose proof(Yfu2 fin ds d Dispatch Pd)as Same;subst d.
pose proof(EvF rec0 parent0 Cur Word)as Ev0.
unfold YF in A;rewrite Ev0 in A;injection A as<-.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Dispatch))as Ms.
assert(Pds:Ygu ds parent0)by(apply(Yftt fin ds parent0 Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
assert(Hpd:Yo ds hp)by(unfold Yo;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Roomd:YqY ds parent0 prev)by exact(YfU3 fin ds parent0 prev Mem Room).
assert(St:Ya5 ds parent0 cw)by exact(conj Ev0(conj Cw(conj(ex_intro _ ew Empd)Pds))).
destruct Which as[->| ->].
- exact(YfU1 ds s parent0 cw prev hp Ms Fr St Roomd Hpd Hpl Low Gap(fun a Ra=>Roll ds a Dispatch Mem Ra)Run 24 ltac:(unfold YmO;auto)).
- exact(YfU2 ds s parent0 cw prev Ms Fr St Roomd Low Gap(fun a Ra=>Merge ds a Dispatch Mem Ra)Run 24 ltac:(unfold YmO;auto)).
Qed.
Theorem Yfu6 {F}(fin:state 64 F)(rec0 parent0 prev hp ew:word 64):mapped fin ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec0) ->Yj fin rec0 0=panSem.Word parent0 ->YH parent0 ->Ygu fin parent0 ->YqY fin parent0 prev ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent0 ->Yo fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yi guestFn_finish_child)fin Yd5 ds ->memory ds=memory fin ->YF ds parent0 ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->evaluate(Yh0,ds)=(None,a) ->parent_fields ds a parent0) ->
(forall ds a,lreach(Yi guestFn_finish_child)fin Yd5 ds ->memory ds=memory fin ->YF ds parent0 ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->evaluate(Ydb,ds)=(None,a) ->parent_fields ds a parent0/\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->forall ds arm s len parent rec,lreach(Yi guestFn_finish_child)fin Yd5 ds ->memory ds=memory fin ->YF ds parent ->
(arm=YjF \/arm=Yld) ->evaluate(arm,ds)=(None,s) ->lreach(Yi guestFn_finish_child)fin Yso s ->eval s(Yk4 128)=Some(ValWord len) ->0<w2n len ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->0<w2n(Yaa(memory fin)rec 80) ->Yj s parent 24=Yj ds parent 24.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge ds arm s len parent rec Dispatch Mem A Which Run Scope _ _ _ _.
destruct(Yfu4 fin s Scope)as(d&Pd&_&EvF&Kf&cw&Cw).
pose proof(Yfu2 fin ds d Dispatch Pd)as Same;subst d.
pose proof(EvF rec0 parent0 Cur Word)as Ev0.
unfold YF in A;rewrite Ev0 in A;injection A as<-.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Dispatch))as Ms.
assert(Pds:Ygu ds parent0)by(apply(Yftt fin ds parent0 Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
assert(Hpd:Yo ds hp)by(unfold Yo;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Roomd:YqY ds parent0 prev)by exact(YfU3 fin ds parent0 prev Mem Room).
assert(St:Ya5 ds parent0 cw)by exact(conj Ev0(conj Cw(conj(ex_intro _ ew Empd)Pds))).
destruct Which as[->| ->].
- exact(YfU1 ds s parent0 cw prev hp Ms Fr St Roomd Hpd Hpl Low Gap(fun a Ra=>Roll ds a Dispatch Mem Ev0 Kf Ra)Run 24 ltac:(unfold YmO;auto)).
- exact(YfU2 ds s parent0 cw prev Ms Fr St Roomd Low Gap(fun a Ra=>Merge ds a Dispatch Mem Ev0 Kf Ra)Run 24 ltac:(unfold YmO;auto)).
Qed.
End QSO.
Module QkW.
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
Import QNS QvL QRa QQz SiteTracker QDb Qeq QDC Qd0 Qpz Qjr Qv3 Qrq QxF QmG QyS QBr QY QpU Qap QaF Qao QdZ Qei QQ Qce QbD Qae QN QT QJ Qpj QU Qab Qaa QcX Qby Qd3.
Open Scope N_scope.
Import QSO QhF QAv Q9L QDx QSN QLT Qay Qat QaE Qcp Qas Qkt.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Ltac d1 P R:=let P1:=fresh "P" in let R1:=fresh "R" in let v:=fresh "v" in let E:=fresh "Ev" in let E0:=fresh "E" in
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(E0&_)|(v&E&P1&R1)];[exfalso;szdiff E0|];clear P R;rename P1 into P;rename R1 into R.
Ltac s1 P R E:=let P1:=fresh "P" in let R1:=fresh "R" in let w:=fresh "w" in let E0:=fresh "E" in let Rl:=fresh "Rl" in
destruct(tseq _ _ _ _ _ _ _ P R)as[(E0&_)|[Rl|(w&E&P1&R1)]];
[exfalso;szdiff E0|exfalso;refine(Yfu1 _ _ _ _ _ Rl);vm_compute;reflexivity|];clear P R;rename P1 into P;rename R1 into R.
Lemma YTA {F}(e ds:state 64 F):lreach(Yi guestFn_finish_child)e Yd5 ds ->FLOOKUP(locals ds)(strlit "child")=FLOOKUP(globals e)(strlit "ev").
Proof.
intros R.
pose proof(SiteTracker.lr0(Yi guestFn_finish_child)e)as P.
unfold Yi in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yi guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_& ->)|[Rl|(wz&_&_&Rr)]];
[|exfalso;refine(Yfu1 _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yfu1 _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(YZA _ _ _ _ SetRec)as(_&Lrec);destruct(YZA _ _ _ _ SetEv)as(_&Lev).
rewrite Lrec,Lev,(YlD(strlit "child")Ycs eq_refl _ _ None Create Logic.I).
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
Qed.
 
Definition YpU {F}(s:state 64 F)(child:word 64):=
(YIp(memory s)child 168 264/\YIp(memory s)child 176 272) \/exists hp a b,YeV s hp child a b/\w2n hp<=w2n child.
Lemma Yfu7 {F}(s t:state 64 F)(child parent:word 64):mapped s ->Ya s(strlit "child")child ->YH child ->YH parent ->w2n child<=w2n parent ->YpU s child ->evaluate(Yh0,s)=(None,t) ->parent_fields s t parent.
Proof.
intros M Ch Fc Fp Le[(A&B)|(hp&a&b& (Ac&St&A20&S52&AR&SR&Away&_) &Floor)]E.
- destruct(YaL YI Yh0 s)as(k&W).
destruct(YeYn s t child k M Ch A B E W)as(_&Mem&_).
intros i _;unfold Yj;apply Mem.
- exact(YfTd s t child hp a b parent M Ch Floor Fc Fp Le Ac St A20 S52 AR SR Away E).
Qed.
Lemma Y8y {F}(s t:state 64 F)child:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YpU s child ->YpU t child.
Proof.
intros Mem Dom Byte[(A&B)|(hp&a&b&R&Floor)];[left;rewrite Mem;exact(conj A B)|right].
exists hp,a,b;exact(conj(YdEm s t hp child a b Mem Dom Byte R)Floor).
Qed.
 
Import SourceSemantics.
Import QsL Qac Qwt.
 
Lemma Yfu8 {F}(fin:state 64 F)(ev parent:word 64):mapped fin ->YF fin ev ->YH ev ->YH parent ->w2n ev<=w2n parent ->YpU fin ev ->forall ds a,lreach(Yi guestFn_finish_child)fin Yd5 ds ->memory ds=memory fin ->YF ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->evaluate(Yh0,ds)=(None,a) ->parent_fields ds a parent.
Proof.
intros M Ev Fc Fp Le Ready ds a D Mem _ _ Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ D))as Md.
assert(Ch:Ya ds(strlit "child")ev)by(unfold Ya;rewrite(YTA fin ds D);exact Ev).
assert(Rd:YpU ds ev).
{ apply(Y8y fin ds ev Mem);[exact(eq_trans(proj2 Md)(eq_sym(proj2 M)))|exact(reached_byte_order _ _ _ _(Yac _ _ _ _ D))|exact Ready]. }
exact(Yfu7 ds a ev parent Md Ch Fc Fp Le Rd Run).
Qed.
 
Definition YLO:=match drop_declarations 11(Yi guestFn_finish_child)with Seq _ r=>r|_=>panLang.Skip end.
Lemma Yfu9 {F} X(s u:state 64 F)q:existsb(fun r=>N.eqb(psize r)(psize q))(lsub X)=false ->~lreach X s q u.
Proof.
intros H R;pose proof(lreach_sub X s u q R)as I.
assert(T:existsb(fun r=>N.eqb(psize r)(psize q))(lsub X)=true)by(apply existsb_exists;exists q;split;[exact I|apply N.eqb_refl]).
congruence.
Qed.
Lemma YfuA {F} p(s:state 64 F)r w:lchild p s r w ->(exists g b,p=While g b) \/psize r<psize p.
Proof. intros L;destruct L;first[left;do 2 eexists;reflexivity|right;cbn[psize];try destruct(negb _);lia]. Qed.
Lemma YfuB {F} p(s u:state 64 F):(forall g b,p<>While g b) ->lreach p s p u ->u=s.
Proof.
intros NW R;destruct(lreach_first _ _ _ _ R)as[(_& ->)|(r&w&L&R')];[reflexivity|exfalso].
destruct(YfuA _ _ _ _ L)as[(g&b&E)|Lt];[exact(NW g b E)|].
pose proof(Yfu0 r p(lreach_sub r w u p R'));lia.
Qed.
Lemma YfuC {F}(e sn mid:state 64 F):lreach(Yi guestFn_finish_child)e Ycs sn ->evaluate(Ycs,sn)=(None,mid) ->lreach(Yi guestFn_finish_child)e YLO mid.
Proof.
intros R Run.
pose proof(SiteTracker.lr0(Yi guestFn_finish_child)e)as P.
unfold Yi in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yi guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E&_)|[Rl|(w&_&_&Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,Ycs<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(YfuB _ _ _ NW Rl)as ->.
exact(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Run)).
- exfalso;refine(Yfu9 _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.
 
Lemma YfuD {F}(e ds:state 64 F):lreach(Yi guestFn_finish_child)e Yd5 ds ->exists sn mid,lreach(Yi guestFn_finish_child)e Ycs sn/\Yl sn=Yl e/\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(Ycs,sn)=(None,mid) /\
memory ds=memory mid/\locals ds=locals mid/\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)).
Proof.
intros R.
pose proof(SiteTracker.lr0(Yi guestFn_finish_child)e)as P.
unfold Yi in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yi guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_& ->)|[Rl|(wz&_&_&Rr)]];
[|exfalso;refine(Yfu1 _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yfu1 _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(YZA _ _ _ _ SetRec)as(Mrec&Lrec);destruct(YZA _ _ _ _ SetEv)as(Mev&Lev).
pose proof(YlD(strlit "parent")Ycs eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid)=>exists sn,mid end.
split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[now rewrite Mrec,Mev|split;[now rewrite Lrec,Lev|]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(Yftm _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Yftl e v v0 v1 rec parent Ev Cur Word Ev1).
Qed.
 
Lemma YfuE {F}(fin:state 64 F)(rec ev parent:word 64):mapped fin ->YF fin ev ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->Yj fin rec 0=panSem.Word parent ->YH ev ->YH parent ->w2n ev<=w2n parent ->
(forall sn mid,lreach(Yi guestFn_finish_child)fin Ycs sn ->Yl sn=Yl fin ->evaluate(Ycs,sn)=(None,mid) ->YpU mid ev) ->forall ds v a,lreach(Yi guestFn_finish_child)fin Yd5 ds ->evaluate(Yh0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent.
Proof.
intros M Ev Cur Word Fc Fp Le Ready ds v a D Run.
destruct(YfuD fin ds D)as(sn&mid&Lsn&Frame&Ch&Cr&Mem&Loc&_).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ D))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:Ya(set_var(strlit "empty")v ds)(strlit "child")ev).
{ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YTA fin ds D);exact Ev. }
assert(Csn:code sn=Yh)by(change(code(Yl sn)=Yh);rewrite Frame;exact(proj1 M)).
assert(Rx:YpU(set_var(strlit "empty")v ds)ev).
{ apply(Y8y mid _ ev).
- exact Mem.
- assert(Msn:mapped sn)by(split;[exact Csn|change(memaddrs(Yl sn)=ordinaryDomain);rewrite Frame;exact(proj2 M)]).
change(memaddrs ds=memaddrs mid);rewrite(proj2 Md),(proj2(YQ _ _ _ _ Cr Msn));reflexivity.
- change(be ds=be mid);rewrite(reached_byte_order _ _ _ _(Yac _ _ _ _ D)),(evaluated_byte_order _ _ _ _ Cr).
change(be fin=be(Yl sn));rewrite Frame;reflexivity.
- exact(Ready sn mid Lsn Frame Cr). }
exact(Yfu7 _ a ev parent Mx Chx Fc Fp Le Rx Run).
Qed.
End QkW.
Module QbLX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QbIA QaEo QkW QY QZ Qac QNw Qcs QdA Qi3 QcU.
Definition YfuF {F}(en:state 64 F):=exists msg key hp,eval en Y6X=Some(ValWord msg) /\Yo en hp/\w2n msg+176<=w2n hp/\
sourceBase<=w2n key/\w2n key+27<=w2n hp/\Yj en msg 32=Word key.
Lemma YfuG {F}(s:state 64 F)msg key value:Ya s(strlit "msg")msg ->Yj s msg 32=Word key ->eval s YfjW=Some value ->value=ValWord key.
Proof.
intros M Cell E.
change(match eval s(increment(strlit "msg")(n2w 32))with|Some(Val(Word a))=>mem_load One a(memaddrs s)(memory s)(structs s)|_=>None end=Some value)in E.
rewrite(Ybe _ _ _ _ M)in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec _)in E;try discriminate E.
change(memory s(msg+n2w 32)%w=Word key)in Cell;rewrite Cell in E;injection E as<-;reflexivity.
Qed.
Theorem YfuH input ctxt s0 k en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yct en ->YfuF en ->Yfjg en.
Proof.
intros D start Root(msg&key&hp&Read&Hp&Room&Low&High&Slot)u tab value R Named Actual.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(lr0 Yct en)as P.
rewrite written_prefix_shape in R.
change(lreach Yct en(Dec(strlit "msg")One Y6X(Dec(strlit "te")One(YfjL 8)(Dec(strlit "benv")One(YfjL 0)
(DecCall(strlit "written")One(strlit "htab_new")YfiJ YfjK))))en)in P.
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(Bad&_)|(v&V&P1&R1)];[discriminate Bad|rewrite Read in V;injection V as<-].
destruct(tdecl _ _ _ _ _ _ _ _ _ P1 R1)as[(Bad&_)|(te&T&P2&R2)];[discriminate Bad|].
destruct(tdecl _ _ _ _ _ _ _ _ _ P2 R2)as[(Bad&_)|(ben&Bn&P3&R3)];[discriminate Bad|].
set(caller:=set_var(strlit "benv")ben(set_var(strlit "te")te(set_var(strlit "msg")(ValWord msg)en)))in*.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P3 R3)as[(Bad&_)|(body&ls&rt&rv&fin&Enter&Run&_&P4&R4)];[discriminate Bad|].
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ P3))as At.
destruct constructor_heap_checks as(W&I&F).
destruct(Ydct start caller YfjG(DecCall(strlit "written")One(strlit "htab_new")YfiJ YfjK)M(Yae _ _ _ D)W I eq_refl eq_refl F eq_refl At)as(h&Ptr&Base&Limit&Align).
change(Yo en h)in Ptr;unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
destruct(YfiK caller body ls rt(proj1 Me)Enter)as(-> &KL&Cap).
destruct(Y2j(set_locals ls(dec_clock caller))fin hp 20 24 4 rv Me Hp Base Limit Align
ltac:(vm_compute;reflexivity)KL Cap Run)as(-> &stop&New).
set(gate:=set_var(strlit "written")(ValWord hp)(set_locals(locals caller)fin))in*.
assert(Cell:w2n(msg+n2w 32)%w+8<=w2n hp)by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
pose proof(YbnA(set_locals ls(dec_clock caller))fin hp _ Me Hp Limit Run _ Cell)as Kept.
assert(Written:Ya gate(strlit "written")hp)by apply Yrs.
rewrite written_first_site in P4,R4.
destruct(tseq _ _ _ _ _ _ _ P4 R4)as[(Bad&_)|[Inside|(z&Insert&P5&R5)]].
- discriminate Bad.
- destruct(lreach_first _ _ _ _ Inside)as[(Bad&_)|(? & ? &L&_)];[discriminate Bad|inversion L].
- destruct(YfiH _ _ _ _ _(path_mapped _ _ _ _ Me(Yac _ _ _ _ P4))Written New Insert)as(_&Loc&_&_&Old).
rewrite recipient_prefix_shape in P5,R5.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P5 R5)as[(Bad&_)|(rd&rl&rr&val&mid&Call&Zero&_&P6&R6)];[discriminate Bad|].
pose proof(YfuB(Seq YfjX YfjY)_ _ ltac:(intros;discriminate)R6)as ->.
destruct Call as(vs&Args&Look&_);rewrite(Yc2 _ _ _ _(proj1 Me)P5)in Look.
pose proof(YbV 2(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs rd rl rr Look(set_locals rl(dec_clock z))mid _(Yc2 _ _ _ _(proj1 Me)P5)Zero)as Data.
set(cond:=set_var(strlit "vz")val(set_locals(locals z)mid))in*.
assert(Names:forall n,n<>strlit "vz" ->FLOOKUP(locals cond)n=FLOOKUP(locals gate)n).
{ intros n Ne;unfold cond;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;destruct(decide _);congruence. }
unfold Ya in Named;rewrite Names in Named by discriminate;rewrite Written in Named;injection Named as<-.
assert(Msg:Ya cond(strlit "msg")msg).
{ unfold Ya;rewrite Names by discriminate;unfold gate,caller;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mem:Yj cond msg 32=Yj z msg 32)by exact(f_equal(fun m=>m(msg+n2w 32)%w)(f_equal fst Data)).
assert(GateCell:Yj gate msg 32=Yj en msg 32)by exact Kept.
assert(Final:Yj cond msg 32=Word key)by(exact(eq_trans Mem(eq_trans(Old _(or_introl Cell))(eq_trans GateCell Slot)))).
exists key;exact(conj(YfuG cond msg key value Msg Final Actual)(conj Low High)).
Qed.
Import QzP QaR.
End QbLX.
Module QbLY.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIO QbIN QbID QbI5 QbI6 QtK QbIC QcR Qm8 SiteEm SiteTracker Qci QJ Qao Qaf QG QQ QT QN Qab QmI Qd0.
Open Scope N_scope.
Local Opaque evaluate.
Import QbIP QbIS QaxA QaxB Qcl Qax Qam QiA Qaa.
Definition delete_call(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "jdel")
|_=>false end.
Example delegated_destroy_check:forallb(fun p=>negb(delete_call p))(subs Yct)=true/\
forallb(fun g=>bool_decide(g=strlit "destroy_storage") ||forallb(fun p=>negb(delete_call p))(subs(bodyof g)))YPb=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfuI {F} mark(en s:state 64 F)site:forallb(fun p=>negb(mark p))(subs Yct)=true ->forallb(fun g=>bool_decide(g=strlit "destroy_storage") ||forallb(fun p=>negb(mark p))(subs(bodyof g)))YPb=true ->code en=Yh ->reached Yct en site s ->mark site=true ->exists u,reached Yct en(Yi guestFn_destroy_storage)u/\ lreach(Yi guestFn_destroy_storage)u site s.
Proof.
intros No Class C Visit Mark;destruct delegation_update_scope as(A&B&_).
pose(YfkZ:=fun f I=>Yru f YPb(proj1(forallb_forall _ _)A f I)).
pose(child_member:=fun g f Ig I=>Yru f YPb(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig)f I)).
destruct(YNo _ _ _ _ Visit)as[L|(p&u&g&xs&b&ls&sh&Prior&Here&Enter&L)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g YPb).
{ destruct(Ydjx Yct en YPb C YfkZ child_member _ _ Prior)as[P|(f&If&Ip)].
- exact(YfkZ g(YKc _ _ _ _(lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(YKc _ _ _ _ Ip Here)). }
pose proof(YbN _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _(YP _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+apply bool_decide_spec in K;subst g;exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+subst b;pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
Theorem YfuJ {F}(en s:state 64 F)site:code en=Yh ->reached Yct en site s ->delete_call site=true ->exists u,reached Yct en(Yi guestFn_destroy_storage)u/\ lreach(Yi guestFn_destroy_storage)u site s.
Proof. exact(YfuI delete_call en s site(proj1 delegated_destroy_check)(proj2 delegated_destroy_check)). Qed.
Theorem YfuK {F}(en z:state 64 F):code en=Yh ->reached Yct en(YKY true)z ->exists writer,reached Yct en(Yi guestFn_destroy_storage)writer/\
reached(Yi guestFn_destroy_storage)writer(YKY true)z.
Proof.
intros C At;destruct journal_origin_checks as(Names&Parents&_).
destruct(Yf2 YeM0(fun _=>false)QaxA.journal_name Names Parents
Yct en z(YKY true)C eq_refl eq_refl At eq_refl)as(p&s&Prior&_& [Bad|(f&xs&ls&rt&N&Here&Enter& ->)]);[discriminate Bad|].
assert(Name:f=strlit "jdel").
{ unfold QaxA.journal_name in N;apply orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;[|reflexivity].
pose proof Enter as(vs&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _ C _ _ Prior)(jname_declaration false)Look)as Bad;discriminate Bad. }
subst f;assert(D:delete_call p=true)by(destruct p;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(YfuJ en s p C Prior D)as(w&W&L).
exists w;split;[exact W|exact(YeU _ w p s _ xs _ ls rt(Yac _ _ _ _ L)Here Enter)].
Qed.
End QbLY.
Module QbLZ.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QT QzI QU QaP QQ Qaw Qab QJ Qkt Qbh QaI QN Qas QG Qae Qa3 Qad.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YfuL {F}(s t:state 64 F)hp row ret a:Ybd s hp row ->w2n hp<=w2n Yz ->code s=Yh ->Ya s(strlit "t")(Yx row) ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Ready Hi Code Tab Run Above.
apply(YvN s t row hp ret Ready Code Tab Run a).
destruct Ready as(Base&Width&Stride&Arrays).
intros(b&n&Segment&Cell&CellEnd).
destruct(Ycw s hp _ _ _ _ Arrays Base Stride b n Segment)as(_&_&End).
change scratchStart with(w2n Yz)in Above;lia.
Qed.
End QbLZ.
Module QbLa.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QY QT QSL Qb09 QU QaD QQ Qab Qac QJ QzI Qb00 QaI QbLZ QTW QN Qas QaQ QaW Qad.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation table_set:= (Yi guestFn_htab_set).
Local Abbreviation table_del:= (Yi guestFn_htab_del).
Local Abbreviation journal_del:= (Yi guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Theorem YfuM {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped en ->Yao s bs pl rows n bo arr tx log builder msg fence first ->reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run High.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&Block&Ts&_).
destruct(Y07 en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&T&K&V).
destruct(YyY s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
subst tab;exact(YLl s t hp row key(n2w 1)ret Ready Hp Hi(path_mapped _ _ _ _ Map Visit)T K V Run a High).
Qed.
Theorem YfuN {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped en ->Yao s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run High.
destruct(YXD en s tx(proj1 Map)Visit Ts)as(tab&key&_&Slot&T&K).
destruct(Yecy clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(inside&last&v&Seen&Eval&End&Live&Table&Key&Fields&Keep)].
- exact(f_equal(fun data=>fst data a)Early).
- assert(AtField:Yj inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(YyY inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
subst tab;change(memory(Yl t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(YfuL inside last hp row v a Ready Hi(proj1(path_mapped _ _ _ _ Map Seen))Table Eval High).
exact(Keep a High).
Qed.
End QbLa.
Module QbLb.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaA QY QT QSL Qb09 QU QaD QQ Qab Qac QJ Qkt Qoy Qb00 QaI QCw QTW Qaq Qas QaQ Qae QaW.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation table_set:=(Yi guestFn_htab_set).
Local Abbreviation journal_del:=(Yi guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Local Lemma YfuO(msg fence first a:word 64):w2n fence<=w2n msg ->w2n msg+176<=w2n first ->YB msg 176 a ->YB fence(w2n first-w2n fence)a.
Proof. unfold YB;lia. Qed.
Theorem YfuP {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped en ->Yao s bs pl rows n bo arr tx log builder msg fence first ->reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->YB msg 176 a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run Cell.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&Block&Ts&BlockRows&TxRows&WarmRows&Group&Distinct&Bounds).
destruct(Y07 en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&T&K&V).
destruct(YyY s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(Low:88<=w2n fence)by(exact(proj1(Bounds _ _ Own))).
exact(Ykr s t h row key(n2w 1)ret Ready Ptr Hi(path_mapped _ _ _ _ Map Visit)T K V Run fence(w2n first-w2n fence)a
Low ltac:(lia)ltac:(lia)((proj1(Yfk _ _))Apart _ _ Own)
(YfuO msg fence first a Fence Msg Cell)).
Qed.
Theorem YfuQ {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped en ->Yao s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->YB msg 176 a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run Cell.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&_).
destruct(YXD en s tx(proj1 Map)Visit Ts)as(tab&key&_&Slot&T&K).
destruct(Yecx clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(inside&last&v&Seen&Eval&End&Live&Table&Key&Fields&Keep&hp&stop&Heap&Stop&Align&Span&BsG&TxG&Domain&Byte&Writes)].
- exact(f_equal(fun data=>fst data a)Early).
- unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(AtField:Yj inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(YyY inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)as(next&row&Next&Hi&Address&_&Ready&Apart).
subst tab.
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(Disjoint:Yaw(fun b len=>b=fence/\len=w2n first-w2n fence)row).
{ intros b len b' len' [-> ->]Segment;exact(Apart _ _ _ _ Own Segment). }
change(memory(Yl t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(YvN inside last row next v Ready(proj1(path_mapped _ _ _ _ Map Seen))Table Eval a(Yd4z row fence(w2n first-w2n fence)a Disjoint(YfuO msg fence first a Fence Msg Cell))).
unfold YB in Cell;apply Writes;[left;lia|lia].
Qed.
End QbLb.
Module QbLc.
Import Base.
Import words alignment.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU QZ QaH QQ QgH QeI Qac Qoy Qbh QaI QJ1 Qaq Qas QaQ QuY Qae Qa3 Qcp Qad.
Open Scope N_scope.
Theorem YfuR {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yao s bs pl rows n bo arr tx log builder msg fence first ->List.In spec(owner_rows owner) ->Yj s(owner_record owner bs tx msg)(record_offset spec)=Word(Yx selected) ->YaP s hp selected ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YM7 s hp selected key ->YbZ s bs tx ->
(forall base off row,(base=bs/\off=72 \/base=tx/\off=8) ->Yan s base off(Yx row) ->YaP s hp row ->Yaw owns row ->Yaw(YZ row)selected) ->mapped s ->Ya s(strlit "t")(Yx selected) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yao t bs pl rows n bo arr tx log builder msg fence first/\YbZ t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
destruct(YeYb s t bs pl rows n bo arr tx log builder msg fence first owner spec selected
hp key value ret R Member Field Selected Heap Al Limit Key Map Tab K V Run)as(stop&target&Next&Span&Addr&Width&Done&Tables&Keep).
split;[exact Tables|].
pose proof R as(h&past&fresh&warm&Ptr&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yo in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as<-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(Ydbu s t bs pl rows n bo arr tx log builder msg fence first hp stop
R Indexes Heap Next(proj1 Span)Domain Byte _ _ _).
- unfold Yj;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros base off row Which Slot Ready Own b len cell Seg Cell.
destruct(proj1 Ready)as(B&W&Wide&Contents).
destruct(Ycw s hp _ _ _ _ Contents B Wide b len Seg)as(Low&Len&Top).
exact(Ykr s t hp selected key value ret(proj1 Selected)Heap Limit Map Tab K V Run
b len cell Low Len Top((proj1(Yfk _ _))(Apart base off row Which Slot Ready Own)b len Seg)Cell).
Qed.
Theorem YfuS {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yao s bs pl rows n bo arr tx log builder msg fence first ->List.In spec(owner_rows owner) ->Yj s(owner_record owner bs tx msg)(record_offset spec)=Word(Yx selected) ->YaP s hp selected ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YJX(Yx selected)(array_order(table_arrays_at selected))
(YcX(table_arrays_at selected))key hp(Yau selected) ->YbZ s bs tx ->
(forall base off row,(base=bs/\off=72 \/base=tx/\off=8) ->Yan s base off(Yx row) ->YaP s hp row ->Yaw owns row ->Yaw(YZ row)selected) ->mapped s ->Ya s(strlit "t")(Yx selected) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yao t bs pl rows n bo arr tx log builder msg fence first/\YbZ t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
exact(YfuR s t bs pl rows n bo arr tx log builder msg fence first owner spec selected
hp key value ret R Member Field Selected Heap Al Limit(or_introl Key)Indexes Apart Map Tab K V Run).
Qed.
End QbLc.
Module QbLd.
Import Base.
Import words.
Import finite_map.
Import list.
Import panSem pan_commonProps.
Import QaA Qbd QY QaH Qa9 Qb9 QaI Qas QaQ Qae QaW Qcp.
Open Scope N_scope.
Local Lemma row_at_index {A B:Type}(P:A->B->Prop)xs ys x:List.Forall2 P xs ys ->List.In x xs ->exists i y,List.nth_error xs i=Some x/\List.nth_error ys i=Some y/\P x y.
Proof.
intros Bound;induction Bound as[|a b xs ys Rel More IH];[contradiction|].
intros[<-|Member].
- exists O,b;auto.
- destruct(IH Member)as(i&y&Left&Right&Good);exists(S i),y;auto.
Qed.
Theorem YfuT {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec changed:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->List.In spec tx_rows ->record_offset spec<>8 ->Yj s tx(record_offset spec)=Word(Yx changed) ->Ybd s hp changed ->forall base off row,(base=bs/\off=72 \/base=tx/\off=8) ->Yan s base off(Yx row) ->YaP s hp row ->Yaw(YZ row)changed.
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Block&Tx&_&Group&Unique&_)Heap Member Different Field Ready base off row Read Slot Live.
unfold Yo in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as<-.
set(members:=(old++fresh)++warm)in*.
assert(Chosen:forall base spec row,YaR s base spec row ->List.In row members ->forall expected,Ybd s hp expected ->Yj s base(record_offset spec)=Word(Yx expected) ->row=expected).
{ intros base0 spec0 item Bind In Expected Rdy Cell.
destruct Bind as((_&Value) &_&_).
apply(Ya8 s hp hp item Expected(proj1(proj1 Group item In))Rdy).
congruence. }
destruct(row_at_index _ _ _ _ Tx Member)as(i&selected&AtSpec&AtSel&Binding).
assert(InSel:List.In selected members).
{ unfold members;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtSel. }
pose proof(Chosen tx spec selected Binding InSel changed Ready Field)as ->.
assert(TxAddr:List.In(Yx changed)(map Yx fresh)).
{ apply in_map;eapply List.nth_error_In;exact AtSel. }
unfold members in Unique;rewrite !map_app in Unique.
apply NoDup_app_remove_r in Unique as Outer.
assert(TxND:List.NoDup(map Yx fresh))by(now apply NoDup_app_remove_l in Outer).
pose proof(NoDup_app_disj(map Yx old) (map Yx fresh)Outer)as Between.
destruct Read as[(-> & ->)|(-> & ->)].
- assert(MemberBlock:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(row_at_index _ _ _ YaF Block MemberBlock)as(j&peer&_&AtPeer&Bind).
assert(InPeer:List.In peer members).
{ unfold members;apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact AtPeer. }
pose proof(Chosen bs YaF peer Bind InPeer row(proj1 Live)(proj2 Slot))as ->.
apply(proj2 Group changed row InSel InPeer);intro Eq.
apply(Between(Yx row));[apply in_map;eapply List.nth_error_In;exact AtPeer|now rewrite<-Eq].
- destruct(row_at_index _ _ _(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(j&peer&AtRead&AtPeer&Bind).
assert(InPeer:List.In peer members).
{ unfold members;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtPeer. }
pose proof(Chosen tx(Build_record_table 8 20 24 32)peer Bind InPeer row(proj1 Live)(proj2 Slot))as ->.
apply(proj2 Group changed row InSel InPeer);intro Eq.
assert(AtAddress:List.nth_error(map Yx fresh)i=Some(Yx changed)).
{ rewrite List.nth_error_map,AtSel;reflexivity. }
assert(AtReadAddress:List.nth_error(map Yx fresh)j=Some(Yx row)).
{ rewrite List.nth_error_map,AtPeer;reflexivity. }
assert(InRange:(i<length(map Yx fresh))%nat).
{ apply List.nth_error_Some;rewrite AtAddress;discriminate. }
assert(Same:i=j)by(apply(proj1(List.NoDup_nth_error _)TxND i j InRange);congruence).
subst j;rewrite AtSpec in AtRead;injection AtRead as ->;apply Different;reflexivity.
Qed.
End QbLd.
Module QbLe.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QgJ QY QT Qb09 QU QdI QZ QaH QQ Qa6 QgH Qab QeI QJ QaI QbLc Q71 QTW QbLd QN Qaq Qas Qaz Qbv QaQ QuY Qae Qa3 QaW Qcp Qad.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation table_set:= (Yi guestFn_htab_set).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Theorem YfuU {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbZ s bs tx ->reached clear_storage en table_set s ->
(forall hp row key,Yo s hp ->Yj s tx 24=Word(Yx row) ->Ybd s hp row ->Ya s(strlit "key")key ->YaP s hp row/\
YJX(Yx row)(array_order(table_arrays_at row))
(YcX(table_arrays_at row))key hp(Yau row)) ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->R t/\YbZ t bs tx.
Proof.
intros R Map Tables Reads Visit Supported Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&_&_&_&_&_&_&_&Ts&_).
destruct(Y07 en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&T&K&V).
assert(Member:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
destruct(YyY s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables Member Field)as(h&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
destruct(Supported hp row key Ptr Field Ready K)as(Row&Query).
refine(YfuS s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields storage_mark_row row hp key(n2w 1)ret Tables Member Field Row Ptr Align Hi Query Reads _(path_mapped _ _ _ _ Map Visit)T K V Run).
intros base off peer Which Slot Live _.
exact(YfuT s bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row
Tables Ptr Member ltac:(discriminate)Field Ready base off peer Which Slot Live).
Qed.
Theorem YfuV {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
code s=Yh ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->R s ->YbZ s bs tx ->evaluate(Yi guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->R t/\YbZ t bs tx.
Proof.
intros R Code Key(Before&After)Tables Reads Run.
set(buf:=YE bs)in*.
destruct(Yjw s t buf ret Code Key ltac:(pose proof(w2n_lt tx);lia)Run)as(Names&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
split.
- exact(Ydbo s t bs pl rows n bo arr tx log builder msg fence first
Tables Before After Names Domain Byte Words).
- pose proof Tables as(hp&past&fresh&warm&Ptr&_&_&BsTx&TxFence&Fence&Msg&First&_).
assert(Stop:Yo t hp)by(unfold Yo;now rewrite Names).
refine(Ydbu s t bs pl rows n bo arr tx log builder msg fence first hp hp
Tables Reads Ptr Stop(N.le_refl _)Domain Byte _ _ _).
+unfold Yj;apply Words;right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+unfold Yj;apply Words;left;rewrite Yq by(pose proof(w2n_lt buf);lia);lia.
+intros base off row Which Slot Ready Away b len cell Seg Cell.
assert(Buffer:YS bs pl rows n bo arr tx log builder fence first buf 64)by(left;apply active_key_region).
specialize(Away buf 64 b len Buffer Seg);unfold YV in Away;unfold YB in Cell.
apply Words;lia.
Qed.
End QbLe.
