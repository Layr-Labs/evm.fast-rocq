From Candidate Require Import ProofBatch0093 ProofBatch0092 ProofBatch0100 ProofBatch0105 ProofBatch0054 ProofBatch0006 ProofBatch0000 ProofBatch0085 ProofBatch0034 ProofBatch0014 ProofBatch0001 ProofBatch0084 ProofBatch0021 ProofBatch0055 ProofBatch0066 ProofBatch0004 ProofBatch0024 ProofBatch0039 ProofBatch0007 ProofBatch0013 ProofBatch0062 ProofBatch0058 ProofBatch0002 ProofBatch0080 ProofBatch0091 ProofBatch0081 ProofBatch0090 ProofBatch0067 ProofBatch0018 ProofBatch0003 ProofBatch0023 ProofBatch0022 ProofBatch0083 ProofBatch0082 ProofBatch0086 ProofBatch0063 ProofBatch0035 ProofBatch0057 ProofBatch0047 ProofBatch0095 ProofBatch0094 ProofBatch0098 ProofBatch0077 ProofBatch0074 ProofBatch0011 ProofBatch0071 ProofBatch0040 ProofBatch0046 ProofBatch0073 ProofBatch0052 ProofBatch0056 ProofBatch0036 ProofBatch0069 ProofBatch0089 ProofBatch0045 ProofBatch0065 ProofBatch0025 ProofBatch0012 ProofBatch0078 ProofBatch0051 ProofBatch0043 ProofBatch0026 ProofBatch0010 ProofBatch0097 ProofBatch0096 ProofBatch0009 ProofBatch0019 ProofBatch0072 ProofBatch0059 ProofBatch0060 ProofBatch0005 ProofBatch0101 ProofBatch0075 ProofBatch0064 ProofBatch0044 ProofBatch0037 ProofBatch0102 ProofBatch0032 ProofBatch0103 ProofBatch0070 ProofBatch0029 ProofBatch0038 ProofBatch0020 ProofBatch0041 ProofBatch0053 ProofBatch0068 ProofBatch0099 ProofBatch0008 ProofBatch0076 ProofBatch0049 ProofBatch0028.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Stdlib Require ZArith.

Module Qbqu.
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
Import QbSx QlT Q8t Qbqt QbSC Qar QY QT Qke Qau Qan QaJ QaF Qaj QqH QQ QaL Qa8 QbP Qbm Qab Qai QJ Qaa QN QG Qee QbM Qac.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.


Import Ast HostMemory.


Theorem Yh6v input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
YbY s tx ->Yey bs tx msg fence first s ->
YuX start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->
YtB bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yaq=Some(ValWord(n2w 71)) ->
evaluate(YA,s)=(None,t) ->
YtB bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder Sys Path Hit U V Time Floor Order Fields Read Fund(Ix&e&r0&a&b&_&Lo&_& ((E&R&_) &L))Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Path Hit)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YWd start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M(Qau.Yae guestAst _ s0 D)U V Sys Path Hit Time Fund)
as(_&_&root&stack&ev&rec&tail&l&N&X&C&Buf).
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
pose proof St as(Ev&Cur&_).
unfold YF in E,Ev;rewrite Ev in E;injection E as<-.
rewrite Cur in R;injection R as<-.
refine(YgF2 main sys s t 71 ev rec bs pl rows n bo arr tx log builder msg fence first a b
(or_introl eq_refl)At Fetch Ms Fr Lo Gap(conj(conj St Ix)(conj St L))_ Call).
intros h y r Site Eq((_&Ih) &_&Lh)Run Good.
destruct(Yji s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(Xh&Rh&_).
destruct(proj1(Ynn bs tx msg fence first s h Eq Read)ev(proj1(proj1(proj1 Xh))))
as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
pose proof(proj1 Lh)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Hi;lia. }
assert(Fh:YbY h tx).
{ apply(YhD s h tx Fields);intros spec I;unfold Yj;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). }
assert(Bh:Yad h ev)by(change(Yad(Yl h)ev);rewrite Eq;exact Buf).
destruct(Yh6u input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target
D Sys Site U V Time Floor Order N Lim Ptr Tgt Fh TK
(conj Bh(conj(conj Xh(conj Rh(fun a _=>eq_refl)))(conj Ih(ex_intro _ a(ex_intro _ b Lh)))))Run Good)as(_&Jy&Iy&aa&ak&Ly).
pose proof(proj1(proj1(proj1 Jy)))as Sy;split;[exact(conj Sy Iy)|exists aa,ak;exact(conj Sy Ly)].
Qed.
End Qbqu.

Module Qbqv.
Import Qmw QbRW QbR7 QrP QbQA QZ QjZ QoN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QbRV Qok QbR5 QlT Qdg Qar Qke QgA Qh7 Qb3 Qet QaJ Qc4 QaX Qbe Qb4 Qak QbY QaF QbM Qaj QcO QqH QbB Qa4 QQ QaL QbP Qcm Qbm Qab Qai QaE QqG QnH QJ Qac Qag QWI QeN Qaa QN QG Qat Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import ListNotations.



Lemma Yh6w {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
YtB bs pl rows n bo arr tx log builder msg fence first s ->
YgAk s bs tx msg fence first.
Proof.
intros(((Tables&_) &_) &_).
exists(YS bs pl rows n bo arr tx log builder fence first).
split;[exact Tables|];split;left;left.
- right;right;right;right;right;split;reflexivity.
- right;right;right;left;left;left;split;reflexivity.
Qed.

Lemma Yh6x input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=YfA start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->YbR start x ->source_work YI YV(dec_clock x)=Some j ->
~YbS(dec_clock x)y j ->eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
let en:=Ybm(Ya5(dec_clock x))pc in
(forall root stack ev rec tail l u,
YaK(dec_clock x)ev rec tail ->
reached QG.entry_call start YA en ->
nested_frames root stack((ev,rec)::tail) ->
rj_inv en ev rec tail l bs tx msg fence first en ->Yad en ev ->
evaluate(YA,en)=(None,u) ->
(rj_inv en ev rec tail l bs tx msg fence first u/\Yad u ev) /\
YtB bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first u/\
(tail=[] \/forall items,
Ybw en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items ->
exists kept,Ybw u bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo kept/\
forall q,List.In q kept ->List.In q items)) ->
Head y/\YbR start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Body.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof Live as(Rd&_&_).
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&_).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaK(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &_).
destruct(Yji(dec_clock x)en(dec_clock x)root stack ev rec tail l bs tx msg fence first Nest eq_refl
(conj Xs(conj(CR ev rec tail Cs)(fun addr _=>eq_refl))))as(Xen&Cen&_).
assert(Buf:Yad en ev).
{ destruct Bx as(e&r&tl&rt&st&L' &_&_&_&_&Buf&_).
pose proof(proj1(proj1 L'))as E;unfold YF in E,Ev;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev.
rewrite Ev in E;injection E as<-;exact Buf. }
pose proof(fun u Site=>Body root stack ev rec tail l u Cs Site Nest(conj Xen(conj Cen(fun a _=>eq_refl)))Buf)as Effects.
split.
2:{ apply(YgC7 input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Ba child prev S Buf' Fe Gap.
pose proof(proj1(proj1 Xen))as(E&R&_).
change(Yay en child prev)in S.
pose proof(proj1 S)as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
destruct(Effects u Site Call)as((((St&_) &_&Obs) &Buffer) &_).
exact(conj(conj St Obs)Buffer). }
destruct(YeQ x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YV(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(YlR _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct(YnJ(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(Effects u Site Call)as(((Xu&Cu&Ob) &_) &Owned&Rows).
assert(MG:Yy y=Yy u)by exact(f_equal(@Yy _)End).
assert(Cy:Ycp y bs tx msg fence first((ev,rec)::tail))
by exact(Yko u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail l y)by exact(Yhg u y root stack ev rec tail l Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:Yeb(dec_clock x)y ev rec)by(intros a Cond;change(memory(Yl y)a=memory(dec_clock x)a);rewrite End;exact(Ob a Cond)).
split;[exact(YfYG start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].

destruct(YUV start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp&_).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End(Yh6w u _ _ _ _ _ _ _ _ _ _ _ _ Owned)). }
intros e r tail'(E&R&Ch).
pose proof(proj1(proj1 Xy))as(Et&Crt&_).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(Yls y ev rec _ Sp _ Ch)as Agree;injection Agree as<-.
apply(YgAp u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
intros parent prev I.
destruct(Ylv _ _ _ _ _ Nest parent prev I)as(Above&Fp).
assert(Hi:Ypg en u ev).
{ pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros a Xhi;apply Ob;split;[right;exact Xhi|].
intro Ex;subst a;rewrite Yq in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }

pose proof(Y1u en u ev parent prev Hi Fp Above(proj1(proj2(proj1(proj2 Xen)))parent prev I))as Back.
destruct Rows as[->|Keep];[contradiction|].
pose proof(YgAp(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo
eq_refl(proj2(proj2 Live)ev rec tail Cs))as Init.
destruct(YKR en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo
(Init parent prev I))as(items&R0&Clear).
destruct(Keep items R0)as(kept&R1&Sub).
apply(Y3s u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo kept R1).
intros r Ir b len c k' Alloc;exact(Clear r(Sub r Ir)b len c k'(Back b len Alloc)).
Qed.

Lemma Yh6y input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=YfA start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->YbR start x ->source_work YI YV(dec_clock x)=Some j ->
~YbS(dec_clock x)y j ->eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
let en:=Ybm(Ya5(dec_clock x))pc in
(forall root stack ev rec tail l u,
YaK(dec_clock x)ev rec tail ->
reached QG.entry_call start YA en ->
nested_frames root stack((ev,rec)::tail) ->
rj_inv en ev rec tail l bs tx msg fence first en ->Yad en ev ->
evaluate(YA,en)=(None,u) ->
(rj_inv en ev rec tail l bs tx msg fence first u/\Yad u ev) /\
YtB bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first u/\
(tail=[] \/forall items,
Ybw en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items ->
Ybw u bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items)) ->
Head y/\YbR start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Body.
refine(Yh6x input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Run.
destruct(Body root stack ev rec tail l u Cs Site N J Buf Run)as(Packet&Read&Rest).
split;[exact Packet|split;[exact Read|]].
destruct Rest as[Nil|Keep];[now left|right].
intros items R;exists items;split;[exact(Keep items R)|auto].
Qed.
End Qbqv.

Module Qbqw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QjA QbEq QlT QbSK QbSC Qpm QY QT Qke Qan QaJ QZ QSs QbM Qaj Qn5 QgL QaU QqH QdH QdX Qyr QQ Qa8 QbP Qfv Qab Qai QJ QaV Qac Qag Qaa QN QkE QbEs QG Qd8 Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Theorem Yh6z input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
(w2n target+20<=w2n bs \/(w2n Yz<=w2n target/\w2n target+20<=dimword 64) \/
forall en,reached body h(Yh guestFn_get_account)en ->Yd5 en bs tx target) ->
let P:=fun s=>Yad s ev/\rj_inv h ev rec tail l bs tx msg fence first s/\
Yet s bs pl rows n bo arr tx log builder msg fence first/\
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->Yaf r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
refine(Yfav body h h t ev cm target r P(reached_root _ _)
(path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Buf&J&Ix&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Yen x y ev(f_equal(@Yy _)F)Buf)|].
exact(conj(Yji x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(YjU x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(proj2(Yil x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(Buf&J&Ix&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(proj2(Ysl stmt x y ev rec fuel o Check Mx Fr(conj St Buf)Call Flow))|].
exact(conj(Ytc x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(YqG stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow))
(proj2(Ysc stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(Buf&J&Ix&L)Get.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(YaO _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(YeV en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
assert(Mode:Yd5 en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(YdfM en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(YfZ en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
split.
{ apply(YiL en z ev).
- exact(YsV en z _(proj1(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Visit)))Get _(or_intror(or_intror(or_intror eq_refl)))).
- intros i I;unfold Yj;unfold YmJ in I.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
refine(Y2W input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ Sys Visit) (proj1 L)_ Kp Key Sp _ _ U V Get(N.le_trans _ _ _ Time T)).
all:try rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
all:lia.
- exact Buf. }
split.
+exact(YNs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+exact(Yfas input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.

Theorem Yh70 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
(forall h,reached main sys body h ->Yl h=Yl s ->w2n target+20<=w2n bs \/(w2n Yz<=w2n target/\w2n target+20<=dimword 64) \/
forall en,reached body h(Yh guestFn_get_account)en ->Yd5 en bs tx target) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yet s bs pl rows n bo arr tx log builder msg fence first ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
Yad s ev ->eval s Yaq=Some(ValWord(n2w 71)) ->
evaluate(YA,s)=(None,t) ->
(rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev) /\
YtB bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Buf Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
split.
2:{ exact(YgF3 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b
D Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Fetch Call). }
refine(YgFb main sys s t root stack ev rec tail l 71 bs tx msg fence first(or_introl eq_refl)At Fetch Ms N _ Call).
intros h y r Site Eq Run Good.
destruct(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) & (_&Lh) &Ih).
assert(Bh:Yad h ev)by(change(Yad(Yl h)ev);rewrite Eq;exact Buf).
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yj h ev 112=Word cm)by(unfold Yj;rewrite Mem;exact C).
assert(Th:Yj h cm 32=Word target)by(unfold Yj;rewrite Mem;exact Target).
destruct(Yh6z input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b
D Sys Site U V Time Floor Order N Lim Ch Th(TK h Site Eq)
(conj Bh(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh)))Run Good)as(By&Jy&_).
exact(conj Jy By).
Qed.
End Qbqw.

Module Qtq.
Import QbVg Qaz QbVF QbV7 QaC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbcs Qok QlT Qbqv Qdg Qar QT Qan QaJ Qc4 QaX Qbe Qb4 Qak QbY QaF Qaj QcO QwN Qpd QbB Qa4 QQ QaL Qcm Qab Qai QaE QnH QJ Qaa QN QG Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import ListNotations.

Import Qbqw Qi4 Q3H Qga.
Definition Yh71(s t:state 64 HostMemory.HostMemory)j bs tx:Prop:=
~YbS s t j/\exists pc(b:word 8),
eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) /\
((w2n b=49 \/w2n b=63 \/w2n b=59) \/
w2n b=60 \/ (w2n b=71/\selfbalance_ready(Ybm(Ya5 s)pc)bs tx)).

Lemma Yh72 input ctxt s0 k lower sys head x y j bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+64<=w2n log ->
QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=YfA start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->YbR start x ->source_work YI YV(dec_clock x)=Some j ->
YeM bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
YlJ x ->Yh71(dec_clock x)y j bs tx ->Head y/\YbR start y.
Proof.
intros D start U P main Sys Path TimeSys Floor Before After KeyGap Past On Step Time Head Live Bx W(Ix0&W0&_)Meter(NC&pc&b&Pc&Fetch&Kind).
pose proof(Yn _ _ _ _ _ _ Sys Path)as At.
refine(Yh6y input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybm(Ya5(dec_clock x))pc)in*.
destruct(Y3C bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl(conj Ix0 W0))
as(Ix&child&r&aa&ak&Fr&Lo&Gap& (E' &R' &_) &L).
pose proof(proj1(proj1(proj1 J)))as(E&R&_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YeQ x On)as(w&G&Pos&Tick).
pose proof(Yn _ _ _ _ _ _ Path(Yck head x Past))as Visit.
assert(Iter:reached main sys YV(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(YlR _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.
destruct Kind as[Kind|[Copy|(Code&Ready)]].
{ destruct(Ygdi input ctxt s0 k sys en u(w2n b)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak
D Kind Sys Here U P TimeSys Floor Order N Lo J Ix L Buf Fetch Call)as(A&B).
refine(conj A(conj B _)).
right;intros items Rows.
exact(YgLx input ctxt s0 k sys en u(w2n b)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak first(n2w 0)address lo items
D Kind Sys Here U P TimeSys Floor Order N Lo J Ix L Before After KeyGap Rows Fetch Call). }
{ unfold w2w in Fetch;rewrite Copy in Fetch.
destruct(YgFe input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak
D(proj1(YqA x en Meter eq_refl))Buf Sys Here U P TimeSys Floor Order N Lo J Ix L Fetch Call)as(A&B).
refine(conj A(conj B(or_intror _))).
intros items Rows.
exact(YgMm input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak first(n2w 0)address lo items
D(proj1(YqA x en Meter eq_refl))Buf Sys Here U P TimeSys Floor Order N Lo J Ix L Fetch Call Before KeyGap After Rows). }
unfold w2w in Fetch;rewrite Code in Fetch.
destruct(Ready ev E)as(cm&target&Lim&Msg&Tgt&TK).
pose proof(Yh70 input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first cm target aa ak
D Sys Here U P TimeSys Floor Order N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])Lo J Ix L Buf Fetch Call)as Out.
refine(conj(proj1 Out)(conj(proj2 Out)(or_intror _))).
intros items Rows.
refine(YgLo input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first cm target aa ak first(n2w 0)address lo items
D Sys Here U P TimeSys Floor Order Before After N Lim Msg Tgt _ Lo J Ix L Rows Fetch Call).
intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption].
Qed.
End Qtq.

Module Qbqx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qb4I QbS5 QbS4 QsY QbRW QbRU Qar Qet QcA QaJ QaF QbM QaC QqH QQ QbP Qu1 Qbm QJ QeN QN QG Qad Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.

Import ListNotations.

Lemma Yh73 {F}(start en u:state 64 F)root stack ev rec tail l op bs tx msg fence first hp:
mapped start ->reached QG.entry_call start YA en ->
160<=op<=164 ->eval en Yaq=Some(ValWord(n2w op)) ->mapped en ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
Ycp en bs tx msg fence first((ev,rec)::tail) ->
Yad en ev ->Y8 en ->Yd8 en ->YgEe en ->
Yo en hp ->w2n hp<=scratchStart ->
evaluate(YA,en)=(None,u) ->
(rj_inv en ev rec tail l bs tx msg fence first u/\Yad u ev) /\
YgEd en u ev rec hp(YgEa hp).
Proof.
intros M Site Range Fetch Men N X C Buf Arena Ready Scratch Ptr Hi Call.
pose proof(YgEf en ev rec tail l hp X Ptr Hi Scratch)as Storage.
destruct(YuG en ev Buf Arena(Ready ev(proj1(proj1(proj1 X)))))as(H32&H64&Gas&Align&_).
split.
- exact(YgEh start en u root stack ev rec tail l op _ _ bs tx msg fence first hp C Storage
M Site Range Fetch Men N X Buf Arena(Ybp _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
- exact(Y5v start en u root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Men N X Buf Arena(Ybp _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
Qed.

Lemma Yh74(start:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo en op:
mapped start ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Y8 en ->(forall ev,YF en ev ->Yad en ev) ->
160<=op<=164 ->Yd8 en ->YgEe en ->
YgC4 start bs pl rows n bo arr tx log buf address msg fence first lo op en.
Proof.
intros M Before After Arena Buf Range Ready Scratch u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness Call.
pose proof(YRC en u _ Men Bn(YgEZ op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Witness as(Pw&Rpe&Pfx&Pk).
pose proof Rpe as(hp&_&_&_&H&A&Max&_).
destruct(Yh73 start en u root stack ev rec tail l op bs tx msg fence first hp M Site Range Bn Men Nest Xen Cen
(Buf ev(proj1(proj1(proj1 Xen))))Arena Ready Scratch H Max Call)
as(((Xu&Cu&Ob) &_) &_&Bs&Ts&Keep&_&stop&Top&Al&Span).
refine(conj Cu(conj(ex_intro _ l Xu)(conj Ob(conj _ _)))).
- exists Pw;split;[|exact(conj Pfx Pk)].
exact(YFz en u bs tx msg fence first hp stop Pw Rpe H Top Al Span Bs Ts Dom Be Keep).
- intros parent prev I Back Live.
apply(packet_interval en u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp stop
Live H Top Al Span Before After Dom Be).
+intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[exact Bs|exact Ts|apply J;cbn;tauto].
+intros a _;exact(Keep a).
+intros b len Alloc;left;exact(Back b len Alloc).
Qed.
End Qbqx.

Module Qtu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRV QsY Qbqx Qga Qok QbRU Qdg Qke Qau Qb3 QaJ Qc4 QaX Qbe Qb4 Qak QbY QaF Qaj QcO QaC QbB Qa4 QQ QaL Qbm Qai Qcz QaE QJ Qaa QN QG Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Lemma Yh75 input ctxt s0 k lower head x y j pc(b:word 8)bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=YfA start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->YbR start x ->source_work YI YV(dec_clock x)=Some j ->
~YbS(dec_clock x)y j ->eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
let en:=Ybm(Ya5(dec_clock x))pc in
eval en Yaq=Some(ValWord(w2w b)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->160<=w2n b<=164 ->
YlJ x ->YgEe en ->Head y/\YbR start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Fetch Before After Range Meter Scratch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(Ymq start x Yca lower M(Yae guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
pose proof(proj1(YqA x en Meter eq_refl))as Ready.
split.
- apply(YgC6 start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
refine(Yh74 start bs pl rows n bo arr tx log buf address msg fence first lo en _ M Before After Arena _ Range Ready Scratch).
destruct Bx as(e&r&tl&rt&st&L&_&_&_&_&Buf&_).
intros ev Act;change(YF x ev)in Act.
pose proof(proj1(proj1 L))as E;unfold YF in E,Act;rewrite E in Act;injection Act as<-;exact Buf.
- apply(YgC7 input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Ba child prev S Buf Fe Gap.
destruct Live as((Full&C) &_).
destruct(proj1 Full)as(ev&rec&tail&root&stack&X&N&Spill&_).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Cs:YaK(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Yji(dec_clock x)en(dec_clock x)root stack ev rec tail l bs tx msg fence first N eq_refl
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
pose proof(proj1(proj1 Xa))as(E&R&_).
change(Yay en child prev)in S.
pose proof(proj1 S)as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof Ca as(owns& (hp&_&_&_&Ptr&_&Hi&_) &_).
destruct(Yh73 start en u root stack ev rec tail l(w2n b)bs tx msg fence first hp
M Site Range Fetch Men N Xa Ca Buf Ba Ready Scratch Ptr Hi Call)as((((St&_) &_&Obs) &Buffer) &_).
exact(conj(conj St Obs)Buffer).
Qed.
End Qtu.

Module Qbqy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qid QTS QbUq Qir QcM Qrf Qar Qah QT7 QaJ QQ Qab QJ Qac Q8O QN Qaq QG Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.


Import SourceSemantics.


Section Cache.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>YNU start(Yl x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).


Lemma Yh76(a b:state 64 F):
mapped start ->reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w 64)) ->
YlU bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a ->
evaluate(YA,a)=(None,b) ->C a ->C b.
Proof.
intros Ms Site Fetch(ev&rec&ca&cb&Fr&Low&Gap&St&_)Body Cache kb Key.
pose proof(path_mapped _ _ _ _ Ms Site)as M.
assert(K:FLOOKUP(globals a)Yee=Some(ValWord kb)).
{ pose proof(Yap _ _(proj1(proj2(proj2 evm_startup_checks))) (YA,a) (proj1 M)eq_refl _ _ Body)as Eq;cbn[snd]in Eq;rewrite<-Eq;exact Key. }
destruct(Cache kb K)as(ws&item&Work&Record& (h&H&A&Cap&L&R) &KeyAway&BufAway&hp&old&fresh&warm&Layout&Sep).
pose proof Layout as(P&Al&Max&_).
assert(h=hp)by(change(Yo a h)in H;change(Yo a hp)in P;unfold Yo in H,P;rewrite H in P;injection P;auto).
subst h.

pose proof Layout as(_&_&_&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Max.
destruct(YgLO start a b ev rec(n2w 64)bs Ms Site ancestor_byte_checked Fetch Fr Low Gap St Bs ltac:(lia)Body)as(_&Keys&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Hb:Yo b hp)by(unfold Yo;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item;split;[exact Work|split;[exact Record|split]].
- exists hp;split;[exact Hb|split;[exact A|split;[exact Cap|split;[exact L|]]]].
refine(Yis(Yl a)(Yl b)hp hp ws item R(N.le_refl _)_ D B _).
+exact(Yap _ _(proj1 ws_pointer_after_init) (YA,a) (proj1 M)eq_refl _ _ Body).

+intros c len q Seg Fit;apply W.
*specialize(Record c len Seg);unfold YOB,YU,YB in*;lia.
*pose proof(YkU(Yl a)hp ws item L R c len Seg)as(_&_&End).
unfold YB in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(YgLP(Yl a)(Yl b)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm Layout Hb Al(conj(N.le_refl _)Max)_ _ D B _).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros q Outside Bound;apply W;[exact Outside|lia].
Qed.
End Cache.
End Qbqy.

Module Qbqz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QgG Qid QbUu Qrf Qar Qah QaJ Qaj Qa9 QayU QwN QEe Qme QQ Qbm Qab QJ Qac QN Qaq QG Qaz Qby Qfg QbDb Qae QdB Qoy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydj YA=true.
Proof. vm_compute;reflexivity. Qed.

Import ListNotations.

Theorem Yh77 input ctxt s0 k a out bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w 92)) ->
YlU bs pl rows n bo arr tx log builder msg fence first a ->
evaluate(YA,a)=(None,out) ->
YNU start(Yl a)bs pl rows n bo arr tx log builder msg fence first ->
YNU start(Yl out)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder D start Site Fetch(ev&rec&ca&cb&Fe&Low&Gap&St&Rp&_)Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Site)as M.
pose proof Rp as(hp0&_&_&_&Hp0&Al&Hi0&BT&TF&FM&MF&FH&Bs&Ts&_).
change(w2n Yz)with scratchStart in Hi0.
pose proof(Yfr input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yz)with scratchStart;lia))as(Ok1&Ok2).
destruct(YJZ input ctxt s0 k a D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached YA a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylp input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(YE bs)+52<=scratchStart)by lia.
destruct(Y6l input ctxt s0 k a out ev rec kb(YE bs)D Site Fetch Fe Low Gap St Kb Sk KF SF Call)as(_&Keys&Wint).



refine(YgLV start bs pl rows n bo arr tx log buf msg fence first a out M Call(fun key I=>Keys key(in_or_app _ _ _(or_introl I)))_).
intros key ws item hp old fresh warm Bind Work(_&SK&KB&_)Ready Layout x End Cell.
rewrite Kb in Bind;injection Bind as<-.
pose proof Layout as(_&_&Max&_);change(w2n Yz)with scratchStart in Max.
apply Wint;[|lia].
destruct Cell as[(c&len&Seg&C)|Cell].
{ specialize(SK c len Seg);specialize(KB c len Seg).
unfold YU in KB,SK;unfold YB in C;unfold YSv;lia. }
pose proof(YHS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout x Cell)as Below.
split;[right;lia|].
destruct Cell as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YB in C;try lia.
pose proof Layout as(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_).
destruct(proj1 Group r I)as(_&Away).
assert(Key:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)
by(left;apply QgG.active_key_region).
specialize(Away _ _ b len Key Seg);unfold YU in Away;lia.
Qed.
End Qbqz.

Module Qbr0.
Import QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaL QJ Qbe QaX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX.
Import Parameters.
Import SourceSemantics.
Import Qbm QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qbe Qap Qae Qnt QbM Qav Qcz Qai QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB.
Import Qng QpA BBCopy Qad Qme Qrn Qbj.
Import QoC Qpz Qan QrK.

Import QbUu QcM Qi4 Qrf Qmt Qaq Qd5.
Theorem Yh78 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)v ev rec bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->Ymr s v ->
w2n YG<=w2n bs ->QUM.Y24 s ->
mapped s ->Y8 s ->Yay s ev rec ->Yad s ev ->
eval s Yaq=Some(ValWord(n2w v)) ->
YlU bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
evaluate(YA,s)=(None,t) ->
YNU start(Yl s)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
YNU start(Yl t)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros Decl start Site Kind Sponge Kready M A X Buf Fetch(child&r&a&b&Fr&Lo&Gap&St&L)Call.
pose proof(proj1 X)as(E&R&_&Bank);pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Ptr&Align&Lim&_).

destruct(YgFf input ctxt s0 k s t v ev rec hp Decl Site Kind Kready M A X Buf Fetch Fr Lo Gap Ptr Lim Call)
as(_&Keys&Interval).
refine(YgLV start bs pl rows n bo arr tx log buf msg fence first s t M Call Keys _).
intros kb world item top olds new hot _(Room&_)_ Cache Layout q End Cell.
pose proof(proj1 Layout)as P;change(Yo s top)in P.
unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-.
apply Interval;[|exact End].
destruct Cell as[(c&len&Seg&Cell)|Cell].
- unfold YB in Cell;destruct Seg as[(-> &_)|Seg];[lia|].
destruct Cache as(_&_&_&Before&Ready).
pose proof(YtL _ _ _ Ready _ _ Seg);lia.
- pose proof(YHS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell);lia.
Qed.
End Qbr0.

Module Qbr1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl Qeo QjA QbEq QbHP QbMR QbVH QbVG QGb QZ6 Qjg QbHO QbHK Qar Qe2 QT QU Qke Qnk Qau Qan QZ QcH Qaj Qn5 QgL QaU Qbq QqH QdX QQ QbT Qa8 QbP QeF Qab Qai Qcg QJ Qcd QeI Qac Qag Qaa QN QkE QG Qav Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Theorem Yh79 input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq Yxz(panLang.DecCall(if ext then strlit "code" else strlit "a")(YPX ext)(YwD ext)[panLang.Var Local(strlit "addr")]T))))) ->
Yef(effect_function YcH 3)T=true ->
(Yef(effect_function YcH 2)chg=true/\
keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->YbF h ws item kb bs pl rows n bo arr tx log builder msg fence first ->
(forall en z v,ext=true ->reached main sys(YAW ext)en ->
evaluate(YAW ext,en)=(Some(panSem.Return v),z) ->lower<=clock z ->
Y8 en ->Ya en(strlit "addr")(ev+n2w 240)%w ->
(exists aa ak,Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en) ->YbF en ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbF z ws item kb bs pl rows n bo arr tx log builder msg fence first) ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ya3 t ev rec/\YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Work C0 Ext Run Good Low.
assert(Move:forall x y:state 64 HostMemory.HostMemory,Yl y=Yl x ->
Ya3 x ev rec/\YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ya3 y ev rec/\YbF y ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros x y Eq(St&C);exact(conj(YhZ x y ev rec(f_equal(@Yy _)Eq)St)
(YcK x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq C)). }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YgLz ws item kb bs pl rows n bo arr tx log builder msg fence first _ h h t h root stack ev rec tail l a b _ _ _ r C0 Ms S0 Bh Run Good)
as[(Done&Saved&_)|(u1&l1&_&S1&M1&B1&C1&_&_&_&R1&F1)];[exact(conj(proj1(proj1(proj2(proj2 Done))))Saved)|apply(Move l1 t F1)].
destruct(YgM2 ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u1 l1 h root stack ev rec tail l a b _ _ _ _ r C1 Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2&C2&_&_&A2&_&R2&F2);apply(Move l2 l1 F2).
destruct(YgM0 ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u2 l2 h root stack ev rec tail l a b _ _ _ _ r C2 Ms S2 B2 R2 Good)
as[(Done&Saved&_)|(u3&l3&c&S3&M3&B3&C3cache&_&_&Loc3&R3&F3)];[exact(conj(proj1(proj1(proj2(proj2 Done))))Saved)|apply(Move l3 l2 F3)].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ split;[exact(proj1(YqG chg u3 l3 ev rec 2 _ bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Lf))|].
exact(Yfwz ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf C3cache). }
pose proof(Yfwz ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I C3cache)as C4cache.
pose proof(Ytc u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeG _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YT8 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start Yxz u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKn start u4 lower(strlit "c")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(YgM9 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")ws item kb
M4(conj N(conj I4(conj LF4(proj2 IS4))))C4cache A4 C4 E5)as C5.
destruct(YM5 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&_&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh0 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(YwD ext)=Some([(strlit "addr",One)],(YAW ext,YPX ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(YwD ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(YhN(YwD ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Move last l3 Ft).
pose proof(Yji u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yf6 h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YAW ext)en).
{ eapply Yn;[exact At|rewrite Shape;exact In]. }
pose proof(YcK u5 en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C5)as Cen.
assert(Cz:YbF z ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ destruct ext.
- exact(Ext en z v eq_refl Site Body ltac:(lia)Arena5 Kaddr(ex_intro _ aa(ex_intro _ ak Ben))Cen).
- assert(Key:Yd5 en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(YfZ en bs tx _(YdM u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
exact(Yfwx input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Site U P Body ltac:(lia)Work Sponge _ Kp Kb Kaddr Cen). }
assert(Post:exists a1 b1,Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 z).
{ destruct ext.
- exact(Yfga input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body).
- assert(Key:Yd5 en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(YfZ en bs tx _(YdM u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
destruct Ben as(_&_& (_&Len) &Hen).
destruct(Yfas input ctxt s0 k sys en z(ev+n2w 240)%w v ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Hen Kaddr Key Fr Len Spen ltac:(pose proof(YaM _ _ _ N)as((_&Gap&_) &_);lia)Body)as(Hz&Lz).
pose proof(YNs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1 Len)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
exists aa,ak;exact(conj N(conj Iz(conj(conj(proj1(proj1(proj1 Iz)))Lz)Hz))). }
destruct Post as(a1&b1&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
pose proof(path_mapped _ _ _ _ Ms Next)as M6.
pose proof(Yf6 h z u6 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl Bz)as B6.
pose proof(proj1(proj1(proj2(proj2 B6))))as St6.
split.
- exact(proj1(proj1(proj2(proj2(YO1 h u6 last root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 T 3 r Ct M6 B6 Tail Lf))))).
- exact(Yfwz ws item kb bs pl rows n bo arr tx log builder msg fence first T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf
(YcK z u6 ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)).
Qed.
End Qbr1.

Module Qbr2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA Qbr1 QGb QbVV QbSC Qrf QT Qah Qke QT7 Qan QaJ Qaj Qn5 QqH QdH QdX QQ Qa8 QbP Qbm Qfv Qab Qai QJ QaV Qac Qaa Q8O QN QGL QG QbVS QVE Qap Qae QZ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.


Theorem Yh7A input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start main sys ->reached main sys YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yet s bs pl rows n bo arr tx log builder msg fence first ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yaq=Some(ValWord(n2w op)) ->
evaluate(YA,s)=(None,t) ->
YNU start(Yl s)bs pl rows n bo arr tx log builder msg fence first ->
YNU start(Yl t)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Fetch Call Cache kb Key.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YAT)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
assert(K:FLOOKUP(globals s)Yee=Some(ValWord kb)).
{ pose proof(Yap _ _(proj1(proj2(proj2 evm_startup_checks))) (YA,s) (proj1 Ms)eq_refl _ _ Call)as Eq;cbn[snd]in Eq;rewrite<-Eq;exact Key. }
destruct(Cache kb K)as(ws&item&Work&Record&Input).
exists ws,item;split;[exact Work|split;[exact Record|]].
refine(YcK t(Yl t)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl _).
refine(YgMV main sys s t op ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
Byte At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(YjU s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(Yil s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
pose proof(YcK(Yl s)h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
destruct(Yji s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
assert(Ty:lower<=clock y).
{ pose proof(YaO _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct Kind as[->|[->| ->]].
- exact(Yh79 input ctxt s0 k _ YCl Yj1 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D op_balance_shape(proj1 account_tails_checked)YyA Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Work Ch0 ltac:(intros en z v E;discriminate E)Run Good Ty).
- exact(Yh79 input ctxt s0 k _ hash_tail Yj1 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D op_extcodehash_shape(proj2 account_tails_checked)YyA Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Work Ch0 ltac:(intros en z v E;discriminate E)Run Good Ty).
- refine(Yh79 input ctxt s0 k _ size_tail YBo true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Work Ch0 _ Run Good Ty).
intros en z v _ AtCode Body Low _ Addr(aa&ak&_&_&_& (RM&CacheCode&Idx) &_)CacheEn.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(YgMR input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
(ev+n2w 240)%w D Sys AtCode U V Low Floor Work CacheEn RM CacheCode Idx Order Addr Hi Fit Body).
Qed.
End Qbr2.

Module Qbr3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QjA QbVT QbVU QGb QbVV Qjg QbSI QbSJ Q8s Qrf QT Qah Qke QT7 Qan QaJ QaF QbM Qaj Qn5 QaU QqH QdH QdX QQ Qa8 QbP Qbm Qfv Qab Qai Qcg Qao QJ QaV Qcd Qac Qag Qaa Q8O QN QG Qd8.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.


Theorem Yh7B input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
Yd8 h ->Yad h ev ->
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Ya9 start ws ->YbF h ws item kb bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yaf r ->
Ya3 y ev rec/\YbF y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Work Cache Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaO _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(YgMS input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D Sys Site Time Order Bh Live Floor U V Work Cache Run Good Ty)
as[(Done&Saved&K)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&Cu&G&Tail&Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->YN site(strlit "buffer_read")args ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->
Yad v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y6N h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl
(Y8g h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YgMU u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r ws item kb Cu Mu Iu Bu Span Tail Good)as(St&Cl).
exact(conj(YhZ last y ev rec(f_equal(@Yy _)Frame)St)(YcK last y ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cl)).
Qed.

Theorem Yh7C input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
Yd8 s ->Yad s ev ->
reached QG.entry_call start main sys ->reached main sys YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yet s bs pl rows n bo arr tx log builder msg fence first ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yaq=Some(ValWord(n2w 60)) ->
evaluate(YA,s)=(None,t) ->
YNU start(Yl s)bs pl rows n bo arr tx log builder msg fence first ->
YNU start(Yl t)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Cache kb Key.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(K:FLOOKUP(globals s)Yee=Some(ValWord kb)).
{ pose proof(Yap _ _(proj1(proj2(proj2 evm_startup_checks))) (YA,s) (proj1 Ms)eq_refl _ _ Call)as Eq;cbn[snd]in Eq;rewrite<-Eq;exact Key. }
destruct(Cache kb K)as(ws&item&Work&Record&Input).
exists ws,item;split;[exact Work|split;[exact Record|]].
refine(YcK t(Yl t)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl _).
refine(YgMV main sys s t 60 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
ltac:(cbn;auto 8)At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(YjU s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(Yil s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
pose proof(YcK(Yl s)h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Yji s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
pose proof(Yen s h ev(f_equal(@Yy _)Eq)Buf)as Bh.
assert(Rh:Yd8 h).
{ intros child A;change(Yyf(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YF(Yl s)child);rewrite<-Eq;exact A. }
exact(Yh7B input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Work Ch0 Run Good).
Qed.
End Qbr3.

Module Qne.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qid Qir QcM QbSN Qo3 QlT Qrf QsA Qar QT QoR Qd1 Qah QIe QU QT7 QaJ QaX Qbe Qap Qb4 Qps QbB Qd5 Qa4 QQ Qwb QaL Qcm Qab QaD Qcu Qcg Qaf QJ Qcd Qac Qse Qb5Q Qaa Q8O QN Qaq QG Qad QcL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.


Import SourceSemantics.

Section Cache.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>YNU start(Yl x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).

Lemma Yh7D(a b:state 64 F)ev rec(op:word 8):
mapped a ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 a ev rec ->
YeJ a op ->eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,b) ->C a ->C b.
Proof.
intros M Fr Low Gap St Price Fetch Body Cache kb Key.
assert(K:FLOOKUP(globals a)Yee=Some(ValWord kb)).
{ pose proof(Yap _ _(proj1(proj2(proj2 evm_startup_checks))) (YA,a) (proj1 M)eq_refl _ _ Body)as Eq;cbn[snd]in Eq;rewrite<-Eq;exact Key. }
destruct(Cache kb K)as(ws&item&Work&Record& (h&H&A&Cap&L&R) &KeyAway&BufAway&hp&old&fresh&warm&Layout&Sep).
pose proof Layout as(P&Al&Max&_).
assert(h=hp)by(change(Yo a h)in H;change(Yo a hp)in P;unfold Yo in H,P;rewrite H in P;injection P;auto).
subst h.
destruct(YFu a b ev rec hp op Price Fetch M Fr Low Gap St H Max Body)as(_&Keys&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Hb:Yo b hp)by(unfold Yo;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item;split;[exact Work|split;[exact Record|split]].
- exists hp;split;[exact Hb|split;[exact A|split;[exact Cap|split;[exact L|]]]].
refine(Yis(Yl a)(Yl b)hp hp ws item R(N.le_refl _)_ D B _).
+exact(Yap _ _(proj1 ws_pointer_after_init) (YA,a) (proj1 M)eq_refl _ _ Body).
+intros c len q Seg Fit;apply W.
pose proof(YkU(Yl a)hp ws item L R c len Seg)as(_&_&End).
unfold YB in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(YqN(Yl a)(Yl b)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm Layout Hb Al(conj(N.le_refl _)Max)_ _ D B _).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros q Cell;apply W;exact(Ys0(Yl a)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm Layout q Cell).
Qed.

Definition Yh7E(head:state 64 F)cut(pending:state 64 F ->word 8 ->Prop):Prop:=
(forall a b,reached driver head Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->cut<clock b ->YX0 head a b ->~YewM a ->
~Ya b(strlit "go")(n2w 0) ->C a ->C b) /\
(forall a b(op:word 8),reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,b) ->cut<clock b ->YX0 head a b ->~YeJ a op ->pending a op ->C a ->C b).

Theorem Yh7F head cut:
mapped head ->(cut<clock head ->Yao Yar(Yc4 head)=true ->C head) ->Yh7E head cut(fun _ _=>True) ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->cut<clock x ->
YlU bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)) ->
forall x,QbB.driver_prefix head x ->cut<clock x ->reached driver head Yca x/\(Yao Yar x=true ->C x).
Proof.
intros Mh Seed(Finish&Other)Warm x Past.
induction Past as[|u v Past IH On Iter];intro Bound.
- split;[apply YaxJ|exact(Seed Bound)].
- destruct(YeQ u On)as(w&Guard&NZ&Cl).
pose proof(evaluate_clock _ _ _ _ Iter)as Clock;change(clock v<=clock u-1)in Clock.
assert(Strict:clock v<clock u)by lia.
destruct(IH ltac:(lia))as(At&Live).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
split;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None v Guard NZ Cl Iter(or_introl eq_refl))]|].
intro Again.
assert(Origin:forall a b,Yl a=Yl(dec_clock u) ->Yl b=Yl v ->
clock b=clock v ->YX0 head a b).
{ intros a b A B E;assert(Lt:clock b<clock u)by lia;exists u,v;exact(conj Past(conj On(conj Iter(conj Again(conj A(conj B(conj E Lt))))))). }
specialize(Live On).
destruct(YbMU driver head _ v(YP _ _(proj1 Mh)_ _ Inside)Inside Iter)
as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
+assert(Go:~Ya fin(strlit "go")(n2w 0)).
{ intro Stop;destruct(YeQ _ Again)as(ww&Test&Pos&_).
pose proof(YcJ(dec_clock u)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yar eval]in Test;rewrite Go in Test;injection Test as<-;contradiction Pos;reflexivity. }
change(C fin).
apply(Finish mid fin Site Done End Bound(Origin mid fin Frame eq_refl eq_refl));[|exact Go|unfold YNU;rewrite Frame;exact Live].
intros(Kind&Clean);apply Go.
assert(Epi:forall ep,evaluate(Qd1.epilogue_call,mid)=(None,ep) ->Yl ep=Yl mid).
{ destruct Clean as[Ok|(z&Snap&Count)];intro ep;[exact(YdDw mid ep(YP _ _(proj1 Mh)_ _ Site)Ok)|exact(YdEB mid ep z(YP _ _(proj1 Mh)_ _ Site)Snap Count)]. }
destruct(Yew8 mid fin Done Epi Kind End)as(ep&Same&Exit).
exact(YbMM ep fin Exit).
+set(a:=Ybm(Ya5(dec_clock u))pc)in*.

destruct(YRK a out Body)as(op&Fetch).
change(C out).
destruct(classic(YeJ a op))as[Price|No].
*destruct(YpS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock u)a eq_refl
(Warm u Past On ltac:(exact(N.lt_trans _ _ _ Bound Strict))))as(ev&rec&ca&cb&Fr&Lo&Gap&Stack&_).
exact(Yh7D a out ev rec op(path_mapped _ _ _ _ Mh Site)Fr Lo Gap Stack Price Fetch Body Live).
*exact(Other a out op Site Fetch Body Bound(Origin a out eq_refl eq_refl eq_refl)No Logic.I Live).
Qed.
End Cache.

Theorem Yh7G start head cut bs pl rows n bo arr tx log buf address msg fence first lo:
mapped head ->(cut<clock head ->Yao Yar(Yc4 head)=true ->
YNU start(Yl head)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) ->
YA1 start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
Yh7E start bs pl rows n bo arr tx log buf msg fence first head cut(fun _ _=>True) ->
YgGS start head cut bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Seed Past Steps x y en u P On Run Next Time _ _ _ _.
pose proof(evaluate_clock _ _ _ _ Run)as Lt;change(clock y<=clock x-1)in Lt.
refine(proj2(Yh7F start bs pl rows n bo arr tx log buf msg fence first head cut M Seed Steps _ x P ltac:(lia))On).
intros z Q G T;destruct(Past z Q G T)as(_&_&_&Warm&_);exact Warm.
Qed.


Import QiF Qbqy QbUu Qbqz.

Import Qbr0 Qi4 Qhl Qga QfY Qdg QbM Qav Qb3 Qai Qcz QcO Qan QoC.
Import HostMemory.
Import Qbr2 QbVV QbY QO5 QwN QqH QZ Qke QaF.
Import Qbr3 QbSy BBCopy.

Definition Yh7H(a:state 64 HostMemory.HostMemory)bs tx(v:N) :=
(v=49 \/v=63 \/v=59) \/v=60/\Yd8 a \/v=71/\selfbalance_ready a bs tx.

Definition Yh7I a bs tx msg fence first v:=
Yh7H a bs tx v \/160<=v<=164/\YgIW a bs tx msg fence first.

Definition Yh7J(start:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first head cut:=
Yh7E start bs pl rows n bo arr tx log buf msg fence first head cut(fun a op=>List.In(w2n op)Yfw/\ w2n op<>60/\ ~Yh7I a bs tx msg fence first(w2n op)).

Theorem Yh7K input ctxt s0 k sys head cut bs pl rows n bo arr tx log buf address msg fence first lo ws item lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=cut ->YqX head(cut+1) ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys driver head ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YbU head bs ws item ->Ya9 start ws ->
YA1 start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
Yh7J start bs pl rows n bo arr tx log buf msg fence first head cut ->
YgGS start head cut bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start M Base Sponge U P Le Meter Sys Path TimeSys Cache Work Past Steps.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Path))as Mh.
refine(Yh7G start head cut bs pl rows n bo arr tx log buf address msg fence first lo Mh _ Past _).
2:{
destruct Steps as(Finish&Other);split;[exact Finish|].
intros a b op At Fetch Run Time Origin No _.
pose proof Origin as(pre&next&Prefix&On&_&_&Frame&_&_&Strict).
destruct(Past pre Prefix On ltac:(lia))as(((Full&Own) &_) & (ev&rec&tail&root&stack&X&N&Spill&_&_&Buf&_) &Index&Warm&_).
pose proof(YpS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(dec_clock pre)a Frame Warm)as Live.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Path At))as Site.
destruct(classic(Ykf op))as[Ar|Ar].
- exact(YgLW bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k a b op D M Site Ar Fetch Live Run).
- destruct(classic(w2n op=64))as[B|B].
+unfold w2w in Fetch;rewrite B in Fetch.
exact(Yh76 start bs pl rows n bo arr tx log buf msg fence first a b M Site Fetch Live Run).
+destruct(classic(w2n op=92))as[T|T].
*unfold w2w in Fetch;rewrite T in Fetch.
exact(Yh77 input ctxt s0 k a b bs pl rows n bo arr tx log buf msg fence first D Site Fetch Live Run).
*destruct(classic(Ymr a(w2n op)))as[Mem|Miss].
2:{ destruct(classic(Yh7I a bs tx msg fence first(w2n op)))as[Account|Rest].
2:{ apply(Other a b op At Fetch Run Time Origin No);split.
2:{ split;[|exact Rest]. intro Copy;apply Rest;left;right;left.
exact(conj Copy(proj1(YqA pre a(Meter pre Prefix On ltac:(lia))Frame))). }
destruct(YgFi a _ Miss(YgCu a op Ar B T No))as[Writer|(_&Bad)];[exact Writer|].
exfalso;exact(proj2(proj2(YqA pre a(Meter pre Prefix On ltac:(lia))Frame))_ Bad). }
pose proof(proj1 X)as(Ev&Cur&_).
assert(Cs:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Yji pre a pre root stack ev rec tail l bs tx msg fence first N Frame
(conj Xs(conj(Own ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
pose proof(proj1(proj1 Xa))as(E&R&_).
destruct Account as[Account|(Range&Logs)].
2:{ pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Path)(Yck head pre Prefix))as Visit.
pose proof(Ymq start pre Yca lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(A:Y8 a)by(change(Y8(Yl a));rewrite Frame;exact Arena).
assert(F:Yad a ev)by(change(Yad(Yl a)ev);rewrite Frame;exact Buf).
pose proof(proj1(YqA pre a(Meter pre Prefix On ltac:(lia))Frame))as Span.
exact(YgIY start a b root stack ev rec tail l(w2n op)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
M Site Range Fetch N Xa F A Span Logs Run). }
destruct Live as(child&r&aa&ak&Fr&Lo&Gap& (E' &R' &_) &L).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(lia))as Order.
pose proof(YKG(dec_clock pre)a _ _ _ _ _ _ _ _ _ _ _ _ Frame Index)as Ix.
unfold w2w in Fetch;destruct Account as[Kind|[(Code&Span)|(Code&Ready)]].
{ exact(Yh7A input ctxt s0 k sys a b(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak
D Kind Sys(Yn _ _ _ _ _ _ Path At)U P TimeSys Sponge Order N
Lo(conj Xa(conj Ca(fun addr _=>eq_refl)))Ix L Fetch Run). }
{ rewrite Code in Fetch.
assert(Buffer:Yad a ev)by(change(Yad(Yl a)ev);rewrite Frame;exact Buf).
exact(Yh7C input ctxt s0 k sys a b lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak
D Span Buffer Sys(Yn _ _ _ _ _ _ Path At)U P TimeSys Sponge Order N
Lo(conj Xa(conj Ca(fun addr _=>eq_refl)))Ix L Fetch Run). }
rewrite Code in Fetch;destruct(Ready ev E)as(cm&target&Lim&Msg&Tgt&TK).
exact(YgMW input ctxt s0 k sys a b lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first cm target aa ak
D Sys(Yn _ _ _ _ _ _ Path At)U P TimeSys Sponge Order N Lim Msg Tgt
ltac:(intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])
Lo(conj Xa(conj Ca(fun addr _=>eq_refl)))Ix L Fetch Run). }
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Path)(Yck head pre Prefix))as Visit.
pose proof(Ymq start pre Yca lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Fr:Yl a=Yl pre)by exact Frame.
assert(A:Y8 a)by(change(Y8(Yl a));now rewrite Fr).
assert(E:Yay a ev rec)by(change(Yay(Yl a)ev rec);now rewrite Fr).
assert(F:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Fr).
unfold w2w in Fetch.
exact(Yh78 input ctxt s0 k a b(w2n op)ev rec bs pl rows n bo arr tx log buf msg fence first
D Site Mem Sponge(YRP start a M Base Site) (path_mapped _ _ _ _ M Site)A E F Fetch Live Run).
}
intros Bound On.
destruct(Past(Yc4 head) (prefix_entry head)On Bound)as(_&_&_&Warm&_).
destruct(YpS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(dec_clock(Yc4 head))head eq_refl Warm)as(ev&rec&ca&cb&_&_&_&_&L).
exact(YgFt input ctxt s0 k sys driver head bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item
D Sys Path Cache Work(proj1 L)).
Qed.
End Qne.

Module Qbr4.
Import QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj Qn2 Qtt QjL Qnp QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaL QJ Qbe QaX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX.
Import Parameters.
Import SourceSemantics.
Import Qbm QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qbe Qnt QbM Qav Qcz Qai QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB.
Import Qng QpA BBCopy Qad Qme Qrn Qbj.
Import QoC Qpz Qan QrK Qi4 Qga QiF QfY Qba Qqj Qfv Qse Qcu Qok Qdg QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju.
Import ListNotations.
Import Qhl Qne QcL Qcd.
Definition Yh7L:list N:=YgGB.
Lemma Yh7M v:List.In v Yfw ->v<>49 ->v<>59 ->v<>60 ->v<>63 ->List.In v Yh7L.
Proof.
intros W A B C D.
assert(T:forallb(fun x=>existsb(N.eqb x)(49::59::60::63::Yh7L))Yfw=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)T v W)as In;apply existsb_exists in In as(u&U&E).
apply N.eqb_eq in E;subst u;destruct U as[<-|[<-|[<-|[<-|U]]]];congruence||assumption.
Qed.

Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@YlU HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix:= (fun x:state 64 HostMemory.HostMemory=>Yet x bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation RH:= (YtB(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first).
Definition Yh7N(head:state 64 HostMemory.HostMemory)lower:Prop:=
(forall a b,reached driver head Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->clock b=lower ->YX0 head a b ->~YewM a ->
~Ya b(strlit "go")(n2w 0) ->RH a ->RH b) /\
(forall a b(op:word 8),reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,b) ->clock b=lower ->YX0 head a b ->RH a ->~Ymr a(w2n op) ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->w2n op<>60 ->(w2n op=71 ->~selfbalance_ready a bs tx) ->
(160<=w2n op<=164 ->~log_ready a bs tx msg fence first) ->
(~Ykf op ->w2n op<>64 ->w2n op<>92 ->~YdgW a op ->~YeJ a op ->List.In(w2n op)Yh7L ->
(forall ev,YF a ev ->Ybi a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\
(Ix b ->~Ykf op ->w2n op<>64 ->w2n op<>92 ->~Yf85 a op ->~YeJ a op ->List.In(w2n op)Yh7L ->W b)).



End Residual.
Section JointSteps.
Variables start head:state 64 HostMemory.HostMemory.
Variables bs pl rows n bo arr tx log buf address msg fence first:word 64.
Variable lo:N.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Earlier:=(YA1 start head bs pl rows n bo arr tx log buf address msg fence first lo).

Definition Yh7O {F}(s t:state 64 F)j bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
~YbS s t j/\exists pc(b:word 8),
eval s(Yba(strlit "ev")0)=Some pc/\
let en:=Ybm(Ya5 s)pc in
eval en Yaq=Some(ValWord(w2w b)) /\160<=w2n b<=164/\(YgEe en \/YgEt en bs pl rows n bo arr tx log buf address msg fence first lo).

Definition Yh7P(start head:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
let Head:=YfA start bs pl rows n bo arr tx log buf address msg fence first lo in
(forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->evaluate(YV,dec_clock x)=(None,y) ->
Yao Yar y=true ->clock y=lower ->YlJ x ->Head(dec_clock x) ->YbR start x ->
source_work YI YV(dec_clock x)=Some j ->YgFw(dec_clock x)y j ->~Yh7O(dec_clock x)y j bs pl rows n bo arr tx log buf address msg fence first lo ->
~Yh71(dec_clock x)y j bs tx ->Head y/\YbR start y).


 
Lemma Yh7Q cut a b:
Earlier cut ->YX0 head a b ->cut<clock b ->
YtB bs pl rows n bo arr tx log builder msg fence first b.
Proof.
intros Past(pre&next&Prefix&On&Run&Active&_&Frame&Eq&_)Strict.
destruct(Past next(QbB.prefix_next head pre next Prefix On Run)Active ltac:(lia))
as(_&_&Ix&Warm&_).
exact(Y3C bs pl rows n bo arr tx log builder msg fence first(dec_clock next)b Frame(conj Ix Warm)).
Qed.

Definition Yh7R(start head:state 64 HostMemory.HostMemory)cut bs tx:Prop:=
forall x y,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
clock y=cut+1 ->YbR start x ->Y8 x ->
forall base credit,YCE x base credit ->credit<=30000002 ->
forall j,source_work YI YV(dec_clock x)=Some j ->
YgGQ(dec_clock x)y j bs tx ->YBs y base/\YEx x y credit.

 
Definition Yh7S(start head:state 64 HostMemory.HostMemory)cut bs pl rows n bo arr tx log buf msg fence first:=
forall x y en u,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
clock y=cut+1 ->reached YV(dec_clock x)YA en ->
eval en Yaq=Some(ValWord(n2w 84)) ->
evaluate(YA,en)=(None,u) ->clock y<=clock u ->
YNU start(Yl x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.

Definition Yh7T lower:Prop:=
forall cut,lower<=cut ->Earlier cut ->
(YqX head(cut+1) ->
(Yh7S start head cut bs pl rows n bo arr tx log buf msg fence first \/
Yh7J start bs pl rows n bo arr tx log buf msg fence first head cut) /\
Yh7R start head cut bs tx) /\
(YqX head cut ->Yh7P start head cut bs pl rows n bo arr tx log buf address msg fence first lo/\
Yh7N bs pl rows n bo arr tx log builder msg fence first head cut).

Definition Yh7U lower:Prop:=
YgFk start head bs pl rows n bo arr tx log buf address msg fence first lo lower \/Yh7T lower.

Theorem Yh7V lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped start ->base_addr start=n2w sourceBase ->
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(exists n,Yze 1 head=Some n/\n<=30000002) ->
(forall ev,YF head ev ->Ydy head ev) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n tx ->w2n bs+80<=w2n log ->
w2n(YE bs)+64<=w2n log ->w2n YG<=w2n bs ->
(exists ws item,YbU head bs ws item/\Ya9 start ws) ->
Yh7T lower ->forall cut,lower<=cut ->Earlier cut ->YqX head cut.
Proof.
intros Decl Equal M B0 main Sys Path TimeSys U P Meter Aligned Journal After Before KeyGap Sponge(ws&item&Init&Workspaces)Steps.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
pose(CacheAt:=fun c=>YgGS start head c bs pl rows n bo arr tx log buf msg fence first).
assert(MeterAt:forall cut,lower<=cut ->Earlier cut ->meter_steps head(cut+1) ->CacheAt(cut+1) ->
meter_steps head cut/\CacheAt cut).
{ intros cut Le EarlierAt Advances Older.
assert(Prev:YqX head(cut+1))by exact(YgCz head(cut+1) (YgCx head Meter Aligned)Advances).
destruct(proj1(Steps cut Le EarlierAt)Prev)as(Cases&Pending).
assert(Next:YgGR start head cut bs tx).
{ intros x y Prefix On Run Active Time Bank Arena base credit Live Cap j Work Kind.
destruct(N.eq_dec(clock y)(cut+1))as[Eq|Gt].
- exact(Pending x y Prefix On Run Active Eq Bank Arena base credit Live Cap j Work Kind).
- destruct(Advances x y Prefix On Run Active ltac:(lia)base credit Live Cap)as(remaining& (Gas&Align) &Bound).
split;[exact Align|intros e _ _ _ _;exists remaining;auto]. }
assert(Cache:YgGS start head cut bs pl rows n bo arr tx log buf msg fence first).
{ destruct Cases as[Done|Rest].
- intros x y en u Prefix On Run Active Time.
destruct(N.eq_dec(clock y)(cut+1))as[Eq|Gt].
+exact(Done x y en u Prefix On Run Active Eq).
+exact(Older x y en u Prefix On Run Active ltac:(lia)).
- rewrite Equal in B0,M,Root,Sys,Rest,U,P,EarlierAt,Workspaces|- *.
exact(Yh7K input ctxt s0 k sys head cut bs pl rows n bo arr tx log buf address msg fence first lo ws item lower
Decl M B0 Sponge U P Le Prev Sys Path TimeSys Init Workspaces EarlierAt Rest). }
split;[|exact Cache].
assert(StepAt:YgD1 start head cut).
{ assert(Block:forall x,QbB.driver_prefix head x ->Yao Yar x=true ->cut<clock x ->YgDA x).
{ intros x Pr On Time;destruct(EarlierAt x Pr On Time)as((_&Owned&_) &_).
exact(YgDh x bs tx msg fence first Owned). }
rewrite Equal in B0,M,Root,Sys,Cache,Next,U,P,EarlierAt,Workspaces|- *.
exact(YgFz input ctxt s0 k head cut Decl M Root Block
(YgG3 input ctxt s0 k head lower cut bs pl rows n bo arr tx log buf address msg fence first lo
Decl M Root Sponge U P Le EarlierAt
(YgGD input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo
Decl M Sys Path TimeSys Sponge U P Le EarlierAt
(YgGH(set_clock k s0)head cut bs pl rows n bo arr tx log buf address msg fence first lo M Root EarlierAt
(YgGO input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo
Decl M B0 Sys Path TimeSys U P Journal After EarlierAt
(YgGT input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo
Decl M B0 Sys Path TimeSys U P EarlierAt Cache Next)))))). }
pose proof(YgD2 start head lower cut M B0 Root U P Le
(fun x Pr On Time=>proj1(proj2(EarlierAt x Pr On Time)))StepAt)as Transition.
exact Transition. }
intros cut Le EarlierAt.
assert(Go:forall d c,clock head<=c+d ->cut<=c ->meter_steps head c/\CacheAt c).
{ induction d as[|d IH]using N.peano_ind;intros c Span High.
- split.
+intros x y Prefix On Run Active Time.
pose proof(YaE _ _ _ _(Yck head y
(QbB.prefix_next head x y Prefix On Run)));lia.
+intros x y en u Prefix On Run Active Time.
pose proof(YaE _ _ _ _(Yck head y
(QbB.prefix_next head x y Prefix On Run)));lia.
- destruct(IH(c+1)ltac:(lia)ltac:(lia))as(Adv&Cache).
refine(MeterAt c ltac:(lia)_ Adv Cache).
intros x Prefix On Time;exact(EarlierAt x Prefix On ltac:(lia)). }
exact(YgCz head cut(YgCx head Meter Aligned)
(proj1(Go(clock head)cut ltac:(lia) (N.le_refl _)))).
Qed.

Theorem Yh7W lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped start ->base_addr start=n2w sourceBase ->
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(exists n,Yze 1 head=Some n/\n<=30000002) ->
(forall ev,YF head ev ->Ydy head ev) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n tx ->w2n bs+80<=w2n log ->
w2n(YE bs)+64<=w2n log ->w2n YG<=w2n bs ->
(exists ws item,YbU head bs ws item/\Ya9 start ws) ->
Yh7U lower ->YgFk start head bs pl rows n bo arr tx log buf address msg fence first lo lower.
Proof.
intros Decl Equal M B0 main Sys Path TimeSys U P Meter Aligned Journal After Before KeyGap Sponge Seed[Direct|Steps];[exact Direct|].
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
intros cut Le EarlierAt.
pose proof(Yh7V lower input ctxt s0 k sys Decl Equal M B0 Sys Path TimeSys U P
Meter Aligned Journal After Before KeyGap Sponge Seed Steps cut Le EarlierAt)as Past.
destruct(proj2(Steps cut Le EarlierAt)Past)as(Packet&Finish&Dispatch).
split;[|split].
2:{ intros a b At Done Run Time Origin Other Go Live.
destruct(N.eq_dec(clock b)cut)as[Eq|Gt].
- exact(Finish a b At Done Run Eq Origin Other Go Live).
- exact(Yh7Q cut a b EarlierAt Origin ltac:(lia)). }
- intros x y j Prefix On Eval Active Time Head Bank Work Pending.
destruct(N.eq_dec(clock y)cut)as[Eq|Gt].
2:{ destruct(EarlierAt y(QbB.prefix_next head x y Prefix On Eval)Active ltac:(lia))
as(Sep&Buf&_);exact(conj Sep Buf). }
destruct(YeQ x On)as(w&G&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Eval)as T;change(clock y<=clock x-1)in T.
pose proof(Past x Prefix On ltac:(lia))as Bound.
destruct(classical_dec(Yh7O(dec_clock x)y j bs pl rows n bo arr tx log buf address msg fence first lo))as[(NC&pc&b&Pc&Fetch&Range&Scratch)|Other].
{ rewrite Equal in U,P,Root,Head,Bank|- *.
destruct Scratch as[Scratch|Prepared].
2:{ exact(YgEu input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo
Decl U P Root Prefix On Eval ltac:(lia)Head Bank Work NC Pc Fetch Range After Bound Prepared). }
exact(Yh75 input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo
Decl U P Root Prefix On Eval ltac:(lia)Head Bank Work NC Pc Fetch Before After Range Bound Scratch). }
destruct(classical_dec(Yh71(dec_clock x)y j bs tx))as[Account|Rest].
{ pose proof(proj2(proj2(EarlierAt x Prefix On ltac:(lia))))as Joint.
rewrite Equal in U,P,Sys,Head,Bank|- *.
exact(Yh72 input ctxt s0 k lower sys head x y j bs pl rows n bo arr tx log buf address msg fence first lo
Decl U P Sys Path TimeSys Sponge Before After KeyGap Prefix On Eval ltac:(lia)Head Bank Work Joint Bound Account). }
refine(Packet x y j Prefix On Eval Active Eq Bound Head Bank Work _ Other Rest).
destruct Pending as[Cleanup|(No&pc&b&Pc&Fetch&NE&NS&Kind)];[now left|].
right;split;[exact No|];exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact NE|split;[exact NS|]]]].
destruct Kind as[Hit|(_&Bad)];[exact Hit|].
exfalso;exact(proj2(proj2(YqA x(dec_clock x)Bound eq_refl))_ Bad).
- intros a b op At Fetch Run Time Origin Live No A D B C Self.
destruct(N.eq_dec(clock b)cut)as[Eq|Gt].
2:{ destruct(Yh7Q cut a b EarlierAt Origin ltac:(lia))as(Ix&Warm).
split;intros;assumption. }
pose proof Origin as(pre&next&Prefix&On&_&_&Frame&_&_&Strict).
destruct(YqA pre a(Past pre Prefix On ltac:(lia))Frame)as(Copy&_&Safe).
assert(Not60:w2n op<>60)by(intro H;exact(C H Copy)).
assert(Classify:YgFh a(w2n op) ->List.In(w2n op)Yh7L).
{ intros[W|(_&Bad)];[exact(Yh7M _ W A B Not60 D)|exfalso;exact(Safe _ Bad)]. }
destruct(classical_dec(160<=w2n op<=164/\log_ready a bs tx msg fence first))as[(Range&Ready)|Other].
{ destruct(YgEm start head lower cut bs pl rows n bo arr tx log buf address msg fence first lo a b op
M B0 U P Root Le EarlierAt Past At Fetch Run Time Origin Live Range Ready)as(I&W).
split;intros;assumption. }
destruct(Dispatch a b op At Fetch Run Eq Origin Live No A D B Not60 Self
(fun Range Ready=>Other(conj Range Ready)))as(I&W).
split;[intros Ar H J K L R;exact(I Ar H J K L(Classify R))|
intros Ix Ar H J K L R;exact(W Ix Ar H J K L(Classify R))].
Qed.
End JointSteps.
End Qbr4.

Module Qbr5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qbr4 Qx2 QGb Qrf QhF QcM Qjg QbNA Qar QT7 QbB Qbe Qa4 QcO QaL QJ QU QY.
Open Scope N_scope.
Import SourceSemantics Parameters.
Import QN QQ Qac Qcm.
Local Opaque evaluate Yi guestAst.

Lemma layout_head_cache(start x:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb:
FLOOKUP(globals x)Yee=Some(ValWord kb) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YNU start(Yl x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros Key(ws&item&L&Work&_&Placed&_&Prefix&Gap&_)k K.
change(FLOOKUP(globals x)Yee=Some(ValWord k))in K;rewrite Key in K;injection K as<-.
exists ws,item;split;[exact Work|split].
2:{ exact(YcK x(Yl x)ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first eq_refl Prefix). }
intros b len[(-> & ->)|Seg].
- destruct Placed as(beg&last&Min&tab&bound&kinds&live&child&Slot&End&_).
pose proof(proj1 Prefix)as(hp&_&_&_&_&_& (_&Ptr) &_&Below&_).
unfold Yj in Ptr;rewrite Slot in Ptr;injection Ptr as ->;left;lia.
- destruct(Gap bs 80 b len(or_introl(conj eq_refl eq_refl))Seg);[now right|now left].
Qed.
End Qbr5.

Module Qbr6.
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
Import QY QT Qah QU QRn QeZ QF9 Qce QaJ QbF Qap QaF QaU QQ Qbm QaE Qbn Qcg QJ Qac Qiu QN QGL QbEt Qat Qba Qgn Qc0 Qgy.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

 
Lemma Yh7X {F}(x z:state 64 F)ev rec err rv:
mapped x ->YH ev ->w2n rec+104<=w2n ev ->YF x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Ybh x ->
Ya x(strlit "err")err ->evaluate(Yh guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->
spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap Ev Cur(empty&Empty)Arg Body.
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(Ycf _ _ _ M Fr);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yj x ev 64)as[reg]eqn:R;destruct(Yj x ev 192)as[spill]eqn:S;destruct(Yj x ev 184)as[spent]eqn:P.
pose proof(YeI x ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(YeI x ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,Ybi;rewrite R,S.
exact(Yaxv x z ev rec empty err reg spill spent rv(proj1 M)Ev Cur Empty Gap Room Arg Left Debt P
(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.

Lemma Yh7Y {F} (op:N) (Kind:List.In op Yfax)main(start a out:state 64 F)ev rec:
Ya3 a ev rec ->reached main start YA a ->
eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->
YH ev ->w2n rec+104<=w2n ev ->

let Q:=fun y:state 64 F=>spendable y ev<=spendable a ev/\YF y ev/\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybh y in
(forall h y r,reached main start(Yh(YuA op))h ->
Yl h=Yl a ->evaluate(Yh(YuA op),h)=(r,y) ->Yaf r ->
spendable y ev<=spendable a ev) ->
evaluate(YA,a)=(None,out) ->YF out ev/\FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec) /\spendable out ev<=spendable a ev.
Proof.
intros Live Site Fetch M Fe Gap Q Body Call.
set(en:=Ya0 a(n2w op)).
pose proof(YiO main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[unfold spendable,Ybi,Yj;now rewrite(f_equal(@memory 64 _)SF:memory y=memory x)|].
unfold YF,Ybh in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(YuA op))h ->
Yl h=Yl a ->evaluate(Yh(YuA op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals a)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code a);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow(Yh(YuA op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yap _ _ Table(Yh(YuA op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(Yzw main start en z op _ _ ret(YTN op Kind) (YTM op Kind)(proj1 M)Hop Dispatch Run)
as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(Yzv main start en z op _ _ exn(YTN op Kind) (YTM op Kind)(proj1 M)Hop Dispatch Run)
as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaN YI YA a)as(k&W).
destruct(Yhj a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(Wz&Ez&Cz&_);exact(conj Ez(conj Cz Wz)).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YnI entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys&Words).
split;[unfold YF;rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Ez|].
split;[rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Cz|].
change(spendable(Yl out)ev<=spendable a ev);rewrite End.
exact(N.le_trans _ _ _(Yh7X entry u ev rec err v Mz Fe Gap Ez Cz Bz Arg Exec)Qz).
Qed.
End Qbr6.

Module Qbr7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import QbRl Qnp Qga QY QgA Qh7 Qff QcZ QZ Qap QbY QaF QbP Qqi QN Qjv Qba Qgn Qi8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import ListNotations.

 
Theorem launch_credit {F}(s t:state 64 F)ev rec tail origin stack base n child fresh kind msg:
nested_frames origin stack((ev,rec)::tail) ->YaK s ev rec tail ->
YF t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) ->
YH child ->w2n fresh+104<=w2n child ->w2n child+280<=w2n rec ->
kind<>n2w 0 ->YiQ t fresh ev rec kind msg ->
Ydy t ev ->Ydy t child ->
Yeb s t ev rec ->Yhd s ev rec=1 ->
spendable t ev+spendable t child+2<=spendable s ev ->
YCE s base n ->YBs t base/\exists next,Yft t next/\next<=n.
Proof.
intros Nest(Es&Rs&Spill)Et Rt Frame Room Below NZ Link Parent Child Obs On Drop
(Input&e&r&A&C&Al&Ch&Kind).
unfold YF in A;change(FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))in Es.
rewrite Es in A;injection A as<-;rewrite Rs in C;injection C as<-.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
split.
- destruct(YgDE s t base ev rec Gap Ch Kind Obs)as(Old&Root).
exists child,fresh;refine(conj Et(conj Rt(conj Child(conj _ Root)))).
refine(al_link t base fresh child ev rec Room Frame Below Gap Fr _(proj1(proj2 Link))Parent Old).
unfold Yj;rewrite(proj1 WORD_ADD_0);exact(proj1 Link).
- assert(High:YVG tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _=>
destruct(YaM _ _ _ Old)as(G&_);exact(YbTx parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(Same:Ygz t tail=Ygz s tail).
{ apply(Y6o s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yq in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Ypy s t ev rec _ _ Spill(proj1(YpO _ _ _ _ _ Nest))Obs)as End.
assert(N:n=Ygz s((ev,rec)::tail)).
{ apply(YJr s);[exact Input|exists ev,rec,((ev,rec)::tail);auto 8]. }
assert(New:spill_chain t child fresh((child,fresh)::(ev,rec)::tail)).
{ exact(spill_child t child fresh ev rec kind msg _ NZ Link End). }
exists(Ygz t((child,fresh)::(ev,rec)::tail));split.
+exists child,fresh,((child,fresh)::(ev,rec)::tail);auto 8.
+rewrite N.
change(spendable t child+1+Yhd t child fresh+
(spendable t ev+1+Yhd t ev rec+Ygz t tail)<=
spendable s ev+1+Yhd s ev rec+Ygz s tail).
assert(Bit:forall f q,Yhd t f q<=1)by(intros;unfold Yhd;destruct(_&&_)%bool;lia).
pose proof(Bit ev rec)as B;specialize(Bit child fresh);lia.
Qed.
End Qbr7.

Module Qbr8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRl Qnp Qbr7 Qga QbRt Qdg QgA Qb3 Qff QcZ QaJ Qc4 QaX Qbe Qap Qb4 Qak QbY QaF QbM Qa4 QQ QbT QbP Qcm Qbm Qab QaE QnH QJ Qac QUl QN QG Qat Qgn Qav.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque Yzz.

Import SourceSemantics.
Import ListNotations.

Definition Yl5 {F}(s t:state 64 F)ev rec:Prop:=
Yeb s t ev rec/\Ydy t ev/\
((YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev) \/
exists child fresh kind msg,
YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) /\
YH child/\w2n fresh+104<=w2n child/\w2n child+280<=w2n rec/\
kind<>n2w 0/\YiQ t fresh ev rec kind msg/\Ydy t child/\
spendable t ev+spendable t child+2<=spendable s ev).

Lemma Yh7Z {F}(start s t:state 64 F)base credit j pc(b:word 8):
mapped start ->reached QG.entry_call start Yca s ->
Yao Yar s=true ->evaluate(YV,dec_clock s)=(None,t) ->
YbR start s ->Y8 s ->YCE s base credit ->credit<=30000002 ->
source_work YI YV(dec_clock s)=Some j ->~YbS(dec_clock s)t j ->
eval(dec_clock s)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock s))pc)Yaq=Some(ValWord(w2w b)) ->
(forall en u root stack ev rec tail,
reached QG.entry_call start YA en ->reached YV(dec_clock s)YA en ->Yad s ev ->Yl en=Yl s ->
clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->YaK s ev rec tail ->
Yay s ev rec ->Ydy s ev ->
eval en Yaq=Some(ValWord(w2w b)) ->evaluate(YA,en)=(None,u) ->
Yl5 en u ev rec) ->YBs t base/\YEx s t credit.
Proof.
intros M At On Run(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_)Arena Meter Limit Work NC Pc Fetch Rule.
destruct(YeQ s On)as(w&G&Pos&Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YV(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(YlR _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct(YnJ(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:Ydy s ev).
{ destruct Meter as(_&e&r&A&_&L&_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
set(en:=Ybm(Ya5(dec_clock s))pc)in*.
pose proof(YlR _ _(dec_clock s)t j pc(proj1 Ms)(reached_root _ _)Run Work NC Pc)as LocalSite.
pose proof(Ya6 _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
assert(Result:Yl5 s t ev rec).
{ change(Yl5 en(Yl t)ev rec);rewrite End.
exact(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest(conj E(conj R Spill))Live Aligned Fetch Call). }
destruct(YHZ(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
destruct Result as(Obs&Len& [(Et&Rt&Pay)|(child&fresh&kind&msg&Et&Rt&FrC&Room&Below&NZ&Link&LenC&Pay)]).
- split.
+exact(YgDF s t base credit ev rec Meter E R Gap Obs Et Rt(or_intror Len)).
+intros _ _ _ _ _;exact(YgDq s t ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)Pay(proj1 Meter)).
- destruct(launch_credit s t ev rec tail root stack base credit child fresh kind msg Nest(conj E(conj R Spill))Et Rt FrC Room Below NZ Link Len LenC Obs(Ready ev rec E R)Pay Meter)as(Align&Next).
split;[exact Align|intros _ _ _ _ _;exact Next].
Qed.
End Qbr8.

Module Qbr9.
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
Import QXd Qbr6 Qbr8 QT QU Qd9 QeZ QgA Qqx Qff QaJ QZ QbF Qap QaF Qf5 QQ Qbm QaE QJ Qac Qa9S Qiu QN QGL Qat Qgn Qgy.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Lemma Y8P op:List.In op[240;241;242;244;245;250] ->
exists n,Ygc(n2w op)dispatcher=Some(n,Some(handler_leaf(YYy op))).
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];eexists;reflexivity. Qed.

Definition Yra {F}(a z:state 64 F)ev rec:Prop:=
YF z ev/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
Ybh z/\Yeb a z ev rec/\Ydy z ev/\spendable z ev<=spendable a ev.

Theorem Yh7a {F} op main(start a out:state 64 F)ev rec:
List.In op[240;241;242;244;245;250] ->
reached main start YA a ->
eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->
YH ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached main start(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(Some(panSem.Return r),y) ->
Yl5 a y ev rec) ->
(forall h y exn,reached main start(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->
Yra a y ev rec) ->
evaluate(YA,a)=(None,out) ->Yl5 a out ev rec.
Proof.
intros Kind Site Fetch M Fe Gap Success Failed Call.
set(en:=Ya0 a(n2w op)).
pose proof(YiO main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:YbMV op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YbNM op Valid))as Fn.
destruct(YaN YI YA a)as(k&W).
destruct(Yhj a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Yzw main start en z op _ _ rv(Y8P op Kind)Fn(proj1 M)Hop Dispatch Run)
as(x&y&val&Visit&Eq&Eval&Fin).
change(Yl5 a(Yl z)ev rec);rewrite Fin;exact(Success x y val Visit Eq Eval).
- destruct(Yzv main start en z op _ _ exn(Y8P op Kind)Fn(proj1 M)Hop Dispatch Run)
as(x&y&Visit&Eq&Eval&Fin).
assert(Bad:Yra a z ev rec)by(change(Yra a(Yl z)ev rec);rewrite Fin;exact(Failed x y exn Visit Eq Eval)).
destruct Bad as(Ez&Cz&Bz&Obs&Len&Pay).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YnI entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys&Words).
change(Yl5 a(Yl out)ev rec);rewrite End.
pose proof(proj1(proj2 Fe))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split.
+intros p Hit;rewrite<- (Obs p Hit);apply Words;split;[|exact(proj2 Hit)].
intros i I;apply YTL;[exact(Y9V ev rec p Gap(proj1 Hit))|lia|cbn[List.In]in I;lia].
+split.
*refine(YrQ z u ev Len _);apply Words.
split;[intros i I E;cbn[List.In]in I|intro E];apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia.
*left;change(YF u ev/\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\spendable u ev<=spendable a ev).
unfold YF;rewrite !Keys by(cbn;auto).
exact(conj Ez(conj Cz(N.le_trans _ _ _(Yh7X entry u ev rec err v Mz Fe Gap Ez Cz Bz Arg Exec)Pay))).
Qed.
End Qbr9.

Module QbrA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnp Qbr9 Qbr8 Qga Qdg QT Qb3 Qff QaJ Qc4 QaX Qbe Qb4 Qak QbY Qf5 QbM Qa4 QQ QbT QbP Qbm Qab QaE QJ Qac QN QG Qat Qav.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque Yzz.

Import SourceSemantics.
Import ListNotations.

Theorem Yh7b {F}(start s t:state 64 F)base credit j pc(b:word 8):
mapped start ->reached QG.entry_call start Yca s ->
Yao Yar s=true ->evaluate(YV,dec_clock s)=(None,t) ->
YbR start s ->Y8 s ->YCE s base credit ->credit<=30000002 ->
source_work YI YV(dec_clock s)=Some j ->~YbS(dec_clock s)t j ->
eval(dec_clock s)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock s))pc)Yaq=Some(ValWord(w2w b)) ->
List.In(w2n b)[240;241;242;244;245;250] ->
(forall en u root stack ev rec tail,
reached QG.entry_call start YA en ->reached YV(dec_clock s)YA en ->Yad s ev ->Yl en=Yl s ->
clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->YaK s ev rec tail ->
Yay s ev rec ->Ydy s ev ->
eval en Yaq=Some(ValWord(w2w b)) ->evaluate(YA,en)=(None,u) ->
forall h y r,reached YA en(Yh(Yaz(w2n b)))h ->
Yl h=Yl en ->evaluate(Yh(Yaz(w2n b)),h)=(r,y) ->
clock t<=clock y ->
match r with
|Some(panSem.Return _) =>Yl5 en y ev rec
|Some(Exception tag _) =>tag=strlit "EvmErr" ->Yra en y ev rec
|_=>True
end) ->YBs t base/\YEx s t credit.
Proof.
intros M At On Run Bank Arena Meter Limit Work NC Pc Fetch Kind Rule.
refine(Yh7Z start s t base credit j pc b M At On Run Bank Arena Meter Limit Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Site Buf Frame Time Nest Current Live Len Fe Call.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
specialize(Rule en u root stack ev rec tail Caller Site Buf Frame Time Nest Current Live Len Fe Call).
refine(Yh7a(w2n b)YA en en u ev rec Kind(reached_root _ _)
Fe(path_mapped _ _ _ _ M Caller)Fr Gap _ _ Call).
- intros h y r Reach Eq Eval.
exact(Rule h y _ Reach Eq Eval(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Reach Call Eval))).
- intros h y exn Reach Eq Eval.
exact(Rule h y _ Reach Eq Eval(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Reach Call Eval))eq_refl).
Qed.
End QbrA.

Module QbrB.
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
Import Qxf QMa QDf Qar QU Qnk Qff Qyr QbT Qbm Qjl Q0R QbEq QkP QbVy Qhh QHK QbgJ Qm5 Qbfa QbgK QY QT Qke Qan QrP QZ Qaj Qn5 QaC QgL QaU QqH QdH QdX QQ Qvw Qa8 QbP Qfv Qab Qai QJ QaV Qcd Qaa QN QkE QG QEo Qee Qae Qac.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.

Theorem Yh7c input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first cm target aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_selfbalance)h ->
lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->
YbY h tx ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
rj_inv h ev rec tail l bs tx msg fence first h ->
Yed h ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(YcL bs target \/Ycb h bs tx msg fence first target) ->
evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ydy h ev ->rj_inv h ev rec tail l bs tx msg fence first t/\YhB h t ev rec.
Proof.
intros D start main Sys AtH Time Order Fields Linked N Lim Ptr Target Live IS Sponge U P TK Run Good Low Al.
pose proof(Yn _ _ _ _ _ _ Sys AtH)as Root.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Live0:Yh4 h ev rec)by exact(conj(proj1(proj1 Live))Al).
pose proof Run as Run0.
rewrite balance_shape in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ytq,h))as[[o|]mid]eqn:Fee in Run.
{ injection Run as<- <-;split;[apply(Ytc h mid h root stack ev rec tail l bs tx msg fence first Ytq 2 _ eq_refl Ms N Live Fee)|apply(YC9 Ytq h mid ev rec 2 _ selfbalance_fee_checked Ms Fr Gap Live0 Fee)];destruct o;exact Good||contradiction. }
pose proof(Ytc h mid h root stack ev rec tail l bs tx msg fence first Ytq 2 _ eq_refl Ms N Live Fee Logic.I)as Lmid.
pose proof(YC9 Ytq h mid ev rec 2 _ selfbalance_fee_checked Ms Fr Gap Live0 Fee Logic.I)as Credit.
pose proof(YqG Ytq h mid ev rec 2 None bs pl rows n bo arr tx log builder msg fence first eq_refl Ms Fr IS Fee Logic.I)as ISm.
assert(Mm:=YQ _ _ _ _ Fee Ms).
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
pose proof(proj1(proj1(proj1(proj1 Lmid))))as Em.
assert(PtrM:Yj mid ev 112=Word cm).
{ unfold Yj;rewrite(Y8X h mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yj mid cm 32=Word target).
{ unfold Yj;rewrite(Y8X h mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Lim as[Lim|Lim];[|rewrite(Yq ev j)in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n cm+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YHy]balance_tail)in*.
assert(At:reached(Yh guestFn_op_selfbalance)h q mid)by(rewrite balance_shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YHy])as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
pose proof(Yfau mid ev cm target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(panSem.code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY|+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YHy](Yh guestFn_get_account)(FEMPTY|+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached(Yh guestFn_op_selfbalance)h(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(_&&_)%bool in Run;[|injection Run as<- <-;contradiction].
pose proof(YjU mid en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl ISm)as ISe.
pose proof(Yji mid en h root stack ev rec tail l bs tx msg fence first N eq_refl Lmid)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Ka:Ya en(strlit "addr")target)by(unfold Ya,en;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Ya6 _ _ _ _ _ _ _ _ GetAt Run0 Body)as Tz.
assert(LL:Ydb en bs pl rows n bo arr tx log builder msg fence first ev aa ak).
{ exact(proj2(Yil mid en ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl
(Ysc Ytq h mid ev rec 2 None bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Ms Fr
(conj(proj1 IS)Linked)Fee Logic.I))). }
assert(Get:rj_inv h ev rec tail l bs tx msg fence first z/\
forall q,scratchStart<=w2n q ->w2n sp<=w2n q ->memory z q=memory en q).
{ destruct TK as[Sep|TK].
{ assert(Mode:Yd5 en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(YoN en bs pl rows n bo arr tx log builder msg fence first target(proj1(proj2 ISe))Lo)|now left]. }
destruct(YfZ en bs tx target(proj2(proj2(proj1(proj2 ISe))))Mode)as(Kp&Kb).
split.
- exact(YNs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Yn _ _ _ _ _ _ Root GetAt)U P Body ltac:(lia)N Ien(proj1 LL)Sponge target Kp Kb Ka Spen SpLo SpRec).
- intros addr0 QLo QHi;exact(Y2W input ctxt s0 k en z v addr0 sp lower bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ Root GetAt)(proj1 LL)target Kp Ka Spen QHi QLo U P Body ltac:(lia)). }
pose proof(proj2 IS)as Ix0.
assert(Eq:Yl en=Yl mid)by reflexivity.
assert(FieldsE:YbY en tx).
{ apply(YhD h en tx Fields).
intros spec I;pose proof(YCe spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp&_&_&_&_&_&Max&_&Tf&Fm&Mf&Fh&_).
change(w2n hp<=scratchStart)in Max.
unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory en=memory mid).
apply(proj2(proj2(Ys5 Ytq h mid ev rec 2%nat None eq_refl
Ms Fr(proj1(proj1(proj1 Live)))Fee Logic.I))).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Rec:YeP h en bs tx msg fence first).
{ apply(Yuy h mid en _ _ _ _ _ Eq).
apply(YgNh Ytq h h mid ev rec 2 None _ _ _ _ _ eq_refl Ms Fr(proj1 IS)Fee Logic.I).
intros owns O;exists owns;auto. }
pose proof(proj2 ISe)as Ix.
pose proof(YRA h en bs tx msg fence first target Rec TK)as KeyE.
destruct(Yk3 en bs tx msg fence first target KeyE(proj2(proj2(proj1 Ix))))as(Kp&Kb).
destruct(YgkW input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys(Yn _ _ _ _ _ _ AtH GetAt)U P Time Sponge Order Ix Ka Kp Kb FieldsE Fr LL Spen ltac:(lia)Body)
as(Iz&LinkedZ&_&Protected&Pass&Marks&Words).
pose proof(Ygn2 en z h root stack ev rec tail l bs tx msg fence first sp N Ien Spen SpLo SpRec Protected Pass Words)as Jz.
exact(conj Jz(proj1(Protected sp Spen))). }
destruct Get as(Lz&High).
assert(Z:YhB h z ev rec).
{ apply(YpN h en z ev rec(YmL h mid en ev rec eq_refl Credit) (proj1(proj1 Lz))).
intros i I;unfold Yj.
assert(O:w2n(ev+n2w i)%w=w2n ev+i).
{ apply Yq;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
change(dimword 64)with 18446744073709551616;destruct I as[->|[->| ->]];lia. }
apply High;rewrite O;lia. }
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tl in Run;injection Run as<- <-.
split.
{ eapply(Yji fin _ h root stack ev rec tail l bs tx msg fence first N);[reflexivity|].
apply(Ytc last fin h root stack ev rec tail l bs tx msg fence first balance_tail 3 _ eq_refl
(YQ _ _ _ _ Body Mm)N(Yji z last h root stack ev rec tail l bs tx msg fence first N eq_refl Lz)Tl).
destruct o as[[| | | |val|tag ex|evt]|];exact Good||contradiction. }
refine(YmL h fin _ ev rec eq_refl _).
pose proof(YmL h z last ev rec eq_refl Z)as Last.
apply(YF7 h last fin ev rec Last).
apply(YC9 balance_tail last fin ev rec 3 o selfbalance_tail_checked(YQ _ _ _ _ Body Mm)Fr Gap(proj1 Last)Tl).
destruct o as[[| | | |val|tag ex|evt]|];exact Good||contradiction.
- injection Run as<- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(YhN(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.
End QbrB.

Module QbrC.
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
Import QwH Qi4 QMa QWY QbSL Qar QKI QT Qke Qgw Qj8 Qan Qff QaJ Qn5 QbSM QgL QaU QtZ QqH QQ QbT QbP Qbm Qab Qai QaE QDS QJ Qiu Qaa QN QkE QG Qat Qgn Qu5 Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.


Import QCN QbrB Qhh Qm5 QbVy QkP Qee Qa8 QdH QdX QaF QY Qac.
Theorem Yh7d input ctxt s0 k sys s t lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first cm target aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys YA s ->
lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->
YbY s tx ->Ydb s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
(YcL bs target \/Ycb s bs tx msg fence first target) ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
eval s Yaq=Some(ValWord(n2w 71)) ->
evaluate(YA,s)=(None,t) ->lower<=clock t ->Ydy s ev ->
Ydw s t ev rec/\Ydy t ev/\spendable t ev<=spendable s ev.
Proof.
intros D start main M Sys SiteS TimeSys Order Fields Links N Lim Ptr Tgt Key Live IS Sponge U P Fetch Run Low Al.
pose proof(Yn _ _ _ _ _ _ Sys SiteS)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Fn:FLOOKUP Yi YgFn=Some([],(Yh guestFn_op_selfbalance,One)))by(vm_compute;reflexivity).
pose proof(YUK _ _ s t _ _ _ QbSM.YahO Fn(reached_root _ _)Fetch Ms Run)as Hit.
set(h:=set_locals FEMPTY(dec_clock(Ya0 s(n2w 71))))in*.
pose proof(Yn _ _ _ _ _ _ Root Hit)as Site.
assert(Action:forall z r,evaluate(dispatcher,Ya0 s(n2w 71))=(r,z) ->Yaf r ->
Ydw s z ev rec/\YhB s z ev rec).
{ intros z r Step Good.
refine(YyN(Ya0 s(n2w 71))z _ _ _
(fun x=>Ydw s x ev rec/\YhB s x ev rec)r QbSM.YahO
QbSM.balance_lookup eq_refl Ms _ _ Step Good).
- intros x y Eq(B&C);exact(conj(Yrf s x y ev rec Eq B)(YmL s x y ev rec Eq C)).
- intros y o Body Flow.
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Hit Run Body)).
destruct(Yji s h s root stack ev rec tail l bs tx msg fence first N eq_refl Live)as(Xh&Ch&_).
assert(J:rj_inv h ev rec tail l bs tx msg fence first h)by exact(conj Xh(conj Ch(fun _ _=>eq_refl))).
assert(Ix:Yed h ev rec bs pl rows n bo arr tx log builder msg fence first)by exact(YjU s h ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl IS).
assert(K:YcL bs target \/Ycb h bs tx msg fence first target).
{ destruct Key as[A|A];[now left|right].
refine(YRA s h bs tx msg fence first target _ A).
apply(Yuy s s h _ _ _ _ _ eq_refl);intros owns H;exists owns;auto. }
assert(F:YbY h tx).
{ apply(YhD s h tx Fields);intros;reflexivity. }
pose proof(proj2(Yil s h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl(conj(proj1 IS)Links)))as L.
destruct(Yh7c input ctxt s0 k sys h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak
D Sys(Yn _ _ _ _ _ _ SiteS Hit)TimeSys Order F L N Lim Ptr Tgt J Ix Sponge U P K Body Flow Time Al)
as((X&_&Obs) &Meter).
exact(conj(conj(proj1 X)Obs)Meter). }
split;[exact(Y5a s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj1(Action z r E G))Run)|].
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj2(Action z r E G))Run)as((_&L) &B).
exact(conj L B).
Qed.
End QbrC.

Module QbrD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRl Qnp Qo3 Qi4 Qga QbRt QCN Qn2 Qdg Qar QY Qke QgA Qj8 Qb3 Qan Qff QaJ Qc4 QaX Qbe Qb4 Qak QbY QaF Qn5 QcO QbB Qa4 QQ QbT QaL QbP Qcm Qbm Qab Qai QaE QnH QJ Qac Qag Qaa QUl QN QG Qat Qgn Qav.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque Yzz.

Import SourceSemantics.
Import ListNotations.


Import QT QbM.

Import QoP QbrC QsA Qbr4 Qhh QkP QbVy Qm5 QwN Qpd Qee.

Section Boundary.
Context(start head:state 64 HostMemory.HostMemory) (cut:N)
(bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.

Definition Yh7e(x:state 64 HostMemory.HostMemory):Prop:=
YbY x tx/\
forall ev,YF x ev ->exists cm target,
Yj x ev 112=panSem.Word cm/\Yj x cm 32=panSem.Word target/\
(YcL bs target \/Ycb x bs tx msg fence first target) /\
(cm=msg \/w2n ev+280<=w2n(cm+n2w 32)%w).

Definition Yh7f:Prop:=
forall x y,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
clock y=cut+1 ->YbR start x ->Y8 x ->
forall base credit,YCE x base credit ->credit<=30000002 ->
forall j,source_work YI YV(dec_clock x)=Some j ->
YgGQ(dec_clock x)y j bs tx ->
(forall pc,eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock x))pc)Yaq<>Some(ValWord(n2w 71))) \/
YbS(dec_clock x)y j ->
YBs y base/\YEx x y credit.

Theorem Yh7g input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=cut ->YA1 start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->cut+1<clock x ->Yh7e x) ->
Yh7f ->Yh7R start head cut bs tx.
Proof.
intros D Equal main M Sys Path TimeSys Sponge U P Le Earlier Targets Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending)as Other.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&W&Bad)];[apply Other;now right|].
destruct(classical_dec(eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(n2w 71))))as[F71|No].
2:{ apply Other;left;intros p E;rewrite Pc in E;injection E as<-;exact No. }
rewrite Fetch in F71;rename F71 into Code.
pose proof(Yck head x Prefix)as Loop.
pose proof(Yn _ _ _ _ _ _ Path Loop)as Visit.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeQ x On)as(w&G&Pos&Tick).
destruct(Earlier x Prefix On ltac:(lia))as(((Full&C) &_) &_&Joint).
destruct(Targets x Prefix On ltac:(lia))as(Fields&TargetsX).
refine(YgG0 start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Yji x en x root stack ev rec tail l bs tx msg fence first Nest Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
destruct(Ypn bs pl rows n bo arr tx log builder msg fence first(dec_clock x)en Frame Joint)
as(Ix& (child&r&aa&ak&Fr&Small&Gap&St&L) &_).
pose proof(proj1(proj1 Xa))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(TargetsX ev(proj1(proj1 Live)))as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
assert(Mem:memory en=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(Key:YcL bs target \/Ycb en bs tx msg fence first target).
{ destruct TK as[A|A];[now left|right].
refine(YRA x en bs tx msg fence first target _ A).
apply(Yuy x x en _ _ _ _ _ Frame);intros owns H;exists owns;auto. }
assert(F:YbY en tx).
{ apply(YhD x en tx Fields);intros;unfold Yj;now rewrite Mem. }
pose proof(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick))Inside)as Hit.
rewrite Equal in Caller,M,Sys,U,P.
pose proof(Yfr input ctxt s0 k en bs tx D Caller Bs Ts BT ltac:(lia))as Order.
pose proof(eq_trans Fe Code)as Fee.
exact(Yh7d input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak
D M Sys Hit TimeSys Order F L Nest Lim ltac:(unfold Yj;rewrite Mem;exact Ptr)
ltac:(unfold Yj;rewrite Mem;exact Tgt)Key(conj Xa(conj Ca(fun _ _=>eq_refl)))
(conj St Ix)Sponge U P Fee Call ltac:(lia)ltac:(change(Ydy(Yl en)ev);rewrite Frame;exact Aligned)).
Qed.
End Boundary.
End QbrD.

Module QbrE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRl Qnp Qo3 Qi4 Qga QbRt QCN Qn2 Qdg Qar QY Qke QgA Qj8 Qb3 Qan Qff QaJ Qc4 QaX Qbe Qb4 Qak QbY QaF Qn5 QcO QbB Qa4 QQ QbT QaL QbP Qcm Qbm Qab Qai QaE QnH QJ Qac Qag Qaa QUl QN QG Qat Qgn Qav.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque Yzz.

Import SourceSemantics.
Import ListNotations.


Import QT QbM.

Import QoP QbrC QsA Qbr4 Qhh QkP QbVy Qm5 QwN Qpd Qee.

Import QbrD Qhl Qrf.
Section Funding.
Context(start head:state 64 HostMemory.HostMemory)
(bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.
Let Earlier:=YA1 start head bs pl rows n bo arr tx log buf address msg fence first lo.

Definition Yh7h(Extra:state 64 HostMemory.HostMemory->Prop)cut:Prop:=
forall z,QbB.driver_prefix head z ->Yao Yar z=true ->cut<clock z ->
Extra z/\Yh7e bs tx msg fence first z/\
YNU start(Yl z)bs pl rows n bo arr tx log builder msg fence first.

Definition Yh7i(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=
forall cut,lower<=cut ->Earlier cut ->YqX head cut ->
Yh7h Extra cut/\
(Yh7h Extra cut ->
(forall prev,cut=prev+1 ->lower<=prev ->Yh7f start head prev bs tx) /\
Yh7P start head cut bs pl rows n bo arr tx log buf address msg fence first lo/\
Yh7N bs pl rows n bo arr tx log builder msg fence first head cut).

Theorem Yh7j Extra lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yh7i Extra lower ->
Yh7T start head bs pl rows n bo arr tx log buf address msg fence first lo lower.
Proof.
intros D Equal main M Sys Path TimeSys Sponge U P Steps cut Le Before.
split.
- intro Meter.
assert(Older:Earlier(cut+1)).
{ intros z Pr On High;exact(Before z Pr On ltac:(lia)). }
destruct(Steps(cut+1)ltac:(lia)Older Meter)as(Heads&Next).
split.
+left;intros x y en u Pr On Run Active Time Site Fetch Call Later.
destruct(YeQ x On)as(w&G&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
exact(proj2(proj2(Heads x Pr On ltac:(lia)))).
+exact(Yh7g start head cut bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower D Equal M Sys Path TimeSys Sponge U P Le Before
(fun z Pr On High=>proj1(proj2(Heads z Pr On High))) (proj1(Next Heads)cut eq_refl Le)).
- intro Meter;destruct(Steps cut Le Before Meter)as(Heads&Next).
exact(proj2(Next Heads)).
Qed.
End Funding.
End QbrE.

Module QbrF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qnp Qga Qff QaF Qap QlI QAD QBk Qqx Qh7 QgA QY QZ.
Open Scope N_scope.

Import QbRl QcZ.




Theorem Yh7k {F}(s t:state 64 F)base credit ev rec parent prev kind msg:
YCE s base credit ->YF s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YiQ s rec parent prev kind msg ->kind<>n2w 0 ->
YF t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
Yeb s t parent prev ->Yj t parent 32=Yj s parent 32 ->
YBs t base.
Proof.
intros(_&e&r&A&C&Al&Ch&Kind)E R(Parent&Prev&Tag&_)Nonzero At Rt Keep Same.
unfold YF in A,E;rewrite E in A;injection A as<-;rewrite R in C;injection C as<-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
destruct Ch as[|rec ev p v _ _ _ Gap _ P V L Tail].
- rewrite Kind in Tag;injection Tag as Eq;exfalso;apply Nonzero;symmetry;exact Eq.
- rewrite P0 in P;injection P as<-;rewrite Prev in V;injection V as<-.
exists parent,prev;split;[exact At|split;[exact Rt|split]].
+exact(YrQ s t parent L Same).
+exact(YgDE s t base parent prev Gap Tail Kind Keep).
Qed.
End QbrF.

Module QbrG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgA Qh7 QZ QbY QaF QbP Qqi QN Qjv Qba Qgn Qi8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import ListNotations.

Import QbrF Qnp Qga QY QcZ Qyn.

 
Theorem Yh7l {F}(s t:state 64 F)child top ev rec tail origin stack base n:
nested_frames origin stack((ev,rec)::tail) ->
YaK s child top((ev,rec)::tail) ->YCE s base n ->
YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
Yeb s t ev rec ->Yj t ev 32=Yj s ev 32 ->
spendable t ev<=spendable s ev+spendable s child ->
YBs t base/\YEx s t n.
Proof.
intros Nest(Es&Rs&Stack)Meter Et Rt Obs Len Drop.
assert(Links:exists kind msg,YiQ s top ev rec kind msg/\kind<>n2w 0/\
spill_chain s ev rec((ev,rec)::tail)).
{ inversion Stack;subst.
match goal with H:spill_chain s ?p ?r((ev,rec)::tail) |- _=>
destruct(Qyn.spill_head s p r _ H)as(rest&E);injection E as A B C;subst
end.
do 2 eexists;split;[eassumption|split;assumption]. }
destruct Links as(kind&msg&Link&Nonzero&Spill).
split;[exact(Yh7k s t base n child top ev rec kind msg Meter Es Rs Link Nonzero Et Rt Obs Len)|].
intros _ _ _ _ _.
destruct(YaM _ _ _ Nest)as((_&Gap&_) &_).
assert(High:YVG tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _=>
destruct(YaM _ _ _ Old)as(G&_);exact(YbTx parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(Same:Ygz t tail=Ygz s tail).
{ apply(Y6o s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yq in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Ypy s t ev rec _ _ Spill(proj1(YpO _ _ _ _ _ Nest))Obs)as End.
assert(N:n=Ygz s((child,top)::(ev,rec)::tail)).
{ apply(YJr s);[exact(proj1 Meter)|exists child,top,((child,top)::(ev,rec)::tail);auto 8]. }
assert(P:Yft t(Ygz t((ev,rec)::tail)))by(exists ev,rec,((ev,rec)::tail);auto 8).
exists(Ygz t((ev,rec)::tail));split;[exact P|].
rewrite N.
change(spendable t ev+1+Yhd t ev rec+Ygz t tail<=
spendable s child+1+Yhd s child top+(spendable s ev+1+Yhd s ev rec+Ygz s tail)).
assert(Bit:Yhd t ev rec<=1)by(unfold Yhd;destruct(_&&_)%bool;lia).
lia.
Qed.
End QbrG.

Module QbrH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgA Qh7 QZ QbY QaF QbP Qqi QN Qjv Qba Qgn Qi8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import ListNotations.

Import QbrF Qnp Qga QY QcZ Qyn.

Import QbrG Qqp Qdg Qap Qae Qb3 Qqx Qcg.

Lemma Yh7m {F}(start s en t:state 64 F)child top ev rec tail base n:
YbR start s ->YaK s child top((ev,rec)::tail) ->
YCE s base n ->Yj4 s en ->
YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
Yeb en t ev rec ->Yj t ev 32=Yj en ev 32 ->
spendable t ev<=spendable en ev+spendable en child ->
YBs t base/\YEx s t n.
Proof.
intros(c&r&frames&root&stack&Live&Nest&Ch&_)Current Meter(High&_)Et Rt Watch Len Paid.
pose proof Current as(E&R&Chain).
pose proof(proj1 Live)as(V&C&_);unfold YF in V,E.
rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
pose proof(Yls s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
pose proof(proj1(proj1(YaM _ _ _ Nest)))as Child.
pose proof(proj1 Child)as Start.
inversion Nest;subst.
match goal with Old:nested_frames _ _((ev,rec)::tail) |- _=>
pose proof Old as Parents end.
destruct(YaM _ _ _ Parents)as((Parent&Gap&_) &_).
pose proof(proj1 Parent)as Lo;pose proof(proj1(proj2 Parent))as Hi.
change scratchEnd with 2965299200 in Hi.
change(w2n Yz)with scratchStart in High.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Cells:forall p,YH p ->forall i,i<=192 ->Yj en p i=Yj s p i).
{ intros p(A&B&_)i I;change scratchEnd with 2965299200 in B.
unfold Yj;apply High;rewrite Yq by lia;lia. }
assert(Spend:forall p,YH p ->spendable en p=spendable s p).
{ intros p Fp;unfold spendable,Ybi;rewrite(Cells p Fp 64 ltac:(lia)),(Cells p Fp 192 ltac:(lia));reflexivity. }
refine(Yh7l s t _ _ _ _ _ _ _ base n Parents Current Meter Et Rt _ _ _).
- intros a(Obs&Diff);rewrite(Watch a(conj Obs Diff));apply High.
destruct Obs as[(i&I& ->)|Above];[rewrite Yq by lia|];lia.
- rewrite Len;apply Cells;[exact Parent|lia].
- rewrite(Spend ev Parent),(Spend _ Child)in Paid;exact Paid.
Qed.
End QbrH.

Module QbrI.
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

Import Qb6 Qbfp Qbb4 QbR QY QhB Qah Qd9 QeZ Qf4 QgA Qqx QZ QbF QaF QQ Qcu Qcg Qac Qag Qoy QmS QN Qgy Qay Qap Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qbfr Qba Qgn Qbn QF9 Qc0 Qgw Qav QU QT.
Lemma Yh7n {F}(x z:state 64 F)ev rec err rv:
mapped x ->YH ev ->w2n rec+104<=w2n ev ->YF x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Ybh x ->
Ya x(strlit "err")err ->evaluate(Yh guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->
spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap Ev Cur(empty&Empty)Arg Body.
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(Ycf _ _ _ M Fr);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yj x ev 64)as[reg]eqn:R;destruct(Yj x ev 192)as[spill]eqn:S;destruct(Yj x ev 184)as[spent]eqn:P.
pose proof(YeI x ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(YeI x ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,Ybi;rewrite R,S.
exact(Yaxv x z ev rec empty err reg spill spent rv(proj1 M)Ev Cur Empty Gap Room Arg Left Debt P
(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.


Lemma Yh7o(s t:S)p r:
mapped s ->Ya3 t p r ->YH p ->w2n r+104<=w2n p ->
evaluate(Yw5,s)=(None,t) ->
Yj t p 32=Yj s p 32/\spendable t p<=spendable s p.
Proof.
intros Ms(Ev&Cur& (ew&Empty) &_)Fr Gap Run.
destruct(YbC _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ymy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayN _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Ymy,en)(proj1 Ms)_ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en p)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord r))by(rewrite<-K by(right;now left);exact Cur).
assert(E:Ybh en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
split.
- destruct(YnI en u p r err rv[]eq_refl Ms E A C Fr Gap eq_refl Body)as(_&High).
unfold Yj;apply High;split.
+intros i I Eq;apply Ydn in Eq;cbn in I;change(dimword 64)with 18446744073709551616 in*;lia.
+intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Roof&_).
change scratchEnd with 2965299200 in Roof.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(Yh7n en u p r err rv Ms Fr Gap A C E eq_refl Body).
Qed.

Import QbrH Qqp Qdg Qga Qnp QbY.

Theorem Yh7p(start s en z t:S)child top p r tail base n bs tx msg fence first:
YbR start s ->YaK s child top((p,r)::tail) ->
YCE s base n ->Yj4 s en ->
w2n msg+176<=scratchStart ->mapped z ->Ycj t ->
(Yl t=Yl z \/exists h u,Yl h=Yl z/\
evaluate(Yw5,h)=(None,u) /\Yl t=Yl u) ->
YH1 en z p r bs tx msg fence first ->
Yj z p 32=Yj en p 32 ->spendable z p<=spendable en p+spendable en child ->
YBs t base/\YEx s t n.
Proof.
intros Bank Current Meter Protection Low M St End Exit Len Paid.
destruct(YglV en z t p r bs tx msg fence first Low M St End Exit)as((Live&Obs&_) &_).
pose proof Live as(A&C&_).
assert(Tail:Yj t p 32=Yj z p 32/\spendable t p<=spendable z p).
{ change(Yj(Yl t)p 32=Yj(Yl z)p 32/\
spendable(Yl t)p<=spendable(Yl z)p).
destruct End as[Eq|(h&u&H&Run&U)];[rewrite Eq;split;reflexivity|].
destruct St as(v&b&Fr&_&Gap&V&B&_);unfold YF in V,A.
rewrite A in V;injection V as<-;rewrite C in B;injection B as<-.
assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(L:Ya3 u p r)by(change(Ya3(Yl u)p r);now rewrite<-U).
rewrite U,<-H;exact(Yh7o h u p r Mh L Fr Gap Run). }
exact(Yh7m start s en t child top p r tail base n Bank Current Meter Protection A C Obs
(eq_trans(proj1 Tail)Len)(N.le_trans _ _ _(proj2 Tail)Paid)).
Qed.
End QbrI.

Module QbrJ.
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

Import Qnp QbrI QbXH QpV Qga QvS Qqp Qbfr QUF Qdg QY QhB Qfb Qcx QmT Qc4 QaX Qbe QaC Qa4 QQ QbP Qcu QJ Qac QN Qgn Qh0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yg1 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Theorem Yh7q(x y:S)base credit j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
YbR start x ->YbR start y ->YCE x base credit ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
YbS(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,
reached YV(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep YkW=Some(ValWord(n2w 0)) ->
reached Ybv mid YfL ep ->Yl en=Yl ep ->
reached YfL ep Qcx.finish_body en ->mapped en ->G en ->Yj4 x en ->
Yry x en child rec p r kind m tail ->
evaluate(Qcx.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
YH1 en z p r bs tx msg fence first/\Yj z p 32=Yj en p 32/\
spendable z p<=spendable en p+spendable en child) ->
YBs y base/\YEx x y credit.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Next Meter Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&
Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YxP bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Y80 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(Yoy x mid en(Ymx x mid Eq)
(Yoy mid ep en Prot(Ymx ep en Same)))as Protection.
destruct(YYj start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YQ _ _ _ _ Epi Mid)).
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(St:Ycj y).
{ destruct Next as(c&d&rest&rt&st&V&Nest&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
exists c,d;exact(conj Fr(conj(YcD y c d V)(conj Gap(proj1 V)))). }
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call
(or_introl(ex_intro _ rv eq_refl)))as(Exit&Len&Pay).
exact(Yh7p start x en z y child rec p r tail base credit bs tx msg fence first Bank(proj1 Parent)
Meter Protection Small(YQ _ _ _ _ Call Me)St(or_introl(eq_trans End Back))Exit Len Pay).
- destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call
(or_intror(ex_intro _ exn eq_refl)))as(Exit&Len&Pay).
refine(Yh7p start x en z y child rec p r tail base credit bs tx msg fence first Bank(proj1 Parent)
Meter Protection Small(YQ _ _ _ _ Call Me)St _ Exit Len Pay).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End QbrJ.

Module QbrK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRl Qnp Qo3 Qi4 Qga QbRt QCN Qn2 Qdg Qar QY Qke QgA Qj8 Qb3 Qan Qff QaJ Qc4 QaX Qbe Qb4 Qak QbY QaF Qn5 QcO QbB Qa4 QQ QbT QaL QbP Qcm Qbm Qab Qai QaE QnH QJ Qac Qag Qaa QUl QN QG Qat Qgn Qav.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque Yzz.

Import SourceSemantics.
Import ListNotations.


Import QbM QbYu Qd3 QZ Qh7 Qqx Qro Qap.
Lemma Yh7r {F}(start s t:state 64 F)base credit j pc(b:word 8):
mapped start ->reached QG.entry_call start Yca s ->
Yao Yar s=true ->evaluate(YV,dec_clock s)=(None,t) ->
YbR start s ->Y8 s ->YCE s base credit ->credit<=30000002 ->
source_work YI YV(dec_clock s)=Some j ->~YbS(dec_clock s)t j ->
eval(dec_clock s)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock s))pc)Yaq=Some(ValWord(w2w b)) ->
(forall en u root stack ev rec tail,
reached QG.entry_call start YA en ->reached YV(dec_clock s)YA en ->Yad s ev ->Yl en=Yl s ->
clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->YaK s ev rec tail ->
Yay s ev rec ->Ydy s ev ->
eval en Yaq=Some(ValWord(w2w b)) ->evaluate(YA,en)=(None,u) ->
en=Ybm(Ya5(dec_clock s))pc ->
(YF u ev/\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\
spendable u ev<=spendable en ev) /\
(forall watch,YKi ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->
YeC ev rec watch ->memory u watch=memory en watch)) ->YBs t base/\YEx s t credit.
Proof.
intros M At On Run(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_)Arena Meter Limit Work NC Pc Fetch Rule.
destruct(YeQ s On)as(w&G&Pos&Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YV(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(YlR _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct(YnJ(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:Ydy s ev).
{ destruct Meter as(_&e&r&A&_&L&_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
set(en:=Ybm(Ya5(dec_clock s))pc)in*.
pose proof(YlR _ _(dec_clock s)t j pc(proj1 Ms)(reached_root _ _)Run Work NC Pc)as LocalSite.
pose proof(Ya6 _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
destruct(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest(conj E(conj R Spill))Live Aligned Fetch Call eq_refl)as((Eu&Ru&Pay) &Watch).
assert(Et:YF t ev)by(unfold YF;now rewrite(f_equal(@globals 64 _)End:globals t=globals u)).
assert(Rt:FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec))
by(now rewrite(f_equal(@globals 64 _)End:globals t=globals u)).
assert(Low:scratchStart<=w2n rec).
{ destruct(proj2(proj2 Live))as(e&r&V&K&_&Low&_).
rewrite R in K;injection K as<-;exact Low. }
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Obs:Yeb s t ev rec).
{ intros a(A&D);rewrite(f_equal(@memory 64 _)End:memory t=memory u).
assert(Band:w2n rec<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct A as[(i&I& ->)|Hi];[rewrite Yq by lia|];lia. }
apply Watch;[|lia|lia|split;[|exact D]];intros i I Eq;subst a;cbn[List.In]in I;
rewrite Yq in Band by lia;lia. }
split.
- refine(YgDF s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(YrQ s t ev Aligned);rewrite(f_equal(@memory 64 _)End:memory t=memory u).
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(apply Yq;lia).
apply Watch;[|lia|lia|split;[|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia]];
intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite !Yq in Eq by lia;lia.
- intros _ _ _ _ _.
destruct(YHZ(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(YgDq s t ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)_(proj1 Meter)).
change(spendable(Yl t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.
End QbrK.

Module QbrL.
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
Import QXd QbMS QDI QT QU QrP QaJ Qap QaC QaU QQ Qbm QaE Qcg QJ Qac Qag Qiu QN QGL Qat Qas QeZ Qd3 QgF Qgy QaF QY QF9 Qbn Qba Qgn Qc0 Qav Qgw.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Local Lemma sstore_route:exists n,Ygc(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Local Lemma sstore_fn:FLOOKUP Yi(strlit "op_sstore")=Some([], (Yh guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma Yh7s {F}(x z:state 64 F)ev rec err rv:
mapped x ->YH ev ->w2n rec+104<=w2n ev ->Ya3 x ev rec ->
Ya x(strlit "err")err ->evaluate(Yh guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->
spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap(Ev&Cur& (empty&Empty) &_)Arg Body.
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(Ycf _ _ _ M Fr);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yj x ev 64)as[reg]eqn:R;destruct(Yj x ev 192)as[spill]eqn:S;destruct(Yj x ev 184)as[spent]eqn:P.
pose proof(YeI x ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(YeI x ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,Ybi;rewrite R,S.
exact(Yaxv x z ev rec empty err reg spill spent rv(proj1 M)Ev Cur Empty Gap Room Arg Left Debt P
(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.

Lemma Yh7t {F} main(start a out:state 64 F)ev rec:
reached main start YA a ->
eval a Yaq=Some(ValWord(n2w 85)) ->mapped a ->
YH ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached main start(Yh guestFn_op_sstore)h ->
Yl h=Yl a ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yaf r ->
Ya3 y ev rec/\spendable y ev<=spendable h ev) ->
evaluate(YA,a)=(None,out) ->
YF out ev/\FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec) /\
spendable out ev<=spendable a ev.
Proof.
intros Site Fetch M Fe Gap Body Call.
set(en_d:=Ya0 a(n2w 85)).
pose proof(YiO main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,Yl y=Yl x ->
Ya3 x ev rec/\spendable x ev<=spendable a ev ->
Ya3 y ev rec/\spendable y ev<=spendable a ev).
{ intros x y SF(St&Mem);split;[exact(YhZ x y ev rec(f_equal(@Yy _)SF)St)|].
unfold spendable,Ybi,Yj;now rewrite(f_equal(@memory 64 _)SF:memory y=memory x). }
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yaf r ->
Ya3 z ev rec/\spendable z ev<=spendable a ev).
2:{ destruct(YaN YI YA a)as(k&W).
destruct(Yhj a out _ k(proj1 M)Fetch Call W)
as(z&j&J& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as((V&R&_) &B);exact(conj V(conj R B)).
- destruct(Transfer z _ Run eq_refl)as(Stack&Az).
pose proof(YQ _ en_d _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Act&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Stack as(Ev&Cur&Empty&_).
destruct(YnI entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)
Mz Empty Ev Cur Fe Gap Arg Act)as(Keys&_).
split;[unfold YF;rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Ev|].
split;[rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Cur|].
change(spendable(Yl out)ev<=spendable a ev);rewrite End.
exact(N.le_trans _ _ _(Yh7s entry u ev rec err v Mz Fe Gap Stack Arg Act)Az). }
intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(Yzw main start en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h&y&val&Visit&Eq&Eval&Fin).
apply(Pcl y z Fin);change(Ya3 y ev rec/\spendable y ev<=spendable(Yl en_d)ev);rewrite<-Eq;exact(Body h y _ Visit Eq Eval Logic.I).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(Yzv main start en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h&y&Visit&Eq&Eval&Fin).
apply(Pcl y z Fin);change(Ya3 y ev rec/\spendable y ev<=spendable(Yl en_d)ev);rewrite<-Eq;exact(Body h y _ Visit Eq Eval eq_refl).
Qed.
End QbrL.

Module QbrM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QOu QT Qa3 QAT Qap QbU Qh3 QaU QT3 QQ Qhz Q3O QJ QN QEo.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Import QbU7 QbYu QMa QDf QU Qba QZ Qff Q2t QFR Qa9d Qgn QY QaF QbD QaA5 QdW Qe8 QqH QbT QCY Qag Qac Qbw.
Import SourceSemantics.
Import list.

Lemma Yh7u {F}(s:state 64 F)f xs p ls rt:
code s=Yi ->(f=strlit "credit_state_gas_refund" \/f=strlit "charge_state_gas") ->
QJ.entry_call s f xs p ls rt ->
exists amount,Ya(set_locals ls(dec_clock s))(strlit "amount")amount.
Proof.
intros C Names(vs&Args&L&Tick).
assert(Fn:exists b,FLOOKUP Yi f=Some([(strlit "amount",One)],(b,One))).
{ destruct Names as[->| ->];[exists(Yh guestFn_credit_state_gas_refund)|exists(Yh guestFn_charge_state_gas)];vm_compute;reflexivity. }
destruct Fn as[b Fn];unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:K in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in K as(_&K);apply bool_decide_spec in K.
inversion K;subst;match goal with H:list.LIST_REL _[]_|- _=>inversion H;subst end.
match goal with H:_=shape_of ?arg|- _=>destruct(Ye9 arg(eq_sym H))as[w ->];exists w;reflexivity end.
Qed.

Lemma Yh7v {F}(x z:state 64 F)ev f args p ls rt r:
mapped x ->YH ev ->YF x ev ->
(f=strlit "credit_state_gas_refund" \/f=strlit "charge_state_gas") ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Ev Kind En Run Flow.
pose proof(proj1 M)as C.
destruct(Yh7u x f args p ls rt C Kind En)as(w&A).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yj en ev 64)as[reg]eqn:R;destruct(Yj en ev 72)as[bank]eqn:B;destruct(Yj en ev 192)as[spill]eqn:S.
pose proof(YaMg en ev M Fr)as Dom.
destruct Kind as[->| ->].
+assert(Q:YeH(strlit "credit_state_gas_refund")=true)by(vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Q En Run Flow)as(v& ->).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YfZT)as ->.
exact(Yay7 en z ev reg bank spill w v C Ev A Dom(conj R(conj B S))Run).
+pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En QT3.charge_lookup)as ->.
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
*exact(YbNw en z ev reg bank spill w ret C Ev A Dom(conj R(conj B S))Run).
*change(tag=strlit "EvmErr")in Flow;subst tag.
pose proof(YbO8 en z _ C Run)as Eq.
unfold spendable,Ybi,Yj;rewrite(f_equal fst Eq:memory z=memory en);reflexivity.
Qed.

Import Qcg QbHU Qab Qao Qaa Qa2.
Lemma Yh7w {F}(x z:state 64 F)ev rec site f args p ls rt r:
mapped x ->YH ev ->Ya3 x ev rec ->
Ydr(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f=true ->
YN site f args ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Stack Name Here En Run Flow.
assert(Cases:(Yzb f=true \/f=strlit "charge_gas") \/
(f=strlit "credit_state_gas_refund" \/f=strlit "charge_state_gas")).
{ apply Ymc in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]];[left;left|left;right|left;left|right;left|right;right];reflexivity. }
destruct Cases as[[T| ->]|T].
- pose proof(proj2(YfLl site x ev rec(spendable x ev)M Fr site f args T Here
x p ls rt r z(reached_root _ _) (conj Stack eq_refl)En Run Flow))as Eq;now rewrite Eq.
- exact(Yfgx x z ev args p ls rt r M Fr(proj1 Stack)En Run Flow).
- exact(Yh7v x z ev f args p ls rt r M Fr(proj1 Stack)T En Run Flow).
Qed.
End QbrM.

Module QbrN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbg QbU6 QbU8 QbUb QbYu QbUc Qiz QT Qap QaG QbU QaU Qbq QpP QQ QbT Qab QdW Qcg Qao QJ Qac Qag QhT QN Qa2 QbU7 QbZa QJ8 QZ QbrM QbHU Qba Qgn QY.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Lemma Yh7x {F}(h x z:state 64 F)ev q r watch:
code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->
YMN q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaW r ->watch<>(ev+n2w 96)%w ->memory z watch=memory x watch.
Proof.
intros C Ev(Lo&Hi&_)Check At Run Flow Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ylx(fun _=>false)q=true).
{ destruct q;cbn[Ysu]in Check;try discriminate Check;
cbn[Qag.Ylx Qac.Ylx];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Yf5 _ NoCalls q Read x z r(Yc2 _ _ _ _ C At)Run)as Eq.
unfold spendable,Ybi,Yj;now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with Yvn _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAb _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run))).
destruct In as[<-|[]];exact Away.
Qed.

Theorem Yh7y {F}(h t:state 64 F)ev rec r lower sp:
YlB sp(globals h) ->
mapped h ->YH ev ->
(forall watch,scratchStart<=w2n watch ->w2n ev<=w2n watch ->forall site f args x body ls rt v z,List.In f YVk ->
lreach opcode h site x ->YN site f args ->Ya3 x ev rec ->YlB sp(globals x) ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya3 z ev rec/\memory z watch=memory x watch) ->
Ya3 h ev rec ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->Ya3 t ev rec/\spendable t ev<=spendable h ev.
Proof.
intros Ptr M Fr Write Init Run Good Time.
set(P:=fun x:state 64 F=>YlB sp(globals x) /\Ya3 x ev rec/\spendable x ev<=spendable h ev).
enough(P t)by exact(proj2 H).
refine(YEc opcode h P YMN YgKI M _ _ _ YgKJ r t(conj Ptr(conj Init(N.le_refl _)))Run _).
- intros x y Mx Eq D B(Sx&St&Old);split;[rewrite(f_equal snd Eq:globals y=globals x);exact Sx|split];[exact(YhZ x y ev rec Eq St)|unfold spendable,Ybi,Yj;now rewrite(f_equal fst Eq:memory y=memory x)].
- intros q Check x o z L(Sx&Px&Old)Body Flow.
split;[rewrite(proj1(YgKK h x z ev q o(proj1 M)(proj1 Px)Fr Check L Body Flow));exact Sx|].
split;[exact(YgL3 h x z ev rec q o(proj1 M)(proj1 Px)Fr Check L Body Flow Px)|].
assert(Keep:forall i,i=64 \/i=192 ->Yj z ev i=Yj x ev i).
{ intros i I;apply(Yh7x h x z ev q o _(proj1 M)(proj1 Px)Fr Check L Body Flow).
intro E;apply(f_equal w2n)in E;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
rewrite !Yq in E by lia;lia. }
rewrite(YML x z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact Old.
- intros site f args Check Here x body ls rt o z L(Sx&Px&Old)En Body Flow.
unfold P.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YgKI in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(YbQ 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
split;[rewrite(f_equal snd Eq:globals z=globals x);exact Sx|].
split;[exact(YhZ x z ev rec Eq Px)|unfold spendable,Ybi,Yj;now rewrite(f_equal fst Eq:memory z=memory x)].
+split;[rewrite(proj1(Y36 x z ev f args body ls rt o Mx Fr(proj1 Px)Gas En Body Flow));exact Sx|].
split;[|exact(N.le_trans _ _ _(Yh7w x z ev rec site f args body ls rt o Mx Fr Px Gas Here En Body Flow)Old)].
exact(YgL2 x z ev rec f args body ls rt o Mx Fr Px Gas En Body Flow).
+apply Ymc in W.
pose proof((proj1(List.forallb_forall _ _))YgKL f W)as Quiet.
destruct(YcF _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split;[exact(YgVr x z sp f args body ls rt v Mx W Sx En Body)|].
assert(Keep:forall i,i=64 \/i=192 ->Ya3 z ev rec/\Yj z ev i=Yj x ev i).
{ intros i I;destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
assert(Off:w2n(ev+n2w i)%w=w2n ev+i)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
exact(Write(ev+n2w i)%w ltac:(lia)ltac:(lia)site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia)). }
destruct(Keep 64 ltac:(auto))as(Stack&Reg);split;[exact Stack|].
rewrite(YML x z ev Reg(proj2(Keep 192 ltac:(auto))));exact Old.
- destruct r;exact Good||contradiction.
Qed.
End QbrN.

Module QbrO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbUb QbYu QbUd QbrN Qba Qgn QbHk QY QT Qvz QZ Qap Qh3 QaU QQ Qbc Qcg Qao QJ QN Qa2 Qaz Qby QJ8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).


Theorem Yh7z {F}(h t:state 64 F)ev rec r lower kb bs sp:
YlB sp(globals h) ->
mapped h ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart ->
(forall q x,lreach opcode h q x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) ->
(forall watch,scratchStart<=w2n watch ->w2n ev<=w2n watch ->forall site f args x body ls rt v z,List.In f YgL5 ->
lreach opcode h site x ->YN site f args ->Ya3 x ev rec ->YlB sp(globals x) ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya3 z ev rec/\memory z watch=memory x watch) ->
Ya3 h ev rec ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->Ya3 t ev rec/\spendable t ev<=spendable h ev.
Proof.
intros Ptr M Fr Key Fit Room Sk Write Init Run Good Time.
refine(Yh7y h t ev rec r lower sp Ptr M Fr _ Init Run Good Time).
intros watch High Level site f args x body ls rt v z W L Here Px Sx En Body Bound.
assert(NoWrap:w2n(YE bs)+52<=dimword 64).
{ change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia. }
assert(Effect:globals z=globals x/\ (YdH x z(w2n kb)32 \/YdH x z(w2n(YE bs))52) \/Ya3 z ev rec/\memory z watch=memory x watch).
{ destruct W as[<-|[<-|I]].
- destruct(YwS guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Key Fit L Here En Body Logic.I)as(G&Frame).
exact(or_introl(conj G(or_introl Frame))).
- pose proof(Yc2 _ _ _ _(proj1 M)L)as C.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YKI)as ->.
destruct(YLw(set_locals ls(dec_clock x))z v(YE bs)C(Sk site x L)NoWrap Body)as(G&_&_&_&Frame&_).
exact(or_introl(conj G(or_intror Frame))).
- right;exact(Write watch High Level site f args x body ls rt v z I L Here Px Sx En Body Bound). }
destruct Effect as[[G Effect]|Done];[|exact Done].
split.
2:{ destruct Effect as[KB|SK];[apply KB|apply SK];right;lia. }
refine(YgL1 x z ev rec G _ Px);intros j J.
destruct Fr as(Lo&Hi&_);change scratchEnd with 2965299200 in Hi.
assert(Off:w2n(ev+n2w j)%w=w2n ev+j).
{ apply Yq;change(dimword 64)with 18446744073709551616;cbn[List.In]in J;lia. }
unfold Yj;destruct Effect as[KB|SK].
- apply KB;right;lia.
- apply SK;right;lia.
Qed.
End QbrO.

Module QbrP.
Import Qb9D QlK.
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
Import QbU9 QbN6 QGb Qjg QIF QbMc Qbgy Qhh Qbh1 Qbgu QhF QbZe QbZ2 QDf QbMb Qw3 QbTC QvS QbgZ Qbgj Qbgq Qbgk Qbgf Qb6 Qqp QbNV QbTk QbTl QbYu QbZH QbUU QbTs QbNE QbZc QDI QbNA QbND QbMu QbEh QbNC QbEi QbNI Qtz QbEg QbTD Qiz Qar QY QT Qah QBn QU Qbf QT7 Qd3 QdI FirstDirectRows QRu Qvz QayS QayR Qan QrP QaJ Qap QaF QwN Qh3 QaC Qawt Qsz QdH QQ Qa8 Qab Qai Qcg Qaf Qc1 Qao QJ QaV Qcd QeI Qac Qag QJ8 Qaa Q8O QN Qa2 QG Qaz Qby QFg Qd0 Qay Qamn Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import QaF QbrL QbrO Qgn Qbh2.

Theorem Yh80 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
Yga s tx ->YbW s bs tx ->
YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)Yee=Some(ValWord kb) ->
Yq4 ev cm kb ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
Ycb s bs tx msg fence first target ->Ya9 start ws ->w2n pl+64<=w2n ws ->Ycd s ws bs ->Ykl pl bs msg cache ->
YbF s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items cache ->
Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->
eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->
YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib Kpl PL KeyGap After O BA LowFloor Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YGW input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YE5;constructor]. }
destruct(YGG start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yee=Some(ValWord kb0)).
{ rewrite(proj2(Yak _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(Yh7t main sys s t ev rec Path Fetch Ms Fr Gap _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yy _)Eq:Yy h=Yy s)as Data.
pose proof(YoB s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ywj s h ev rec Data Live)as Stack.
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:Ybr h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(Ykc input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yee=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Yb9 s h bs tx msg fence first target(Ya1 s h bs tx msg fence first Eq)Position)as Created.
destruct(proj2(Yk3 h bs tx msg fence first target Created(YdM s h bs tx Eq Reads)))
as(hq&item&Pq&Sq&Rq&Wq&Q).
assert(BlockKey:Ygw h bs target)by(exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q)))))).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Top;lia).
assert(RoomSk:w2n(YE bs)+52<=scratchStart)
by(change(w2n Yz)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base&cap&sp&_&_&Sp&LeSp&_).
refine(Yh7z h y ev rec r lower kb bs sp Sp Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(Yac _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros watch High Level;assert(BelowSp:w2n sp<=w2n watch)by lia.
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(Ygo8 h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)
as(_&_&c&d&Tables).
split;[exact(Yfyk x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))Fr Px Tables(Sk _ _(Yac _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YwC)as ->.
destruct Tables as(Rx&_&Links).
pose proof(YhH x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YfaN(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px)Fr Links(Sk _ _(Yac _ _ _ _ At))Order Call watch High).
- destruct(Ygo9 h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YVj h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At)as T.
destruct(YLO x target args p ls rt(Yc2 _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.

set(c:=set_locals ls(dec_clock x))in*.
split.
+exact(Ygo5 input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)
Fr(Yqi x c ev rec eq_refl Px)
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(Ycn h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(YhQ x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+exact(Ygo7 input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)
Sx High BelowSp
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(Ycn h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(YhQ x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
-
assert(Ix:YbW x bs tx).
{ destruct(YMM h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgKN h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache YoM u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Ch Gh Rh(YdM s h bs tx Eq Reads)Visit Called)as(_&_&Iu).
apply(YdM end0 x bs tx Close).
exact(proj2(YgoN input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target YoM read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh(YAA pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
exact(Ygon input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep PW(Yom s h ws bs Eq Placed)
Loc Created Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(YgoV input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep
Created PW(Yom s h ws bs Eq Placed)Loc(proj2(Ygy s h tx msg Eq)Marks)Gh Rh
(YdM s h bs tx Eq Reads)Eval End At Here)as((Gx&Rx&Ix&_) &Pre).
destruct(YRV h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At Here En)
as(-> &Addr&KeyArg).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Ycn h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcN x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
pose proof(Yb9 h c bs tx msg fence first target
(YeL h x c bs tx msg fence first(Pre(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx))
(Ya1 x c bs tx msg fence first eq_refl))Created)as Kc.
exact(Ygoj input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v ev rec sp watch
D M Sys(Yn _ _ _ _ _ _ Body Visit)U P Gc(YCV c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib HandlerNib Kc(YdM x c bs tx eq_refl Ix)Addr KeyArg Call Bound
(YgIw x args ls rt(Yc2 _ _ _ _(proj1 Mh)At)En)Fr(Yqi x c ev rec eq_refl Px)Sx BelowSp High).
Qed.
End QbrP.

Module QbrQ.
Import Qb9D QlK QcB QdE.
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
Import QXd QbU9 QGb Qjg QIF QhF QbZI QbZ2 QbZJ QDf QbMb Qw3 QbTC QbYz QvS Qqp QbZO QbZZ QbNV QbTk QbTl QbYu QbZH QbTr QbUU QbTU QbTs QbNE QbZc QbZd QDI QbNA QbEh Qtz QbTD Qiz Qar QY QT Qah QU QT7 QeZ Qd3 FirstDirectRows QRu Qvz QayS QayR Qan QrP QaJ Qap QaF QwN Qh3 QaC Qawt QaU QdH QQ Qbm QsN QnT Q47 Qab Qai QaE Qcg Qaf Qc1 QJ QaV Qcd QeI Qac Qag Qiu Qaa Q8O QN QGL Qa2 QG Qat Qaz Qby Qgy Qd0 Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QaF QbrL QbrO Qgn QbZe.

Theorem Yh81 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys YA s ->
lower<=clock(snd(evaluate(main,sys))) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
Yga s tx ->YbW s bs tx ->
YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)Yee=Some(ValWord kb) ->
Yq4 ev cm kb ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
(w2n target+27<=w2n bs+80 \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)) ->Ya9 start ws ->w2n pl+64<=w2n ws ->Ycd s ws bs ->Ykl pl bs msg cache ->
YbF s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence items cache ->
Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->
eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->
YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL KeyGap After O BA LowFloor Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YGW input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YE5;constructor]. }
destruct(YGG start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yee=Some(ValWord kb0)).
{ rewrite(proj2(Yak _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(Yh7t main sys s t ev rec Path Fetch Ms Fr Gap _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yy _)Eq:Yy h=Yy s)as Data.
pose proof(YoB s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ywj s h ev rec Data Live)as Stack.
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:Ybr h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(Ykc input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yee=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(ArgsKeys:forall x,Yl x=Yl s ->Ybr h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
YbW x bs tx ->account_key_phase true x tx target/\YeS x bs target).
{ intros x Ex Gx Ix;destruct Position as[Early|Hi].
- exact(YgVo x bs pl rows n bo arr tx log builder msg fence first target
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx)
(proj2(proj1(proj2 Gx)))Ix Early).
- split;left;[exact(conj(proj1 Ix)Hi)|exact(conj(proj2 Ix)Hi)]. }
pose proof(proj2(ArgsKeys h Eq Gh(YdM s h bs tx Eq Reads)))as BlockKey.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Top;lia).
assert(RoomSk:w2n(YE bs)+52<=scratchStart)
by(change(w2n Yz)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base&cap&sp&_&_&Sp&LeSp&_).
refine(Yh7z h y ev rec r lower kb bs sp Sp Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(Yac _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros watch High Level;assert(BelowSp:w2n sp<=w2n watch)by lia.
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(YgK1 h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)
as(_&_&c&d&Tables).
split;[exact(Yfyk x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))Fr Px Tables(Sk _ _(Yac _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YwC)as ->.
destruct Tables as(Rx&_&Links).
pose proof(YhH x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YfaN(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px)Fr Links(Sk _ _(Yac _ _ _ _ At))Order Call watch High).
- destruct(YgK2 h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YVj h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At)as T.
destruct(YLO x target args p ls rt(Yc2 _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.

set(c:=set_locals ls(dec_clock x))in*.
split.
+exact(YgIv input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)
Fr(Yqi x c ev rec eq_refl Px)
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(Ycn h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(Yif x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+exact(YgV2 input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)
Sx High BelowSp
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(Ycn h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(Yif x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
-
assert(Ix:YbW x bs tx).
{ destruct(YMM h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgKN h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache YoM u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Ch Gh Rh(YdM s h bs tx Eq Reads)Visit Called)as(_&_&Iu).
apply(YdM end0 x bs tx Close).
exact(proj2(YgVN input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target YoM read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh(YAA pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
exact(YgVO input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep PW(Yom s h ws bs Eq Placed)
Loc Position Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(YgVv input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep
Position PW(Yom s h ws bs Eq Placed)Loc(proj2(Ygy s h tx msg Eq)Marks)Gh Rh
(YdM s h bs tx Eq Reads)Eval End At Here)as(Gx&Rx&Ix&_).
destruct(YRV h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At Here En)
as(-> &Addr&KeyArg).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Ycn h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcN x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
assert(Pair:account_key_phase true c tx target/\YeS c bs target).
{ pose proof(YdM x c bs tx eq_refl Ix)as Ic.
destruct Position as[Early|Hi].
- exact(YgVo c bs pl rows n bo arr tx log builder msg fence first target
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c Gc)
(proj2(proj1(proj2 Gc)))Ic Early).
- split;left;[exact(conj(proj1 Ic)Hi)|exact(conj(proj2 Ic)Hi)]. }
destruct Pair as(Phase&Block).
destruct(YgVP input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys(Yn _ _ _ _ _ _ Body Visit)U P Gc(YCV c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib HandlerNib Phase Block Addr KeyArg Call Bound)
as(mid&lastWrite&WidthQuery&KeepQuery&KeepWord&Mm&Gm&Rm&Target&KeyM&Outer&Tail&Exit).
destruct(YgJO h mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)
as(en&fin&hp0&outer&registry&count&WidthLookup&Frame&Me&Ge&Re&A&K&T&Selected&Update&Finish).
destruct(YgVW en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After
ltac:(destruct Position;[left;lia|now right])A K T
(WidthLookup(WidthQuery(YgIw x args ls rt(Yc2 _ _ _ _(proj1 Mh)At)En)))Fr
(Yqi mid en ev rec Frame(KeepQuery ev rec Fr(Yqi x c ev rec eq_refl Px)))Update)as(St&Words).
split;[exact(Yqi fin z ev rec(eq_trans Exit Finish)St)|].
rewrite(f_equal(@memory 64 _) (eq_trans Exit Finish):memory z=memory fin), (Words watch High).
rewrite(f_equal(@memory 64 _)Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High).
Qed.
End QbrQ.

Module QbrR.
Import QlK QcB QdE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRl Qnp Qo3 Qi4 Qga QbRt QCN Qn2 Qdg Qar QY Qke QgA Qj8 Qb3 Qan Qff QaJ Qc4 QaX Qbe Qb4 Qak QbY QaF Qn5 QcO QbB Qa4 QQ QbT QaL QbP Qcm Qbm Qab Qai QaE QnH QJ Qac Qag Qaa QUl QN QG Qat Qgn Qav.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque Yzz.

Import SourceSemantics.
Import ListNotations.


Import QT QbM.

Import QoP QbrC QsA Qbr4 Qhh QkP QbVy Qm5 QwN Qpd Qee.

Import QbrD QbrK Qx2 QbVi QvS Qqp Qtz QIF QbZ2 QbrP Qbh2 QbrQ QbZe QbYu Qd3 QT7 QZ Qap QDf Qd0 Qaz QaC QdH QeI Qau.
Section Boundary.
Context(start head:state 64 HostMemory.HostMemory) (cut:N)
(bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.


Definition Yh82(x:state 64 HostMemory.HostMemory):Prop:=
Yga x tx/\
(exists cell dir floor packet stop,
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\
w2n log<=floor) /\
exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)Yee=Some(ValWord kb) /\
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb.

Definition Yh83:Prop:=
forall x y,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
clock y=cut+1 ->YbR start x ->Y8 x ->
forall base credit,YCE x base credit ->credit<=30000002 ->
forall j,source_work YI YV(dec_clock x)=Some j ->
YgGQ(dec_clock x)y j bs tx ->
(forall pc,eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock x))pc)Yaq<>Some(ValWord(n2w 71))) \/
YbS(dec_clock x)y j ->
( (forall pc,eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock x))pc)Yaq<>Some(ValWord(n2w 85))) \/
YbS(dec_clock x)y j) ->
YBs y base/\YEx x y credit.

Theorem Yh84 input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->
Ybc start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=cut ->YA1 start head bs pl rows n bo arr tx log buf address msg fence first lo(cut+1) ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->cut+1<clock x ->Yh7e bs tx msg fence first x/\Yh82 x) ->
Yh83 ->Yh7f start head cut bs tx.
Proof.
intros D Equal main M Sys Path TimeSys Sponge Nib PL Before KeyGap After O BA U P Le Earlier Targets Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending NoSelf.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending NoSelf)as Other.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&W&Bad)];[apply Other;now right|].
destruct(classical_dec(eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(n2w 85))))as[F85|No].
2:{ apply Other;left;intros p E;rewrite Pc in E;injection E as<-;exact No. }
rewrite Fetch in F85;rename F85 into Code.
pose proof(Yck head x Prefix)as Loop.
pose proof(Yn _ _ _ _ _ _ Path Loop)as Visit.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeQ x On)as(w&G&Pos&Tick).
destruct(Earlier x Prefix On ltac:(lia))as(_&_&Joint).
destruct(Targets x Prefix On ltac:(lia))as((_&TargetsX) &Marks& (cell&dir&floor&packet&stop&Gx&Low) &kb&Kpl&KeyX&Layout).
refine(Yh7r start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call _.
destruct(Ypn bs pl rows n bo arr tx log builder msg fence first(dec_clock x)en Frame Joint)
as(Ix& (child&r&aa&ak&Fr&Small&Gap&St&L) &_).
pose proof(proj1 Live)as(E&R&_).
unfold YF in E.
pose proof St as(E' &R' &_).
rewrite<-(f_equal(@globals 64 _)Frame:globals en=globals x)in E,R;unfold YF in E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(TargetsX ev(proj1(proj1 Live)))as(cm&target&Ptr&Tgt&TK&Place).
assert(Safe:Yq4 ev cm kb).
{ pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo;change(w2n hp<=scratchStart)in Hi.
destruct Place as[->|High];unfold Yq4;[rewrite Yq by(pose proof(w2n_lt hp);lia)|];lia. }
assert(Mem:memory en=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(Key:YcL bs target \/Ycb en bs tx msg fence first target).
{ destruct TK as[A|A];[now left|right].
refine(YRA x en bs tx msg fence first target _ A).
apply(Yuy x x en _ _ _ _ _ Frame);intros owns H;exists owns;auto. }
pose proof(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick))Inside)as Hit.
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Frame Gx)as Ge.
pose proof(proj2(Ygy x en tx msg Frame)Marks)as Me.
pose proof(proj2(proj2(proj1 Ix)))as Reads.
pose proof(Yjb start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Frame Layout)
as(ws&cache&items&Work0&PW&Placed&Location&Init&Sep&Rows).
assert(Align:Yh4 en ev rec).
{ change(Yh4(Yl en)ev rec);rewrite Frame;exact(conj Live Aligned). }
rewrite<-(f_equal(@globals 64 _)Frame:globals en=globals x)in KeyX.
unfold Yj in Ptr,Tgt;rewrite<-Mem in Ptr,Tgt.
pose proof(Qau.Yae guestAst _ s0 D)as Base.
pose proof(eq_trans Fe Code)as Fee.
rewrite Equal in M,Sys,U,P,Nib,Work0.
pose proof(Ykc input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct Key as[Position|Position];split.
- exact(Yh81 input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache D M Base Sys Hit TimeSys U P Sponge Nib OriginHead Kpl PL KeyGap After O BA Low
Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call).
- intros watch High Top0 Level Hand;exact(proj2(YgVx input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache watch D M Base Sys Hit TimeSys U P Sponge Nib OriginHead Kpl PL KeyGap After O BA Low
Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call High Top0 Level Hand)).
- exact(Yh80 input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache D M Base Sys Hit TimeSys U P Sponge Nib Kpl PL KeyGap After O BA Low
Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call).
- intros watch High Top0 Level Hand;exact(proj2(Ygoo input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache watch D M Base Sys Hit TimeSys U P Sponge Nib Kpl PL KeyGap After O BA Low
Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call High Top0 Level Hand)).
Qed.
End Boundary.
End QbrR.

Module QbrS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRl Qnp Qo3 Qi4 Qga QbRt QCN Qn2 Qdg Qar QY Qke QgA Qj8 Qb3 Qan Qff QaJ Qc4 QaX Qbe Qb4 Qak QbY QaF Qn5 QcO QbB Qa4 QQ QbT QaL QbP Qcm Qbm Qab Qai QaE QnH QJ Qac Qag Qaa QUl QN QG Qat Qgn Qav.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque Yzz.

Import SourceSemantics.
Import ListNotations.


Import QT QbM.

Import QoP QbrC QsA Qbr4 Qhh QkP QbVy Qm5 QwN Qpd Qee.

Import QbrD Qhl Qrf QbrR QbrE Qd0 Qaz QaC.
Section Funding.
Context(start head:state 64 HostMemory.HostMemory)
(bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.
Let Earlier:=YA1 start head bs pl rows n bo arr tx log buf address msg fence first lo.

Definition Yh85(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=
forall cut,lower<=cut ->Earlier cut ->YqX head cut ->
Yh7h start head bs pl rows n bo arr tx log buf msg fence first Extra cut/\
(Yh7h start head bs pl rows n bo arr tx log buf msg fence first Extra cut ->
(forall prev,cut=prev+1 ->lower<=prev ->Yh83 start head prev bs tx) /\
Yh7P start head cut bs pl rows n bo arr tx log buf address msg fence first lo/\
Yh7N bs pl rows n bo arr tx log builder msg fence first head cut).

Theorem Yh86(Extra:state 64 HostMemory.HostMemory->Prop)lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->
Ybc start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall z,Extra z ->Yh82 start head bs pl rows n bo arr tx log buf address msg fence first lo z) ->
Yh85 Extra lower ->
Yh7T start head bs pl rows n bo arr tx log buf address msg fence first lo lower.
Proof.
intros D Equal main M Sys Path TimeSys Sponge Nib PL Before KeyGap After O BA U P Extract Steps.
refine(Yh7j start head bs pl rows n bo arr tx log buf address msg fence first lo
Extra lower input ctxt s0 k sys D Equal M Sys Path TimeSys ltac:(lia)U P _).
intros cut Le Prev Past.
destruct(Steps cut Le Prev Past)as(Heads&Next).
split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Meter&Rest);split;[|exact Rest].
intros prev Eq Bound;subst cut.
refine(Yh84 start head prev bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower D Equal M Sys Path TimeSys Sponge Nib PL Before KeyGap After O BA U P Bound Prev _
(Meter prev eq_refl Bound)).
intros x Pr On Time;destruct(Heads x Pr On Time)as(X&T&_).
exact(conj T(Extract x X)).
Qed.
End Funding.
End QbrS.

Module QbrT.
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

Import Qnp QbrI QbXH QpV Qga QvS Qqp Qbfr QUF Qdg QY QhB Qfb Qcx QmT Qc4 QaX Qbe QaC Qa4 QQ QbP Qcu QJ Qac QN Qgn Qh0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbrJ QbrR Qbr4 Qok Q6d QsA Qn2 Qtq Qo3 QbB Qcm Qat QaE Qb4 Qak QaJ Qbm Qav QaF Qcu Qi5.
Import ListNotations.
Import QbrS QbrE Qhl Qar QcO Qaa.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yg1 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).


Definition Yh87(x:S):Prop:=
(forall mid ep en z result child rec p r kind m tail,
reached YV(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep YkW=Some(ValWord(n2w 0)) ->
reached Ybv mid YfL ep ->Yl en=Yl ep ->
reached YfL ep Qcx.finish_body en ->mapped en ->G en ->Yj4 x en ->
Yry x en child rec p r kind m tail ->
evaluate(Qcx.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
YH1 en z p r bs tx msg fence first/\Yj z p 32=Yj en p 32/\
spendable z p<=spendable en p+spendable en child).

Definition Yh88:list N:=[240;241;242;244;245;250;255].

Definition Yh89 cut:Prop:=
(forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->clock y=cut+1 ->
YlJ x ->YbS(dec_clock x)y j ->Yh87 x) /\
(forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->clock y=cut+1 ->
YbR start x ->Y8 x ->
forall base credit,YCE x base credit ->credit<=30000002 ->
source_work YI YV(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->
forall pc(b:word 8),eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->
~Yuc(dec_clock x)b ->~YtV(dec_clock x)b ->List.In(w2n b)Yh88 ->
YBs y base/\YEx x y credit).

Theorem Yh8A cut:
w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
YA1 start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (cut+1) ->
Yh7P start head(cut+1)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->cut+1<clock x ->
mapped x/\G x/\Yfy x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)) ->
(forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->clock y=cut+1 ->
YlJ x ->YbS(dec_clock x)y j ->Yh87 x) ->
(forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->clock y=cut+1 ->
YbR start x ->Y8 x ->
forall base credit,YCE x base credit ->credit<=30000002 ->
source_work YI YV(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->
forall pc(b:word 8),eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->
~Yuc(dec_clock x)b ->~YtV(dec_clock x)b ->List.In(w2n b)Yh88 ->
YBs y base/\YEx x y credit) ->
Yh83 start head cut bs tx.
Proof.
intros Fit Small Before After Low Addr Earlier Pack Heads Finish Writers x y Pr On Run Next Time Bank Arena base credit Meter Cap j Work Pending NoSelf NoStore.
destruct Pending as[Clean|(NC&pc&b&Pc&Fetch&NE&NS&Bytes&_)].
- destruct(YeQ x On)as(w&Guard&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Earlier x Pr On ltac:(lia))as(Sep&_).
assert(Paid:YlJ x)by(exists base,credit;auto).
pose proof(proj2(Pack x y j Pr On Run Next Time Paid
(YVe start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x Sep)
Bank Work(or_introl Clean)(fun H=>proj1 H Clean)(fun H=>proj1 H Clean)))as By.
destruct(Heads x Pr On ltac:(lia))as(M&Gx& (_&Active) &_).
assert(L:Live x).
{ destruct Bank as(ev&rec&tail&root&stack& ((E&_) &_) &_).
destruct(Active ev E)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
exact(Yh7q start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x y base credit j M Gx L Fit Small Before After Low Addr Bank By Meter Run Next Clean
(Finish x y j Pr On Run Next Time Paid Clean)).
- refine(Writers x y j Pr On Run Next Time Bank Arena base credit Meter Cap Work NC pc b Pc Fetch NE NS _).
destruct NoSelf as[Self|C];[|contradiction].
destruct NoStore as[Store|C];[|contradiction].
destruct Bytes as[A|[A|Rest]];[exfalso;apply(Self pc Pc)|exfalso;apply(Store pc Pc)|exact Rest];
rewrite Fetch;unfold w2w;now rewrite<-A.
Qed.
Definition Yh8B(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=
forall cut,lower<=cut ->YA1 start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cut ->YqX head cut ->
Yh7h start head bs pl rows n bo arr tx log buf msg fence first Extra cut/\
(Yh7h start head bs pl rows n bo arr tx log buf msg fence first Extra cut ->
(forall prev,cut=prev+1 ->lower<=prev ->Yh89 prev) /\
Yh7P start head cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\
Yh7N bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head cut).


Theorem Yh8C(Extra:S->Prop)lower:
w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
(forall x,QbB.driver_prefix head x ->Extra x ->
mapped x/\G x/\Yfy x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)) ->
Yh8B Extra lower ->
Yh85 start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Extra lower.
Proof.
intros Fit Small Before After Low Addr Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads&Next);split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Meter&Pack&Read);split;[|exact(conj Pack Read)].
intros prev Eq Bound;subst cut.
destruct(Meter prev eq_refl Bound)as(Finish&Writers).
refine(Yh8A prev Fit Small Before After Low Addr Earlier Pack _ Finish Writers).
intros x Pr On Time;exact(Extract x Pr(proj1(Heads x Pr On Time))).
Qed.
End Cleanup.
End QbrT.

Module QbrU.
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

Import Qbg QhY QDo QbHU QbrM Qiz QY QT Qce QAT QZ Qap QaG QbU QaF Qh3 QaU QxS Qbq QAA QpP QQ QbT Qe8 Qab QjR QdW Qao QJ Qac Qag Qkw QhT QN Qa2 Qba Qgn QeV Qam.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Lemma Yh8D {F}(h x z:state 64 F)ev q r watch:
code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->
YOe q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaW r ->watch<>(ev+n2w 104)%w ->memory z watch=memory x watch.
Proof.
intros C Ev(Lo&Hi&_)Check At Run Flow Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ylx(fun _=>false)q=true).
{ destruct q;cbn[Ysu]in Check;try discriminate Check;
cbn[Qag.Ylx Qac.Ylx];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Yf5 _ NoCalls q Read x z r(Yc2 _ _ _ _ C At)Run)as Eq.
unfold spendable,Ybi,Yj;now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with Yvn _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAb _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run))).
destruct In as[<-|[]];exact Away.
Qed.

Lemma frame_credit {F}(x z:state 64 F)ev f args body ls rt o:
mapped x ->YH ev ->YF x ev ->
Ydr(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f=true ->
QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(o,z) ->
Yaf o ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Ev Name En Run Flow.
pose proof(proj1 M)as C.
apply Ymc in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En QAT.YeXf)as ->.
set(en:=set_locals ls(dec_clock x))in*;change(spendable z ev<=spendable en ev).
destruct o as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+destruct(YCi en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Sp).
destruct(YEq en z ev sp rv Ev Sp Run)as(_&_&Words).
unfold spendable,Ybi,Yj;rewrite !Words by(intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate);reflexivity.
+pose proof(YOG en z tag exn C Run)as Eq.
unfold spendable,Ybi,Yj;now rewrite(f_equal fst Eq:memory z=memory en).
- exact(Yfgx x z ev args body ls rt o M Fr Ev En Run Flow).
- assert(D:FLOOKUP Yi(strlit "pc_add")=Some([(strlit "n",One)],(Yh guestFn_pc_add,One)))by(vm_compute;reflexivity).
assert(Q:YeH(strlit "pc_add")=true)by(vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Q En Run Flow)as(v& ->).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En D)as ->.
set(en:=set_locals ls(dec_clock x))in*;change(spendable z ev<=spendable en ev).
unfold spendable,Ybi,Yj;rewrite !(fun i I J=>proj1(YaT1 en z ev v i I J Ev Run))by(change(dimword 64)with 18446744073709551616;lia);reflexivity.
- exact(Yh7v x z ev _ args body ls rt o M Fr Ev(or_introl eq_refl)En Run Flow).
- exact(Yh7v x z ev _ args body ls rt o M Fr Ev(or_intror eq_refl)En Run Flow).
Qed.

Theorem Yh8E {F}(h t:state 64 F)ev r lower:
mapped h ->YF h ev ->YH ev ->
(forall site f args x body ls rt v z,List.In f YMe ->
lreach opcode h site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall i,i=64 \/i=192 ->Yj z ev i=Yj x ev i) ->
evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->spendable t ev<=spendable h ev.
Proof.
intros M Ev Fr Write Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvP L))Ev). }
refine(YEc opcode h(fun u=>spendable u ev<=spendable h ev)YOe YCt M _ _ _ destruct_checked r t(N.le_refl _)Run _).
- intros x y _ Eq _ _;unfold spendable,Ybi,Yj;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
refine(N.le_trans _ _ _ _ Px).
pose proof(proj1 M)as C.
specialize(Active q x L).
assert(Keep:forall i,i=64 \/i=192 ->Yj z ev i=Yj x ev i).
{ intros i I;apply(Yh8D h x z ev q o _ C Active Fr Check L Body Flow).
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct I as[->| ->];discriminate. }
rewrite(YML x z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
refine(N.le_trans _ _ _ _ Px).
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YCt in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(YbQ 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
unfold spendable,Ybi,Yj;rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
+exact(frame_credit x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow).
+apply bool_decide_spec in Mask;subst f.
destruct En as(vs&_&Look&_);set(en:=set_locals ls(dec_clock x))in*.
destruct o as[[| | | |v|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;rewrite(proj1 Mx)in Look.
exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs body ls rt Look en z ex(proj1 Mx)Body). }
assert(D:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall i,i=64 \/i=192 ->Yj z ev i=Yj en ev i).
{ intros i I;unfold Yj;apply(proj2(YwW en z ev v(proj1 Mx)(Active site x L)ltac:(lia)Body));rewrite Yq by lia;lia. }
rewrite(YML en z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
+apply Ymc in W.
pose proof((proj1(List.forallb_forall _ _))YgRQ f W)as Quiet.
destruct(YcF _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
pose proof(Write site f args x body ls rt v z W L Here En Body ltac:(lia))as Keep.
rewrite(YML x z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
- destruct r;exact Good||contradiction.
Qed.
End QbrU.

Module QbrV.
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
Import Qjl QjA QbYM QDo QbrU QbXh QbhO QB2 QbhH QbXY QbYx QbYI QbYm QbXZ Qb7z QHK QbhU QbhQ QbhP QbhS Qef QbYl Qb6 QHg QbhV Qx2 Qtz Qiz Qar QY QT QU Qus Qau Qan QaJ QZ QfN QaF Qaj Qm5 QgL QaU QQ QbT Qa8 QbP QnT Qab Qai Qao QJ Qac Qaa QN QdF Qa2 QG Qgn Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Lemma Yh8F input ctxt initial k main start(h o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
reached main start YA o ->Yl h=Yl o ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
lower<=clock(snd(evaluate(main,start))) ->
forall p,w2n ev<=w2n p ->scratchStart<=w2n p/\w2n ev<=w2n p/\
forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->
YSj q x p.
Proof.
intros D boot Sys Hit U P Site Eq(N& ((Exec&Packet&Bank&Slot) &_) &_)Time p Above.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)
(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(YA,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya6 _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(YyG boot o lower M(Yae _ _ _ D)U P
(Yn _ _ _ _ _ _ Sys Site)Cut)as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Ord&_).
destruct Exec as(_& (base&cap&top&_&_&T&Le&_) &_).
rewrite Sp in T;injection T as<-.
destruct(YaM _ _ _ N)as(((Pf&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
assert(Hi:scratchStart<=w2n p)by lia.
assert(Below:w2n sp<=w2n p)by lia.
split;[exact Hi|split;[exact Above|]].
apply(YgRa input ctxt initial k h p lower D U P(Yn _ _ _ _ _ _ Sys Hit)Hi).
rewrite(f_equal(@globals 64 _)Eq:globals h=globals o);exists fp,sp;auto.
Qed.

Theorem Yh8G input ctxt initial k main start(o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA o ->eval o Yaq=Some(ValWord(n2w 255)) ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
YcB bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yaj bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
Ybu o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl o ->
List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p) ->
forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl o ->
List.In f YMe ->lreach opcode h site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal Last.
destruct(YaM _ _ _(proj1 Bo))as((Fr&Gap&_) &_).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(Yh8F input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Site Eq Bo Time addr Watch)as(High&Place&Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Yf6 o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|Other]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YgUf y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(Yf6 o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call)as(_&Frame&Keep).
exact(Keep addr High).
- destruct(YST h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yim x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:Yd5 y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(YoN y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(YfZ y bs tx _(proj2(proj2 Ty))Mode)as(Tx&Bl).
exact(YgUh y z v addr _ bs pl rows n bo arr tx log builder msg fence first
Mx(proj1 Ty)Tx eq_refl High Safe Call).
- destruct(YgpA input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yim x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
exact(YgpQ input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)Mx Tc key
(YgK x c bs tx msg fence first key(Ya1 x c bs tx msg fence first eq_refl)Key)
eq_refl High Safe Call).
- destruct(YgpP input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(Keep addr High Safe).
- exact(Last h site f args x body ls rt v z Hit Eq Other At Here En Call Bound addr Watch).
Qed.

Theorem Yh8H input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yru msg tx s ->Yga s tx ->
YjH s bs tx msg fence first ev ->
forall h t r,reached main start opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->
spendable t ev<=spendable h ev/\Yj t ev 32=Yj h ev 32.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log.
destruct(Y7d base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f YMe ->lreach opcode h site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(Yh8G input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Yct s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YJv input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YCw h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFK s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgUz input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first site args body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header
(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(YgpY input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>YZN input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgTz s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
split.
2:{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 32)%w=w2n ev+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
refine(Ygpe h t ev r lower(ev+n2w 32)%w(path_mapped _ _ _ _ M Hit)Eh Fr _ ltac:(lia)_ Run Flow Bound).
- intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L(ev+n2w 32)%w ltac:(lia)). }
refine(Yh8E h t ev r lower(path_mapped _ _ _ _ M Hit)Eh Fr _ Run Flow Bound).
intros site f args x body ls rt v z Name At Here En Call L i I.
apply(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L).
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbrV.

Module QbrW.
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
Import QjA QbrV Qbr6 QbXI Qb7z QbhU Qbha Qef QHg Qx2 Qtz Qar QY QT QgA Qan QaJ QZ QaF QQ Qa8 QbP Qab Qai QJ QaV Qac QN QG Qgn.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Theorem Yh8I input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yru msg tx s ->Yga s tx ->
YjH s bs tx msg fence first ev ->
evaluate(YA,s)=(None,t) ->
(YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\spendable t ev<=spendable s ev) /\
Yj t ev 32=Yj s ev 32/\Yeb s t ev rec.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run.
pose proof(Yh8H input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log)as Pay.
pose proof(proj1(proj1(proj1(proj1(proj2 B)))))as St.
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
split.
- refine(Yh7Y 255(or_intror(or_introl eq_refl))main start s t ev rec St Site Fetch Ms Fr Gap _ Run).
intros h y r Hit Eq Eval Good.
change(reached main start(Yh guestFn_op_selfdestruct)h)in Hit.
change(evaluate((Yh guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Hit))as End;rewrite Eval in End.
change(spendable y ev<=spendable(Yl s)ev);rewrite<-Eq;exact(proj1(Pay h y r Hit Eq Eval Good End)).
- split.
+refine(proj2(YgQt 255(or_intror(or_introl eq_refl))main start s t ev rec(ev+n2w 32)%w St Site Fetch Ms Fr Gap _ _ Run)).
*pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split;[intros i I E;cbn[List.In]in I|intro E];apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia.
*intros h y r Hit Eq Eval Good.
change(reached main start(Yh guestFn_op_selfdestruct)h)in Hit.
change(evaluate((Yh guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Hit))as End;rewrite Eval in End.
change(Yj y ev 32=Yj(Yl s)ev 32);rewrite<-Eq;exact(proj2(Pay h y r Hit Eq Eval Good End)).
+destruct(Ygpp input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run)as(_&_&_&Saved).
destruct(Ygpb input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run)as(_&_&_&High).
intros p([(i&I& ->)|Hi] &Diff).
*apply Saved;split;[left;exists i;split;[lia|reflexivity]|exact Diff].
*exact(High p Hi).
Qed.
End QbrW.

Module Q6Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRl Qnp Qga QbRt Qdg QY QgA Qb3 Qff QaJ Qc4 QaX Qbe Qb4 Qak QbY QaF QbM Qa4 QQ QbT QbP Qcm Qbm Qab QaE QnH QJ Qac QUl QN QG Qat Qgn Qav.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque Yzz.

Import SourceSemantics.
Import ListNotations.

Lemma Yh8J {F}(start s t:state 64 F)base credit j pc(b:word 8):
mapped start ->reached QG.entry_call start Yca s ->
Yao Yar s=true ->evaluate(YV,dec_clock s)=(None,t) ->
YbR start s ->Y8 s ->YCE s base credit ->credit<=30000002 ->
source_work YI YV(dec_clock s)=Some j ->~YbS(dec_clock s)t j ->
eval(dec_clock s)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock s))pc)Yaq=Some(ValWord(w2w b)) ->
(forall en u root stack ev rec tail,
reached QG.entry_call start YA en ->reached YV(dec_clock s)YA en ->Yad s ev ->Yl en=Yl s ->
clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->YaK s ev rec tail ->
Yay s ev rec ->Ydy s ev ->
eval en Yaq=Some(ValWord(w2w b)) ->evaluate(YA,en)=(None,u) ->
(YF u ev/\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\
spendable u ev<=spendable en ev) /\
Yj u ev 32=Yj en ev 32/\Yeb en u ev rec) ->YBs t base/\YEx s t credit.
Proof.
intros M At On Run(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_)Arena Meter Limit Work NC Pc Fetch Rule.
destruct(YeQ s On)as(w&G&Pos&Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YV(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(YlR _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct(YnJ(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:Ydy s ev).
{ destruct Meter as(_&e&r&A&_&L&_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
set(en:=Ybm(Ya5(dec_clock s))pc)in*.
pose proof(YlR _ _(dec_clock s)t j pc(proj1 Ms)(reached_root _ _)Run Work NC Pc)as LocalSite.
pose proof(Ya6 _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
destruct(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest(conj E(conj R Spill))Live Aligned Fetch Call)as((Eu&Ru&Pay) &Len&Watch).
assert(Et:YF t ev)by(unfold YF;now rewrite(f_equal(@globals 64 _)End:globals t=globals u)).
assert(Rt:FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec))
by(now rewrite(f_equal(@globals 64 _)End:globals t=globals u)).
assert(Obs:Yeb s t ev rec).
{ intros a H;rewrite(f_equal(@memory 64 _)End:memory t=memory u);exact(Watch a H). }
split.
- refine(YgDF s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(YrQ s t ev Aligned);rewrite(f_equal(@memory 64 _)End:memory t=memory u).
exact Len.
- intros _ _ _ _ _.
destruct(YHZ(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(YgDq s t ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)_(proj1 Meter)).
change(spendable(Yl t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.
End Q6Y.

Module QbrX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qqp Qdg QbY QaF QbP Qqi Qbn QN Qjv Qba Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import ListNotations.

Lemma Yh8K {F}(start s en:state 64 F)child top tail:
YbR start s ->YaK s child top tail ->
scratchStart<=w2n top ->Yj4 s en ->
YaK en child top tail/\Yjf child top tail.
Proof.
intros(c&r&frames&root&stack&Live&Nest&Ch&_)Current Lo(High&Keys&_).
pose proof Current as(E&R&Chain).
pose proof(proj1 Live)as(V&C&_);unfold YF in V,E.
rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
pose proof(Yls s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
pose proof(proj1(YaM _ _ _ Nest))as Geo.
split;[|exact Geo].
destruct Current as(Act&Cur&Old).
split;[rewrite Keys by(cbn;tauto);exact Act|split;[rewrite Keys by(cbn;tauto);exact Cur|]].
change(w2n Yz)with scratchStart in High.
refine(Yaxa s en _ _ _ _ Old _ High).
intros f I;exact(proj2(YbTx _ _ _ _ Geo Lo f I)).
Qed.
End QbrX.

Module QbrY.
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
Import QFZ QY QT QU QZ Qap QaF QQ Qrj QN Qba Qgn QFR Qa6.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.

Lemma Yh8L {F}(s t:state 64 F)ev:
mapped s ->YH ev ->YF s ev ->evaluate(Ypu,s)=(None,t) ->
spendable t ev<=spendable s ev.
Proof.
intros M Fr Ev Run.
rewrite evaluate_eqn in Run;cbn[Ypu evaluate_body]in Run.
destruct(eval s _)as[[[w]|v|k i]|];try discriminate Run.
destruct(negb _)eqn:B in Run.
2:{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;reflexivity. }
assert(Fn:FLOOKUP(code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YVp s t _ _(panLang.Const(n2w 183600)) (n2w 183600)_ Fn eq_refl Run)as(r&z&Body& ->).
set(en:=unary_entry s(strlit "amount")(n2w 183600))in*.
destruct(Yj en ev 64)as[reg]eqn:R;destruct(Yj en ev 72)as[bank]eqn:K;destruct(Yj en ev 192)as[spill]eqn:S.
exact(Yay7 en z ev reg bank spill(n2w 183600)r(proj1 M)Ev eq_refl
(YaMg en ev M Fr)(conj R(conj K S))Body).
Qed.

Lemma Yh8M {F}(s t u:state 64 F)parent child:
mapped s ->YH parent ->YF s parent ->Ya s(strlit "child")child ->
w2n child+280<=w2n parent ->evaluate(YUj,s)=(None,t) ->
evaluate(Ypu,t)=(None,u) ->spendable u parent<=spendable s parent+spendable s child.
Proof.
intros M Fr Ev Kid Gap E Refund.
pose proof(YQ _ _ _ _ E M)as Mt.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:YaLI parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Fn:FLOOKUP(code s)(strlit "incorporate_child_on_error")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_error,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YVp s t _ _(Var Local(strlit "child"))child _ Fn Kid E)as(r&z&B& ->).
set(en:=unary_entry s(strlit "child")child)in*.
assert(K:Ya en(strlit "child")child)by reflexivity.
destruct(YaLJ en z parent child r Ev K Sep B)as(Gl&Add&Keep).
assert(Ez:YF z parent)by(unfold YF;rewrite Gl;exact Ev).
refine(N.le_trans _ _ _(Yh8L(set_locals(locals s)z)u parent Mt Fr Ez Refund)_).
change(spendable z parent<=spendable en parent+spendable en child).
destruct(Add 64(or_introl eq_refl))as(p&c&P&C&T).
assert(S:Ybi z parent 192=Ybi en parent 192).
{ unfold Ybi,Yj;rewrite Keep;[reflexivity|intros i I];intro Eq;apply(proj1(Qa6.Ydn parent 192 i ltac:(vm_compute;reflexivity)ltac:(destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)))in Eq;destruct I as[<-|[<-|[<-|[]]]];discriminate Eq. }
unfold spendable;rewrite S.
assert(L:Ybi z parent 64<=Ybi en parent 64+Ybi en child 64)by(unfold Ybi;rewrite T,P,C;apply Yaxp).
lia.
Qed.
End QbrY.

Module QbrZ.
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
Import Qeo Q83 Qbi9 Qar Qgl QY QT QyU QBj QvX QZ Qap QaF Qn5 QaU Qa1 QQ QWN Qxx QdL Qd4 Qrj Qcg QJ Qy3 QbDZ Qkr QN Qba Qgn QRh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yh8N(s t:S)ev rec r:
mapped s ->YH ev ->YF s ev ->Ygq s ev ->
w2n rec+104<=w2n ev ->Yk8 s ev rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->
forall i,i=32 \/i=64 \/i=192 ->Yj t ev i=Yj s ev i.
Proof.
intros M Fr Ev(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Rest)
Bound(Fit&Side)Width Run Flow i Small.
specialize(Side base cap B Cap);unfold Yiq,Ybi in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- unfold Yj;apply(YYb s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)
ltac:(pose proof(w2n_lt ev);lia)Width Run).
+pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
unfold Ylw;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YO3 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq).
unfold Yj;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma Yh8O(s t:S)args ev rec r:
mapped s ->YH ev ->Ya3 s ev rec ->
w2n rec+104<=w2n ev ->Yk8 s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall i,i=32 \/i=64 \/i=192 ->Yj t ev i=Yj s ev i.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Bound Bank Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YCU s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
exact(Yh8N en z ev rec _ M Fr Ev Stack Bound Bank Width Body Logic.I).
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
exact(Yh8N en z ev rec _ M Fr Ev Stack Bound Bank Width Body eq_refl).
Qed.
Section Result.
Context(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).

Theorem Yh8P(s t:S)p ev rec r:
(p=YzQ \/p=Yt3) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yk8 s ev rec ->
Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Yj t ev 32=Yj s ev 32/\spendable t ev=spendable s ev.
Proof.
intros Q M Fr Low Gap Bank Ix Zero Run Flow.
assert(Shape:p=Seq YoF(Yza p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Ypr YoF(Yza p)s t r ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
pose proof(YfTQ s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as Scratch.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Bu:Yk8 u ev rec).
{ apply(Yzf s u ev rec);[|exact Bank].
intros i I;unfold Yj;apply Scratch.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;cbn in I,J;lia);cbn in I,J;lia. }
pose proof(YQ _ _ _ _ SetData M)as Mu.
destruct(Ydgz s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Keep:forall i,i=32 \/i=64 \/i=192 ->Yj t ev i=Yj s ev i).
{ intros i Small;transitivity(Yj u ev i).
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YXD 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YXD 1],u)=(r,t))in Push];
eapply(Yh8O u t _ ev rec r Mu Fr(proj1 Iu)Gap Bu);eassumption.
- unfold Yj;apply Scratch.
+rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[apply Keep;auto|].
unfold spendable,Ybi;rewrite !Keep by auto;reflexivity.
Qed.
End Result.
End QbrZ.

Module Qbra.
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
Import QbrY QbrZ Qbfr QbiB Q83 Qbi9 Qar Qb8 QFZ QY QT QyU QU2 QU QBj QZ Qap QaF QbM Qn5 Qpd QQ Qrj QaE QN Qat Qba Qgn QLD QUD QRh.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.

Theorem Yh8Q(s u t:state 64 HostMemory.HostMemory)child parent previous r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
YeM bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->
YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybg s parent msg ->
mapped u ->Ya u(strlit "child")child ->
Yed u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yad u parent ->Yk8 u parent previous ->
Yj u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(Yjx,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
w2n child+280<=w2n parent ->
YH1 u t parent previous bs tx msg fence first/\
Yj t parent 32=Yj u parent 32/\spendable t parent<=spendable u parent+spendable u child.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow Above.
split.
{ exact(Ygr1 s u t child parent previous r bs pl rows n bo arr tx log buf msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow). }
assert(Valid:Yyd u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(Ypr YhR _ _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(YaN YI YhR u)as(k&W).
destruct(Yf8C s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_&Ja&Ia&Va&High&_).
pose proof(YQ _ _ _ _ Roll M)as Ma.
destruct(Ypr YUj _ _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Ypr Ypu _ _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YnE,a)=(None,c)).
{ unfold YnE;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ydgk a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf7u a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YQ _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.

assert(FC:Yj c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yj c parent i=Yj u parent i).
{ intros i I;unfold Yj;rewrite(YLr a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Word:forall q,scratchStart<=w2n q ->YAM parent q ->memory c q=memory u q).
{ intros q H Away;rewrite(YLr a c parent None(proj1 Ma)Act Account q Away).
rewrite High by exact H;now rewrite Mem. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Bc:Yk8 c parent previous).
{ apply(Yzf u c parent previous);[|exact Bank].
intros i J;unfold Yj;apply Word.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct J as[<-|[<-|[<-|[]]]];destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }

destruct(Yh8P bs pl rows n bo arr tx log builder msg fence first c t YzQ parent previous r
(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC End Flow)as(Len&Pay).
rewrite Len,Pay;split.
{ unfold Yj;apply Word.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
assert(Na:Ya a(strlit "child")child).
{ assert(Fn:FLOOKUP(code u)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YVp u a _ _(Var Local(strlit "child"))child _ Fn Name Roll)as(ret&last&Body& ->);exact Name. }
assert(Keep:forall p,YH p ->spendable a p=spendable u p).
{ intros p(Lo&Hi&_);change(w2n p+280<=2965299200)in Hi.
unfold spendable,Ybi,Yj;rewrite !High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
now rewrite Mem. }
pose proof(Yh8M a b c parent child Ma Fr Act Na Above Merge Refund)as H.
now rewrite(Keep parent Fr),(Keep child Fc)in H.
Qed.
End Qbra.

Module Qbrb.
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

Import QY QyU Qah QU Qce Qpt QvX Qm0 QZ Qap QbU Qbu QaF QJB QQ Qxx Qrj QJ QN Qy8 QRa QbX QcK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(parent prev:word 64).
Context(Gap:w2n prev+104<=w2n parent).
Context(Good:S->Prop).
Context(KeepGood:forall s t, (forall i,List.In i[32;64;192] ->Yj t parent i=Yj s parent i) ->Good s ->Good t).
Lemma Yh8R(s t:S):
YH parent ->mapped s ->(w2n parent)+32<dimword 64 ->YwQ s scratchStart(w2n prev) ->
evaluate(Yr9,s)=(None,t) ->Good s ->Good t.
Proof.
intros Fr M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
pose proof(Ydft s t scratchStart(w2n prev)(proj1 M)ltac:(lia)Range Run)as K.
apply(KeepGood s t);[|exact Gi].
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
intros i I;unfold Yj;apply K;right;destruct I as[<-|[<-|[<-|[]]]];
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Local Example release_writes_checked:Ypk Yi0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yh8S(s t:S)r:
mapped s ->YH parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
evaluate(Yi0,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n parent)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n parent ->memory t a=memory s a).
{ intros a A.
assert(Safe:YeW Yi0 s a).
{ destruct Yax8 as(Calls&Glob&Body).
apply(YBA _ _ _ _ _ _(proj1 M)Ev(YyU _ _ Glob)(Ywf _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YgR Yi0 s a(proj1 M)Safe(Yi0,s)(reached_root _ _)release_writes_checked r t Run). }
apply(KeepGood s t);[|exact Gi].
intros i I;unfold Yj;apply HK;destruct I as[<-|[<-|[<-|[]]]];rewrite Off by lia;lia.
Qed.
Lemma Yh8T root(start s t:S)kind r:
mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yd4 s ->
YH parent ->(w2n parent)+32<dimword 64 ->
(forall p u o,(p=Yjx \/p=Yk0) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u/\(o=None ->YwQ u scratchStart(w2n prev))) ->
evaluate(Yi1,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good t.
Proof.
intros M K NC At Fr End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yi1 in Run;apply(Yawz _ _ _ _ _ _ G)in Run.
pose proof(YbNY _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u/\
(o=None ->YwQ u scratchStart(w2n prev))).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms Yjx u o(or_introl eq_refl)Arm Pick OK)|apply(Arms Yk0 u o(or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-;exact(proj1(Transfer u(Some q)Pick Flow)).

- destruct(Transfer u None Pick(or_introl eq_refl))as(Gu&Imp).
destruct Flow as[->|(exn& ->)].
+exact(Yh8R u t Fr
(YQ _ _ _ _ Pick M)End(Imp eq_refl)Run Gu).
+exfalso;exact(Ymp Yr9 ltac:(unfold Yma;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run).
Qed.

Theorem Yh8U root(start s t:S)kind r:
mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yd4 s ->
YH parent ->YF s parent ->(w2n parent)+32<dimword 64 ->
(forall p u o,(p=Yjx \/p=Yk0) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u/\(o=None ->YwQ u scratchStart(w2n prev))) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(Yd4,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>Yh8T root start s u kind o M K NC At Fr End Arms)as Keep.
change(evaluate(Seq Yi1 Yi0,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yi1,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(Yio Yi1 eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YQ _ _ _ _ Prefix M)as Mu.

assert(Ev:YF u parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(Yi1,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(Yh8S u t _
Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.

End Dispatch.
End Qbrb.

Module Qbrc.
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

Import Qbrb QY QpO Qah QU QUs Qce Qpt QvX Qap QaF QJB QQ Qrj Qac QN QcK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(parent prev:word 64) (Gap:w2n prev+104<=w2n parent) (Good:S->Prop).
Context(KeepGood:forall s t, (forall i,List.In i[32;64;192] ->Yj t parent i=Yj s parent i) ->Good s ->Good t).
Local Lemma good_frame(s t:S):Yl t=Yl s ->Good s ->Good t.
Proof. intros Eq;apply KeepGood;intros;unfold Yj;now rewrite(f_equal(@memory _ _)Eq:memory t=memory s). Qed.
Lemma failed_creation_choice(s t:S)child empty o:
Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yj s child 160<>panSem.Word(n2w 0) ->
(forall x u,Yl x=Yl s ->Ya x(strlit "child")child ->
evaluate(Yjx,x)=(o,u) ->Good u) ->
evaluate(Yi1,s)=(o,t) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s YSM=Some(ValWord(n2w 1)))by(unfold YSM;cbn[eval];rewrite Kind;reflexivity).
let other:=eval cbv delta[Yi1 Yd4]iota beta zeta in(match Yi1 with If _ _ b=>b|_=>panLang.Skip end)in change(evaluate(If YSM YbNm other,s)=(o,t))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(evaluate(YbNm,s)=(o,t))in Body;rewrite(proj1 create_choice_shape)in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
change(eval s(Var Global(strlit "evm_empty")))with(FLOOKUP(globals s)(strlit "evm_empty"))in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals(locals s|+ (strlit "empty",ValWord empty))s)with x in Body.
destruct(evaluate(YbNn,x))as[r v]eqn:Choice;injection Body as<- <-.
assert(Cx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(YkV 160)(panLang.Const(n2w 0)):exp 64).

rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn[evaluate_body]in Choice;fold test in Choice.
assert(Read:exists err,eval x(YkV 160)=Some(ValWord err)).
{ unfold test in Choice;cbn[eval]in Choice;destruct(eval x(YkV 160))as[[[w]| | ]|]eqn:R;try(eexists;reflexivity);injection Choice as<- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err&E).
pose proof(Ymk _ _ _ _(QU.Ybd x _ _(n2w 160)Cx)E)as Cell.
assert(NZ:err<>n2w 0)by(intro Z;subst err;exact(Flag Cell)).
assert(T:eval x test=Some(ValWord(n2w 1)))by(unfold test;cbn[eval];rewrite E;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
rewrite T in Choice.
eapply good_frame with(s:=v);[reflexivity|exact(Arm x v eq_refl Cx Choice)].
Qed.

Theorem Yh8V(s t:S)child empty r:
mapped s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yj s child 160<>panSem.Word(n2w 0) ->
YH parent ->YF s parent ->
(forall x u o,Yl x=Yl s ->Ya x(strlit "child")child ->
evaluate(Yjx,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(Yd4,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(Yi1,s)=(o,u) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(failed_creation_choice s u child empty o K Ch Empty Flag
(fun x z E C R=>Arms x z o E C R F)B F). }
change(evaluate(Seq Yi1 Yi0,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yi1,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(Yio Yi1 eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YQ _ _ _ _ Prefix M)as Mu.

assert(Ev:YF u parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(Yi1,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(Yh8S parent prev Gap Good KeepGood u t _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End Qbrc.

Module Qbrd.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag Qac QaD.

Import QaU Qce Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU QpO Qc0 Qjv Qd9 Qbn Qap QaG Qak QbY.
Import lemmas.
Import QLD QhR Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7.
Import Qa3 QQu ProtectedGlobal Q2t QBX Qa61 Q5L QBW Qag QbY QBu.
Import Q3O QVz Qa9d QFZ Qa9U Qa9e.
Lemma Yh8W {F} state_fee op args(s t:state 64 F)r:
evaluate(Y4i(YbO9 state_fee)(Panop op args),s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->exists amount,eval s(Panop op args)=Some(ValWord amount).
Proof.
intros E Good;set(arg:=Panop op args:exp 64).
assert(A:exists v,eval s arg=Some v).
{ unfold Y4i in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;fold arg in E.
destruct(eval s arg)as[v|]eqn:R;[eauto|injection E as<- <-;destruct Good as[Bad|[x Bad]];discriminate Bad]. }
destruct A as(v&R);assert(Word:exists w,v=ValWord w).
{ unfold arg in R;cbn[eval]in R;destruct(extra.OPT_MMAP _ _)in R;[|discriminate R];destruct(EVERY _ _)in R;[|discriminate R].
destruct(pan_op _ _)in R;[injection R as<-;eauto|discriminate R]. }
destruct Word as[w ->];exists w;exact R.
Qed.
Theorem Yh8X {F}(s t:state 64 F)fee op args ev rec tail r:
mapped s ->YaK s ev rec tail ->Yjf ev rec tail ->
evaluate(Y4i(YbO9 fee)(Panop op args),s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
YaK t ev rec tail/\Ygz t((ev,rec)::tail)<=Ygz s((ev,rec)::tail).
Proof.
intros M Ch G Run End;destruct(Yh8W fee op args s t r Run End)as(amount&A).
destruct(YbOC s t fee _ amount ev rec tail r M Ch G A Run End)as(C&W);split;[exact C|lia].
Qed.
End Qbrd.

Module Qbre.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag Qac QaD.

Import QaU Qce Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU QpO Qc0 Qjv Qd9 Qbn Qap QaG Qak QbY.
Import lemmas.
Import QLD QhR Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7.
Import Qa3 QQu ProtectedGlobal Q2t QBX Qa61 Q5L QBW QbY QBu.
Import Q3O QVz Qa9d QFZ Qa9U Qbrd Qa9e Qb8V Qwg QOt QqE Q8V Qag QcD Qac.
Definition Yh8Y {F} ev rec tail(p:prog 64):=forall(s t:state 64 F)x,
mapped s ->YaK s ev rec tail ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")x),t) ->
YaK t ev rec tail/\Ygz t((ev,rec)::tail)<=Ygz s((ev,rec)::tail).
Lemma Yh8Z {F}(s t:state 64 F)ev rec tail:Yy t=Yy s ->YaK s ev rec tail ->
YaK t ev rec tail/\Ygz t((ev,rec)::tail)<=Ygz s((ev,rec)::tail).
Proof. intros Same Ch;destruct(Yr7 s t ev rec tail Same Ch);split;auto;lia. Qed.
Lemma Yh8a {F} ev rec tail k sh e q:@Yh8Y F ev rec tail q ->@Yh8Y F ev rec tail(Dec k sh e q).
Proof.
intros H s t x M Ch E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(q,_))as[r u]eqn:B in E;injection E as -> <-.
destruct(Yr7 s(set_var k v s)ev rec tail eq_refl Ch)as(Ce&W).
destruct(H(set_var k v s)u x M Ce B)as(Cu&Less).
lazymatch goal with|-YaK ?last _ _ _/\_=>destruct(Yr7 u last ev rec tail eq_refl Cu)as(Ct&Wt)end;split;[exact Ct|lia].
Qed.
Lemma Yh8b {F} ev rec tail p q:Ylx no_reads p=true ->@Yh8Y F ev rec tail q ->@Yh8Y F ev rec tail(Seq p q).
Proof.
intros Check H s t x M Ch E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:P.
- injection E as -> ->;exact(Yh8Z s t ev rec tail(Yf5 _ Yg5 p Check _ _ _(proj1 M)P)Ch).
- destruct(Yr7 s u ev rec tail(Yf5 _ Yg5 p Check _ _ _(proj1 M)P)Ch)as(Cu&Wu).
destruct(H _ _ _(YQ _ _ _ _ P M)Cu E)as(Ct&Less);split;[exact Ct|lia].
Qed.
Lemma Yh8c {F} ev rec tail name key sh args q:
@Y1y F name ->@Yh8Y F ev rec tail q ->@Yh8Y F ev rec tail(DecCall key sh name args q).
Proof.
intros Pure H s t x M Ch E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite(proj1 M)in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[o|]z]eqn:B;[destruct o as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_&&_)%bool in E;[|discriminate E];destruct(evaluate(q,_))as[r u]eqn:Q in E;injection E as -> <-.
lazymatch type of Q with evaluate(_,?st)=_=>destruct(Yr7 s st ev rec tail(Pure _ _ _ _ L(set_locals ls(dec_clock s))_ _(proj1 M)B)Ch)as(Ce&We);
destruct(H st u x(YQ _ _ _ _ B M)Ce Q)as(Cu&Less)end.
lazymatch goal with|-YaK ?last _ _ _/\_=>destruct(Yr7 u last ev rec tail eq_refl Cu)as(Ct&Wt)end;split;[exact Ct|lia].
- injection E as -> -> <-;eapply Yh8Z;[|exact Ch];exact(Pure _ _ _ _ L(set_locals ls(dec_clock s))_ _(proj1 M)B).
Qed.
Lemma Yh8d {F} ev rec tail fee op args q:Yjf ev rec tail ->@Yh8Y F ev rec tail q ->
@Yh8Y F ev rec tail(Seq(Y4i(YbO9 fee)(Panop op args))q).
Proof.
intros Geo H s t x M Ch E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Y4i(YbO9 fee)(Panop op args),s))as[[r|]u]eqn:P.
- injection E as -> ->;exact(Yh8X s t fee op args ev rec tail _ M Ch Geo P(or_intror(ex_intro _ x eq_refl))).
- destruct(Yh8X s u fee op args ev rec tail _ M Ch Geo P(or_introl eq_refl))as(Cu&Wu).
destruct(H _ _ _(YQ _ _ _ _ P M)Cu E)as(Ct&Less);split;[exact Ct|lia].
Qed.
Theorem Yh8e {F} ev rec tail:Yjf ev rec tail ->@Yh8Y F ev rec tail(Yh guestFn_create_finish).
Proof.
intro Geo;apply Yh8a,Yh8a,Yh8b;[reflexivity|].
apply Yh8b;[reflexivity|].
apply Yh8c;[exact(YbSq(strlit "words_of")eq_refl)|].
apply(Yh8d _ _ _ false);[exact Geo|].
apply(Yh8d _ _ _ true);[exact Geo|].
intros s t x M Ch E;exact(False_rect _(Yf3R s t x(proj1 M)E)).
Qed.
End Qbre.

Module Qbrf.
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
Import QA9 QY QT Qbre Qd9 QbY QQ Qbn QN Qjv Qba Qgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Yh8f {F}(en z:state 64 F)child rec tail err:
mapped en ->YaK en child rec tail ->Yjf child rec tail ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->
spendable z child<=spendable en child.
Proof.
intros M Ch Geo Run.
pose proof(proj2(Yh8e child rec tail Geo en z err M Ch Run))as Bound.
destruct(Ygli en child z err M(proj1 Ch)Run)as(_&_&_&Keep).
pose proof(proj1(Yayc _ _ _ Geo))as Roof.
destruct Geo as(Fr&Gap&Old).
assert(Same:Ygz z tail=Ygz en tail).
{ apply(Y6o en z tail _ Old).
intros a(Sep&_);apply Keep;intros i I;apply YTL;[exact Sep|exact Roof|cbn in I;lia]. }
assert(Bit:Yhd z child rec=Yhd en child rec).
{ unfold Yhd,Ybi,Yj.
rewrite !Keep;[reflexivity| |].
all:intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !YvQ in Eq by lia;lia. }
change(spendable z child+1+Yhd z child rec+Ygz z tail<=
spendable en child+1+Yhd en child rec+Ygz en tail)in Bound.
lia.
Qed.
End Qbrf.

Module Qbrg.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q3a QFZ QY QT QU Q7V Qwj QF9 QUw Qap QaK QaG Qak QaF Qpe QQ Qbn QN Qba Qgn QFR Qc0 Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import SourceSemantics.
Local Opaque guestAst.
Import alignment.
Import lemmas.
Import asm.
Import panLang.
Local Opaque guestAst Yi evaluate.

Theorem Yh8g {F}(s t:state 64 F)child:
mapped s ->YH child ->YF s child ->evaluate(Yglk,s)=(None,t) ->
spendable t child<=spendable s child.
Proof.
intros M Fr Ev Run;destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&rv&z& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(Yj en child 64)as[reg]eqn:R;destruct(Yj en child 192)as[spill]eqn:S.
pose proof(YeI en child 64 reg Ev(Ycf en child 64 M Fr ltac:(lia)eq_refl)R)as G.
pose proof(YeI en child 192 spill Ev(Ycf en child 192 M Fr ltac:(lia)eq_refl)S)as D.
change(spendable z child<=spendable en child).
rewrite(Yay6 en child reg spill R S);exact(Yaxq en z child reg spill rv Ev G D Body).
Qed.

Theorem Yh8h {F}(s t:state 64 F)child err:
mapped s ->YH child ->YF s child ->Ya s(strlit "err")err ->evaluate(Ygll,s)=(None,t) ->
spendable t child<=spendable s child.
Proof.
intros M Fr Ev Err Run.
assert(Fn:FLOOKUP(code s)(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YVp s t _ _(Var Local(strlit "err"))err _ Fn Err Run)as(rv&z&Body& ->).
set(en:=unary_entry s(strlit "err")err)in*.
destruct(Yj en child 64)as[reg]eqn:R;destruct(Yj en child 184)as[spent]eqn:S.
pose proof(YeI en child 64 reg Ev(Ycf en child 64 M Fr ltac:(lia)eq_refl)R)as G.
pose proof(YeI en child 184 spent Ev(Ycf en child 184 M Fr ltac:(lia)eq_refl)S)as D.
change(spendable z child<=spendable en child).
destruct(Yah7 en z child spent reg err rv Ev eq_refl D G Body)as(Zero&_).
pose proof(Yaxr en z child spent reg err rv Ev eq_refl D G Body)as Spill.
unfold spendable,Ybi;change(memory z(child+n2w 64)%w)with(Yj z child 64)in Zero;rewrite Zero,Spill,R;cbn;lia.
Qed.

Theorem Yh8i {F}(s t:state 64 F)child err empty:
mapped s ->YH child ->YF s child ->Ya s(strlit "err")err ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Yglp,s)=(None,t) ->
spendable t child<=spendable s child.
Proof.
intros M Fr Ev Err Empty Run.
destruct(YK6 _ _ _ _ Run)as(v&Refill&End).
destruct(YK6 _ _ _ _ End)as(w&Halt&Clear).
destruct(Ygln s v child M Fr Ev Refill)as(Gv&Wv).
assert(Ev':YF v child)by(unfold YF;now rewrite Gv).
assert(Errv:Ya v(strlit "err")err).
{ unfold Ya;rewrite(Ylt _ Yglk eq_refl _ _ _ Refill Logic.I);exact Err. }
destruct(Yglo v w child err(YQ _ _ _ _ Refill M)Fr Ev' Errv Halt)as(Gw&Flag&Ww).
assert(Ew:YF w child)by(unfold YF;now rewrite Gw,Gv).
assert(EmptyW:FLOOKUP(globals w)(strlit "evm_empty")=Some(ValWord empty))by(now rewrite Gw,Gv).
destruct(YK6 _ _ _ _ Clear)as(z&A&B).
destruct(Ybj _ _ _ _ A)as(_&G).
destruct(Ybj _ _ _ _ B)as(_&J).
assert(Ez:YF z child)by(unfold YF;rewrite G;exact Ew).
destruct(YbH _ _ _ _ _ _(Ydx _ _ _ 120 Ew) (EmptyW:eval w(Var Global(strlit "evm_empty"))=_)A)as(_&_&X).
destruct(YbH _ _ _ _ _ _(Ydx _ _ _ 128 Ez) (eq_refl:eval z(panLang.Const(n2w 0))=_)B)as(_&_&Y).
pose proof(Yh8g s v child M Fr Ev Refill)as A1.
pose proof(Yh8h v w child err(YQ _ _ _ _ Refill M)Fr Ev' Errv Halt)as A2.
assert(Keep:spendable t child=spendable w child).
{ unfold spendable,Ybi,Yj;rewrite !Y,!X by(intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate);reflexivity. }
lia.
Qed.
End Qbrg.

Module Qbrh.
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
Import Qbfv QbWW QpV QvS Qbrf Qbrg Qar QY QT QU QN5 Q7V QBF QUw QZ Qap Qt7 QbY QaF Qpe QaC QQ Qbn Qac Qag QN Qba Qgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yg1 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).

Theorem Yh8j(s en z h last t:state 64 F)child err empty rec tail:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yl en=Yl s ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
Yl h=Yl z ->Ya h(strlit "err")err ->
evaluate(Yf3T,h)=(None,last) ->Yl t=Yl last ->
YaK s child rec tail ->Yjf child rec tail ->
spendable t child<=spendable s child.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Chain Geo.
destruct(Yglr s en z h child err M Act Pre Run Caught)as(NZ&Fee).
pose proof(Yglt head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(Yglu head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YQ _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YK6 _ _ _ _ Handler)as(u&Restore&Tail).
destruct(Ygls h u Mh Restore)as(e&w&E&W&T).
destruct(YgOc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu&Pres) &High&Replay&Records&Pass).
pose proof(YQ _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ylt _ YYX eq_refl _ _ _ Restore Logic.I);exact Err).
pose proof(Yh8i u last child err empty Mu Fr Au Erru Eu Tail)as Deb.
assert(U:spendable u child=spendable h child).
{ unfold spendable,Ybi,Yj;destruct Fr as(L&Roof&_).
change(w2n child+280<=2965299200)in Roof.
pose proof(proj1 High)as Hhi;change(forall a,scratchStart<=w2n a ->memory u a=memory h a)in Hhi;rewrite !Hhi by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Pre;exact M).
assert(Eq:Yy en=Yy s)by(change(Yy(Yl en)=Yy(Yl s));now rewrite Pre).
pose proof(proj1(Yr7 s en child rec tail Eq Chain))as Ce.
pose proof(Yh8f en z child rec tail _ Me Ce Geo Run)as R.
change(spendable(Yl t)child<=spendable(Yl s)child).
rewrite End,<-Pre.
change(spendable last child<=spendable en child).
change(spendable u child=spendable(Yl h)child)in U;rewrite Caught in U.
change(spendable u child=spendable z child)in U;lia.
Qed.
End Handler.
End Qbrh.

Module Qbri.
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
Import Qbrh QbWX Qbfw Qbfx QpV QvS Qar QY QU QjB Qcx QZ Qap QbY QaF QaC QQ Qbn QJ QN Qba Qgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Prefix.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yg1 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).

Theorem Yh8k(s en mid:state 64 F)child message empty rec tail:
code s=Yi ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
YH child ->YF en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
reached finish_body s Ycr en ->Ya en(strlit "kind")(n2w 2) ->
Ya en(strlit "child")child ->Ya en(strlit "msg")message ->
evaluate(Ycr,en)=(None,mid) ->
YaK en child rec tail ->Yjf child rec tail ->
returned_deposit s en mid child message \/spendable mid child<=spendable en child.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre Chain Geo.
destruct(classic(Yj en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(YgOf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en mid child Me Ge Le Fit Before After Low Ord K Ch Fail Pre)
as((Gm&Pres) & (High&Keys&_) &Replay&Records&Pass).
pose proof High as Hhi.
change(forall a,scratchStart<=w2n a ->memory mid a=memory en a)in Hhi.
destruct Fr as(L&Roof&_);change(w2n child+280<=2965299200)in Roof.
unfold spendable,Ybi,Yj;rewrite !Hhi by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
destruct(Ygm0 _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d&done&Site&C&M&Same& [(rv&Run&End)|(err&h&last&Run&_&Err&H&Handler&End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(Yh8j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en d done h last mid child err empty rec tail Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End Chain Geo).
Qed.
End Prefix.
End Qbri.

Module Qbrj.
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
Import QIF Qbft Qbfy Qbri Qbfx QpV QvS Qbfs QbQ8 Q5J Q7a Qb6 Qqp Qbfr Qbfp QUF Qar QY QU QjB Qcx Qpt QZ Qt7 QbY QaF QaC QQ QOb Qbn QJ Qac Qag Qbz QN Qgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context(head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yg1 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).

Definition Yh8l(s z:S)child rec parent prev message result:Prop:=
exists en mid,reached finish_body s Ycr en/\Yl en=Yl s/\
Ya en(strlit "kind")(n2w 2) /\Ya en(strlit "child")child/\Ya en(strlit "msg")message/\
evaluate(Ycr,en)=(None,mid) /\Live en/\G en/\
(~YPu head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->
spendable mid child<=spendable s child/\G mid/\Yglw en mid child/\Yfu en mid tx msg/\Yj mid child 160<>panSem.Word(n2w 0) /\
Yb6 en mid bs tx msg fence first/\YqM en mid bs tx msg/\
exists u last,reached finish_body s Yd4 u/\
Ya u(strlit "child")child/\ Ya u(strlit "kind")(n2w 2) /\ Ya u(strlit "msg")message/\
Yl u=Yl(Yfj mid parent prev) /\
evaluate(Yd4,u)=(Some result,last) /\ Yl last=Yl z/\
Ya u(strlit "child_mark")(Yaa(memory s)rec 48) /\
Ya u(strlit "child_mem_mark")(Yaa(memory s)rec 56) /\
YH1 s u parent prev bs tx msg fence first).

Theorem Yh8m(before s z:S)child rec parent prev message result rest:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
YB7 bs pl rows n bo arr tx log buf msg fence first s ->
Yry before s child rec parent prev(n2w 2)message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
evaluate(finish_body,s)=(Some result,z) ->
YaK s child rec((parent,prev)::rest) ->Yjf child rec((parent,prev)::rest) ->
Yh8l s z child rec parent prev message result.
Proof.
intros M Gs Ls Fit Before After Low Ord(J&ev&r&p&pr&k&m& (_&_& (empty&Empty) &_) &_) (_&_&_&Fc&Rlo&Rhi&Above&Fp&Top&A&Cur&Link)Flow Run Chain Geo.
destruct(creation_cut s z child rec parent prev message result(proj1 M)Flow Cur A Link Run)
as(en&mid&Path&Frame&K&Ch&Ms&Pre&Next).
pose proof(YxP bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)as Le.
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
exists en,mid;refine(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge _)))))))).
intro Fail.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Mem.
assert(Ae:YF en child)by(change(YF(Yl en)child);rewrite Frame;exact A).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty))by(rewrite(f_equal(@globals _ _)Frame:globals en=globals s);exact Empty).
assert(Eq:Yy en=Yy s)by(change(Yy(Yl en)=Yy(Yl s));now rewrite Frame).
pose proof(proj1(Yr7 s en child rec _ Eq Chain))as Ce.
split.
{ destruct(Yh8k head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en mid child message empty rec _(proj1 M)Me Ge Le Fit Before After Low Ord Fc Ae Ee Path K Ch Ms Pre Ce Geo)
as[Normal|Pay].
- exfalso;apply Fail;exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Normal Next))))))))).
- change(spendable mid child<=spendable(Yl s)child);rewrite<-Frame;exact Pay. }
destruct(Ygm2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en mid child message empty(proj1 M)Me Ge Le Fit Before After Low Ord Fc Ae Ee Path K Ch Ms Pre)
as[Normal|(Gm&High&Records&Flag&Pres&Replay)].
{ exfalso;apply Fail;exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Normal Next))))))))). }
refine(conj Gm(conj High(conj Records(conj Flag(conj Pres(conj Replay _)))))).
assert(Hi:forall a,scratchStart<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory s a).
{ intros a H L;rewrite<-Mem;exact(proj1 High a H(YKY child a Fc L)). }
destruct Fp as(Lp&Roof&_).
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(R8:Yj mid rec 8=panSem.Word prev).
{ rewrite<-(proj1(proj2 Link));unfold Yj;apply Hi;rewrite Yq by lia;lia. }
destruct(Next R8)as(u&last&At&Ev&Rc&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer).
exists u,last;refine(conj At(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark(conj Buffer _))))))))).
assert(Mu0:memory u=memory mid)by exact(f_equal(@memory _ _)U).
refine(conj Ev(conj Rc(conj _(conj _(conj _ _))))).
- intros a([(i&Small& ->)|HighA] &_);rewrite Mu0;apply Hi;try rewrite Yq by lia;lia.
- refine(YeL s en u _ _ _ _ _(Ya1 _ _ _ _ _ _ _ Frame)_).
refine(YeL en mid u _ _ _ _ _ Pres _).
exact(YeL _ _ _ _ _ _ _ _(proj1(YglN mid parent prev bs tx msg fence first))
(Ya1 _ _ _ _ _ _ _ U)).
- intros i I;unfold Yj;rewrite Mu0,<-Mem;destruct I as[<-|I];[exact(proj1 Records)|].
pose proof(YQz s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)as Reads.
exact(proj2(Replay(proj1(YyQ s en bs tx msg Frame Reads)))i ltac:(cbn in I;lia)).
- intros i I;unfold Yj;rewrite Mu0;apply Hi;rewrite Yq by lia;lia.
Qed.
End Switch.
End Qbrj.

Module Qbrk.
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
Import QbiC Qbfy Qbra Qbrc Qbrj Qbfs QbQ8 Q7a Qqp Qbfr Q83 Qbi9 QUF Qar QY QZ QaF QbM Qn5 Qpd QQ QJN QOb Qcg Qac QaR QN Qba Qgn Qd8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yh8n(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest:
mapped s ->Yk8 s parent prev ->
YB7 bs pl rows n bo arr tx log buf msg fence first s ->
Yry before s child rec parent prev(n2w 2)message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
Yh8l head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
~YPu head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
YH1 s z parent prev bs tx msg fence first/\
Yj z parent 32=Yj s parent 32/\ spendable z parent<=spendable s parent+spendable s child.
Proof.
intros M0 B0 E0 R0 F0 T0 N0;split.
{ refine(proj1(Ygr2 before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest M0 B0 E0 R0 F0 _ N0)).
destruct T0 as(en&mid&Path&Frame&K&Ch&Ms&Pre&Le&Ge&Failed).
exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(fun H=>proj2(Failed H)))))))))). }
revert M0 B0 E0 R0 F0 T0 N0.
intros M Bank(Joint&ev&r&p&pr&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&_)
(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink)Flow
(en&mid&Path&Frame&K&Ch&Ms&Pre&Le&Ge&Failed)Fail.
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
destruct(Failed Fail)as(ChildPay&Gm&Protection&Records&Flag&Pres&Replay&u&last&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
pose proof(Ygm3 s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep&Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(Keep a H(YKY child a Fc(or_intror L)))).
assert(St:Ya3 mid child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Ygm5 s mid child child Safe Fc(or_introl eq_refl)Pl). }
set(builder:=BuilderKeyBuffer buf)in*.
destruct(YzC s en mid bs tx msg(YyQ s en bs tx msg Frame)Replay
(YQz s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:YeM bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Yp3 mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg7X mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-.
exact(Y73 s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Y73 s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(YQ _ _ _ _ Pre ltac:(change(mapped(Yl en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;
destruct Fr as(H&EndP&_);rewrite Yq by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YTU mid parent).
{ apply(Ydge s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YPw mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(Yfj mid parent prev)).
unfold Yfj;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160<>panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Flag. }
set(Credit:=fun y:S=>Yj y parent 32=Yj s parent 32/\spendable y parent<=spendable s parent+spendable s child).
change(Credit(Yl z));rewrite<-End;change(Credit last).
refine(Yh8V parent prev Gap Credit _ u last child ew result Um Ku Cu Eu Fu Fr(proj1 Initial)_ Flow Dispatch).
{ intros a b Same;unfold Credit,spendable,Ybi;rewrite !Same by(cbn;tauto);auto. }
intros x y o Eq Name Arm Ok.
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yed x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:Yad x parent).
{ apply(YiL mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(Yfj mid parent prev));unfold Yfj;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Rx:Yk8 x parent prev).
{ apply(Yzf s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:Yj x parent 216=panSem.Word(n2w 0)).
{ unfold Yj;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
destruct(Yh8Q mid x y child parent prev o bs pl rows n bo arr tx log buf msg fence first
Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok Above)as(_&Len&Pay).
unfold Credit;split.
- rewrite Len;unfold Yj;rewrite MemX;apply Slot;lia.
- assert(P:spendable x parent=spendable s parent).
{ unfold spendable,Ybi;rewrite<-(Slot 64 ltac:(lia)),<-(Slot 192 ltac:(lia));unfold Yj;now rewrite MemX. }
assert(C:spendable x child=spendable mid child)by(unfold spendable,Ybi,Yj;now rewrite MemX).
lia.
Qed.
End Qbrk.

Module Qbrl.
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
Import QmG Q99 QEk QY QT Qb9z Qb9w QU QzA QAw Q9f Qm0 QZ Qap QfN QaF Qn5 QRG QQ Q2e QPV Qy0 QsJ Qab QiP QaE QUL Qbn Q9K QJ Qbz Q4n QeN Qaa QN Qy8 QbQf Qat Qba Qgn QLD Qad Qbi Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

 
Definition Yh8o(parent a:word 64):Prop:=
a=(parent+n2w 88)%w \/a=(parent+n2w 64)%w \/a=(parent+n2w 192)%w.
Theorem Yh8p {F}(s t:state 64 F)parent child hp:
let P:=Yh8o parent in
mapped s ->YH parent ->w2n child+280<=w2n parent ->YF s parent ->Ya s(strlit "child")child ->
Yo s hp ->w2n hp<=w2n Yz ->(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->
P(parent+n2w 88)%w ->(forall a,P a ->a<>(parent+n2w 96)%w) ->
YiX s parent P ->YuL s P ->
evaluate(Ydd,s)=(None,t) ->spendable t parent<=spendable s parent+spendable s child.
Proof.
intros P M Fr Gap Ev Ch Hp Hi Band Pub Away Own Union Run.
pose proof(YbNZ Ydd s s t child None(proj1 M)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(YaN YI Ydd s)as(k&W).
destruct(YCu _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&L&Call&Work& -> &_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(en:=Yax0 s child)in*;change(evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
pose proof Ev as Evc;change(YF en parent)in Evc.
assert(Ch0:Ya en(strlit "child")child)by reflexivity.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:YaLI parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YbNT en z parent child rv(proj1 Me)Evc Ch0 Sep)as(u&last&Cut&Back&Cu&Credit&At&Prefix).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(Ycf en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(Yf8X en u parent P Fr Prefix Own)as Owned.
pose proof(Yg9B s u last parent hp rv P M Fr Ev Hp Hi Band Pub Away Union(Yn _ _ _ _ _ _ Visit At)Owned Cut)as Keep.
assert(Same:spendable z parent=spendable u parent).
{ unfold spendable,Ybi,Yj;rewrite Back,(Keep _(or_intror(or_introl eq_refl))),(Keep _(or_intror(or_intror eq_refl)));reflexivity. }
change(spendable z parent<=spendable en parent+spendable en child);rewrite Same;exact Credit.
Qed.

Theorem Yh8q {F}(u t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
Ycp u bs tx msg fence first frames ->List.In(parent,previous)frames ->Yct u parent previous ->
scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yed u parent previous bs pl rows n bo arr tx log builder msg fence first ->
YIA u parent bs pl rows n bo arr tx log builder msg fence first ->Yuu u parent fence ->
evaluate(Ydd,u)=(None,t) ->
spendable t parent<=spendable u parent+spendable u child.
Proof.
intros C In Pk Low Gap Mu Fr Above Ch I Logs Floor Run.
destruct(YAI u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&_&Limit&_).
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
set(P:=Yh8o parent).
assert(Where:forall a,P a ->w2n parent<=w2n a/\w2n a<>w2n parent+96).
{ intros a[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(High:forall a,P a ->scratchStart<=w2n a)by(intros a A;specialize(Where a A);lia).
assert(Away:forall a,P a ->a<>(parent+n2w 96)%w).
{ intros a A Eq;specialize(Where a A);subst a;rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof Pk as(tab&kk&nn&oo&cc&sz&st&Htab&Ready&Order0&OwnLog&Bound&Later&Clear).
pose proof Order0 as(_&O0&N0&K0&Tb).
assert(Log:YiX u parent P).
{ destruct OwnLog as(l&data&count&cap&Slot&Vec&Ll&Top&Pos&Fit&Span&Apart).
exists l,data,count,cap;repeat first[split;[assumption|]].
intros a A[(j&J& ->)|Cell];specialize(Where _ A).
- cbn in J;rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- lia. }
assert(Union:YuL u P).
{ pose proof(YfA5 u parent previous(YeK u parent previous Pk))as Own0.
assert(Etab:Yaa(memory u)parent 136=tab)by(unfold Yaa;unfold Yj in Htab;now rewrite Htab).
assert(D0:Qb9z.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(Yf9x u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 I))Ptr Limit).
destruct(Yf9y u u parent Own0 eq_refl eq_refl(fun _ A=>A))as(Own&keys&nodes&ord&cap&size&stride&R&Order).
split;[exact Own|split;[exact(YfSS u parent child Mu(proj1(proj1 I))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R|- *;intros ns Ns Lo a A.
exact(YfIZ u bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm C In L tab Htab keys nodes ord cap size stride R ns Ns Lo a A). }
intros en dst src At D S;right;right;right.
destruct(Yf9o u en parent dst(proj1 Mu)(proj1(proj1 I))At D)as(caller&Call&Mem2&Dom2& ->).
destruct(D0 caller Call Dom2)as(Field&keys&nodes&ord&cap&size&stride&R&Order&Keep&_).
assert(E:Yaa(memory caller)parent 136=tab)by(rewrite<-Etab;unfold Yaa;now rewrite Field).
rewrite E in D|- *;rewrite Etab in R,Order,Keep.
destruct(Yf9j u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(stop&Ptr' &Lo&Hi).
assert(Re:YmQ en tab kk nn oo cc sz st).
{ refine(YUb u en tab kk nn oo cc sz st Ready(YbD _ _ _ _ At)_ _).
- intros low(h&H&B&_);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists kk,nn,oo,cc,sz,st;split;[exact Re|].
intros a A;specialize(Where _ A).
split;[change(w2n Yz)with scratchStart;lia|unfold YE6,Ys3;lia]. }
exact(Yh8p u t parent child hp Mu Fr Above(proj1(proj1 I))Ch Ptr Limit
(fun a A=>or_intror(High a A)) (or_introl eq_refl)Away Log Union Run).
Qed.
End Qbrl.

Module Qbrm.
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
Import QvS Qbrl QbrZ Qbfr Q83 Qbi9 QbiG QbNi Q99 Qar QY QyU QU QBj QvX Qm0 Qap QfN Qn5 QQ Qxx QUL QeN QN Qgn Q87.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yh8r(head u v:state 64 HostMemory.HostMemory)child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yed u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yk8 u parent previous ->Yj u parent 216=Word(n2w 0) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->
Ycp u bs tx msg fence first[(parent,previous)] ->Yct u parent previous ->
YIA u parent bs pl rows n bo arr tx log builder msg fence first ->Yuu u parent fence ->
evaluate(Yk0,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
YH1 u v parent previous bs tx msg fence first/\
Yj v parent 32=Yj u parent 32/\spendable v parent<=spendable u parent+spendable u child.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(Y6D u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
split.
{ exact(Ygr8 head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu Logs Fu Arm Ok). }
unfold Yk0 in Arm.
destruct(Ypr Ydd Yt3 _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(Yg0i head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(ZeroC:Yj c parent 216=Word(n2w 0))by(rewrite Fields by(unfold Yz3;cbn;tauto);exact Zero).
assert(Bc:Yk8 c parent previous).
{ apply(Yzf u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold Yz3;cbn in Hit|- *;tauto. }
destruct(Yh8P bs pl rows n bo arr tx log builder msg fence first c v Yt3 parent previous o
(or_intror eq_refl) (YQ _ _ _ _ Succ Mu)Fr Low Gap Bc Ic ZeroC Tail Ok)as(Len&Pay).
rewrite Len,Pay;split;[apply Fields;unfold Yz3;cbn;tauto|].
exact(Yh8q u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ).
Qed.
End Qbrm.

Module Qbrn.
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
Import Qbra Qbrb QvS Qbfs Qb6 Qbrm Qbfr QbiD Qbfp Q83 QbiA Qbi9 Qbfz QUF Q99 QbR Qar QY Qcx QfN QaF QbM Qn5 QQ QJN QbQt QOb Qxx Qrj QUL QJ Qac Qoy QeN QN QRa QdB Qba Qgn Qd8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yh8s(head before s t:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
child rec parent previous kind message rest result:
Yry before s child rec parent previous kind message rest ->
kind<>n2w 2 ->Yk8 s parent previous ->mapped s ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
YB7 bs pl rows n bo arr tx log buf msg fence first s ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_body,s)=(Some result,t) ->
YH1 s t parent previous bs tx msg fence first/\
Yj t parent 32=Yj s parent 32/\ spendable t parent<=spendable s parent+spendable s child.
Proof.
intros Head Kind Bank M Pl Bo Gs Ready Flow Run.
pose proof Head as(C&L&_&_&_&_&Ahead&_&_&A&R&EnLink).
set(builder:=BuilderKeyBuffer buf)in*.
set(G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
destruct Ready as(Joint&e&r&p0&prev&k&m&Stack&Link&
Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&Floor&Rlog).
pose proof Stack as(Ev0&Cur0&_);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&P16&P40).
pose proof EnLink as(L0&L8&L16&L40).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
rewrite L16 in P16;injection P16 as<-;rewrite L40 in P40;injection P40 as<-.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(YgAE s t child rec parent previous kind message result OK(proj1(proj2 Stack))(proj1 Stack)EnLink Kind Run)
as(u&last&At&Ev&Cur&Ch&Ki&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yiy) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfj s parent previous)).
unfold Yfj;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yiy,YlS in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yu4;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yed u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(YPw s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(YiL s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfj s parent previous));unfold Yfj;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycp u bs tx msg fence first[(parent,previous)]).
{ eapply YfIc;[exact Chain| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Yct u parent previous).
{ apply(Ynl s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yuu u parent fence)by(unfold Yuu,Yj;rewrite Mem;exact Floor).
pose proof(Y6D u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YTs s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(BankU:Yk8 u parent previous).
{ apply(Yzf s u parent previous);[intros;unfold Yj;now rewrite Mem|exact Bank]. }
assert(Initial:YH1 s u parent previous bs tx msg fence first).
{ refine(conj Ev(conj Cur(conj _(conj _(conj _ _))))).
- intros a H;now rewrite Mem.
- exact(YeL s(Yfj s parent previous)u _ _ _ _ _
(proj1(YglN s parent previous bs tx msg fence first))
(Ya1 _ _ _ _ _ _ _ Frame)).
- intros;unfold Yj;now rewrite Mem.
- intros;unfold Yj;now rewrite Mem. }

set(Credit:=fun z:S=>Yj z parent 32=Yj s parent 32/\ spendable z parent<=spendable s parent+spendable s child).
assert(Arms:forall p v o,(p=Yjx \/p=Yk0) ->reached finish_body s p u ->
evaluate(p,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
(YH1 s v parent previous bs tx msg fence first/\ Credit v) /\(o=None ->YwQ v scratchStart(w2n previous))).
{ intros p v o Which LocalSite Arm Ok;split.
2:{ intro Eq;subst o;exact(Ygr3 head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm Ahead Buf). }
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
assert(H:YH1 u v parent previous bs tx msg fence first/\ Yj v parent 32=Yj u parent 32/\
spendable v parent<=spendable u parent+spendable u child).
{ destruct Which as[->| ->].
- exact(Yh8Q s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu BankU Zero View Arm Ok Above).
- exact(Yh8r head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu BankU Zero Pl Bo Gu Cu Pu
(YTs s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Ok).
}
destruct H as(Out&Len&Pay);split;[exact(Ygqz s u v _ _ _ _ _ _ _ Initial Out)|].
unfold Credit;unfold spendable,Ybi,Yj in Len,Pay|- *;rewrite Mem in Len,Pay;auto. }
assert(SizeP:w2n parent+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- refine(YglU s last t _ _ _ _ _ _ _(eq_sym End)_).
refine(YgmD s bs tx msg fence first parent previous Low Gap Limit finish_body s u last kind result Mu Ki Kind At Fr Ev SizeP _ Flow Dispatch).
intros p v o W J E F;destruct(Arms p v o W J E F)as((H&_) &D);auto.
- change(Credit(Yl t));rewrite<-End.
change(Credit last).
refine(Yh8U parent previous Gap Credit _ finish_body s u last kind result Mu Ki Kind At Fr Ev SizeP _ Flow Dispatch).
+intros x y Same;unfold Credit,spendable,Ybi;rewrite !Same by(cbn;tauto);auto.
+intros p v o W J E F;destruct(Arms p v o W J E F)as((_&H) &D);auto.
Qed.
End Qbrn.

Module Qbro.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QbbO QvS Qbrl QbrZ Q83 Qbi9 QbNi Q99 Qar QY QyU QU QBj QUs Qm0 QZ Qap QfN QaF Qn5 QQ QUL Qcg QeN QN Qba Qgn Q87 QbbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_result_slots(s t:S)ev rec r:
mapped s ->YH ev ->Ya3 s ev rec ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yk8 s ev rec ->
evaluate(YIm,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall i,List.In i[32;64;192] ->Yj t ev i=Yj s ev i.
Proof.
intros M Fr(Act&Cur& (empty&Emp) &Stack)Low Gap Bank Run Flow.
destruct(YgZi s t r ev empty(proj1 M)Act Emp Run Flow M)
as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia. }
pose proof(Yzf s x ev rec Slots Bank)as Bk.
assert(Sx:Ya3 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
intros i I;unfold Yj;rewrite(f_equal(@memory _ _)End:memory t=memory z).
fold(Yj z ev i);rewrite(Yh8O x z[Var Local(strlit "av")]ev rec r Mx Fr Sx Gap Bk Push Flow i ltac:(cbn in I;lia)).
apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia.
Qed.
Theorem Yh8t(head u v:state 64 HostMemory.HostMemory)child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yed u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yk8 u parent previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->
Ycp u bs tx msg fence first[(parent,previous)] ->Yct u parent previous ->
YIA u parent bs pl rows n bo arr tx log builder msg fence first ->Yuu u parent fence ->
evaluate(Yzi,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Yj v parent 32=Yj u parent 32/\spendable v parent<=spendable u parent+spendable u child.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(Y6D u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(Ypr Ydd YIm _ _ _ ltac:(apply Ymp;unfold Yma;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(Yg0i head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(Bc:Yk8 c parent previous).
{ apply(Yzf u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold Yz3;cbn in Hit|- *;tauto. }
pose proof(creation_result_slots c v parent previous o(YQ _ _ _ _ Succ Mu)
Fr(proj1 Ic)Low Gap Bc Tail Ok)as Slots.
split;[rewrite Slots by(cbn;tauto);apply Fields;unfold Yz3;cbn;tauto|].
pose proof(Yh8q u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ)as Pay.
unfold spendable,Ybi in Pay|-*;rewrite !Slots by(cbn;tauto);exact Pay.
Qed.
End Qbro.

Module Qbrp.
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

Import Qbrb QY QpO Qah QU QUs Qce Qpt QvX Qap QaF QJB QQ Qac QN QcK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(parent prev:word 64) (Gap:w2n prev+104<=w2n parent) (Good:S->Prop).
Context(KeepGood:forall s t, (forall i,List.In i[32;64;192] ->Yj t parent i=Yj s parent i) ->Good s ->Good t).
Local Lemma good_frame(s t:S):Yl t=Yl s ->Good s ->Good t.
Proof. intros Eq;apply KeepGood;intros;unfold Yj;now rewrite(f_equal(@memory _ _)Eq:memory t=memory s). Qed.
Lemma normal_creation_choice(s t:S)child empty o:
Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yj s child 160=panSem.Word(n2w 0) ->
(forall x u,Yl x=Yl s ->Ya x(strlit "child")child ->
Ya x(strlit "empty")empty ->evaluate(Yzi,x)=(o,u) ->Good u) ->
evaluate(Yi1,s)=(o,t) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s YSM=Some(ValWord(n2w 1)))by(unfold YSM;cbn[eval];rewrite Kind;reflexivity).
let other:=eval cbv delta[Yi1 Yd4]iota beta zeta in(match Yi1 with If _ _ b=>b|_=>panLang.Skip end)in change(evaluate(If YSM YbNm other,s)=(o,t))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(evaluate(YbNm,s)=(o,t))in Body;rewrite(proj1 create_choice_shape)in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
change(eval s(Var Global(strlit "evm_empty")))with(FLOOKUP(globals s)(strlit "evm_empty"))in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals(locals s|+ (strlit "empty",ValWord empty))s)with x in Body.
destruct(evaluate(YbNn,x))as[r v]eqn:Choice;injection Body as<- <-.
assert(Cx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(YkV 160)(panLang.Const(n2w 0)):exp 64).

rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn[evaluate_body]in Choice;fold test in Choice.
assert(Read:exists err,eval x(YkV 160)=Some(ValWord err)).
{ unfold test in Choice;cbn[eval]in Choice;destruct(eval x(YkV 160))as[[[w]| | ]|]eqn:R;try(eexists;reflexivity);injection Choice as<- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err&E).
pose proof(Ymk _ _ _ _(QU.Ybd x _ _(n2w 160)Cx)E)as Cell.
change(Yj s child 160=panSem.Word err)in Cell.
rewrite Flag in Cell;injection Cell as<-.
assert(T:eval x test=Some(ValWord(n2w 0)))by(unfold test;cbn[eval];rewrite E;reflexivity).
rewrite T in Choice;change(evaluate(Yzi,x)=(r,v))in Choice.
assert(Ex:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
eapply good_frame with(s:=v);[reflexivity|exact(Arm x v eq_refl Cx Ex Choice)].
Qed.

Theorem Yh8u(s t:S)child empty r:
mapped s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yj s child 160=panSem.Word(n2w 0) ->
YH parent ->YF s parent ->
(forall x u o,Yl x=Yl s ->Ya x(strlit "child")child ->
Ya x(strlit "empty")empty ->evaluate(Yzi,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(Yd4,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(Yi1,s)=(o,u) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(normal_creation_choice s u child empty o K Ch Empty Flag
(fun x z E C Emp R=>Arms x z o E C Emp R F)B F). }
change(evaluate(Seq Yi1 Yi0,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yi1,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(Yio Yi1 eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YQ _ _ _ _ Prefix M)as Mu.

assert(Ev:YF u parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(Yi1,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(Yh8S parent prev Gap Good KeepGood u t _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End Qbrp.

Module Qbrq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q8V QA9 QVd QFZ QY QT QU Qwg QbQJ Qap Qa9e Qbh QaF Qpe QQ Qab QOt Qbrd QJ Qyg Qag Q2t QN Qba Qgn Qay.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import extra.
Local Opaque evaluate Yi.
Lemma Yh8v {F} fee op args(s t:state 64 F)ev:
mapped s ->YH ev ->YF s ev ->
evaluate(Y4i(YbO9 fee)(Panop op args),s)=(None,t) ->
spendable t ev<=spendable s ev.
Proof.
intros M Fr Ev Run.
destruct(Yh8W fee op args s t None Run(or_introl eq_refl))as(amount&A).
pose proof(gas_fee_lookup fee)as Fn;rewrite<-(proj1 M)in Fn.
destruct(YVp s t _ _ _ _ _ Fn A Run)as(ret&z&Call& ->).
set(en:=unary_entry s(strlit "amount")amount)in*.
change(spendable z ev<=spendable en ev).
assert(Amt:Ya en(strlit "amount")amount)by reflexivity.
destruct fee.
- destruct(Yj en ev 64)as[reg]eqn:R;destruct(Yj en ev 72)as[bank]eqn:B;destruct(Yj en ev 192)as[spill]eqn:S.
exact(YbNw en z ev reg bank spill amount ret(proj1 M)Ev Amt
(YaMg en ev M Fr)(conj R(conj B S))Call).
- pose proof(YfLj en z ev amount ret M Fr Ev Amt Call);lia.
Qed.
Theorem Yh8w {F}(s t:state 64 F)child message ret:
YH child ->mapped s ->YF s child ->Ya s(strlit "child")child ->Ya s(strlit "msg")message ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
exists n c last,reached body s YDy c/\Ya c(strlit "n")n/\w2n n<=65536/\
Yj s child 128=panSem.Word n/\Ya c(strlit "msg")message/\YF c child/\
spendable c child<=spendable s child/\YRw s c child/\evaluate(YDy,c)=(Some(panSem.Return ret),last) /\
Yy last=Yy t.
Proof.
intros Fr M A Kid Msg Run.
destruct(Yg8A s t child ret Kid Run)as(n&x&u&Length&Message&Size&Nx&Cx&Dx&Same&End&Site&Tail).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Ps:YRw s s child)by(repeat split;intros;reflexivity).
pose proof(ProofBatch0100.QA9.Move s child s x M Same Dx(Qbh.reached_byte_order _ _ _ _ Site)Ps)as Px.
unfold YcQq in Tail;cbn[Yh guestFn_create_finish panLang.body]in Tail.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs&p&ls&rt&val&z&last&Args&Look&_&Words&At&Fees& ->).
lazymatch type of Fees with evaluate(_,?st)=_=>set(a:=st)in Fees,At end.
rewrite(proj1 Mx)in Look.
pose proof(YbSq(strlit "words_of")eq_refl _ _ _ _ Look(set_locals ls(dec_clock x))z _(proj1 Mx)Words)as Read.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(evaluate_invariants _ _ _ _ Words)as(D&_&B&_).
assert(Pa:YRw s a child)by(exact(ProofBatch0100.QA9.Move s child x a Mx Read D B Px)).
assert(Aa:YF a child)by(unfold YF;change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord child));rewrite(f_equal snd Read:globals z=globals x),(f_equal snd Same:globals x=globals s);exact A).
assert(Na:Ya a(strlit "n")n)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx).
lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydq q rest a _ _(Ymh q eq_refl)Fees)as(b&Reg&Fees')end.
lazymatch type of Fees' with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydq q rest b _ _(Ymh q eq_refl)Fees')as(c&Bank&Install)end.
lazymatch type of Reg with evaluate(?q,_)=_=>pose proof(ProofBatch0100.QA9.fee_fields s child q eq_refl a None b Ma(conj Pa Aa)Reg I)as Pb end.
lazymatch type of Bank with evaluate(?q,_)=_=>pose proof(ProofBatch0100.QA9.fee_fields s child q eq_refl b None c(YQ _ _ _ _ Reg Ma)Pb Bank I)as Pc end.
assert(Visit:reached body s YDy c).
{ lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest a b Reg))as Next end.
exact(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ b c Bank)). }
assert(Nc:Ya c(strlit "n")n).
{ unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ylt(strlit "n")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ylt(strlit "n")q eq_refl _ _ _ Reg Logic.I)end;exact Na. }
assert(McSlot:FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg")).
{ lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ylt(strlit "msg")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ylt(strlit "msg")q eq_refl _ _ _ Reg Logic.I)end.
unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Message. }
pose proof(Yh8v false _ _ a b child Ma Fr Aa Reg)as Pay1.
pose proof(Yh8v true _ _ b c child(YQ _ _ _ _ Reg Ma)Fr(proj2 Pb)Bank)as Pay2.
assert(Eq:spendable a child=spendable s child).
{ change(spendable z child=spendable s child);unfold spendable,Ybi,Yj.
rewrite(f_equal fst Read:memory z=memory x),(f_equal fst Same:memory x=memory s);reflexivity. }
assert(Pay:spendable c child<=spendable s child)by lia.
exists n,c,last;refine(conj Visit(conj Nc(conj Size(conj Length(conj _(conj(proj2 Pc)(conj Pay(conj(proj1 Pc)(conj Install End))))))))).
unfold Ya;rewrite McSlot;exact Msg.
Qed.
End Qbrq.

Module Qbrr.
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
Import QIF QA9 Qbfx Qbrq QbiQ QbiS QpV QvS Q5J Qb6 Qqp QbiU Qar QY QT QU Qcx QZ Qap Qbh QaF QaC QQ Qab QJ Qac Qag Qaa QaR QN Qba Qgn Qad Qbp Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Opaque evaluate Yi guestAst.

 
Theorem Yh8x {F}(s en mid:state 64 F)child message hp:
YH child ->mapped en ->YF en child ->Yo en hp ->w2n hp<=w2n Yz ->
returned_deposit s en mid child message ->
exists c x y rv n key,
reached finish_body s(Yh guestFn_set_code)x/\
spendable x child<=spendable en child/\mapped c/\mapped x/\YRw en c child/\
Yj en child 128=panSem.Word n/\w2n n<=65536/\
Ya x(strlit "code")hp/\Ya x(strlit "code_len")n/\Ya x(strlit "addr")key/\
Yj x message 32=panSem.Word key/\
w2n hp+w2n n<=w2n Yz/\
table_heap_frame c x hp(Yab hp(n+n2w 8)%w) /\
globals x=globals c|+ (strlit "heap_ptr",ValWord(Yab hp(n+n2w 8)%w)) /\
(forall a,scratchStart<=w2n a ->memory x a=memory c a) /\
evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) /\
Yy mid=Yy y/\memaddrs mid=memaddrs y/\be mid=be y.
Proof.
intros Fr M A H Cap(_&d&done&ret&At&Ch&Ms&Pre&Run&End).
assert(Md:mapped d)by(change(mapped(Yl d));rewrite Pre;exact M).
assert(Ad:YF d child)by(change(YF(Yl d)child);rewrite Pre;exact A).
destruct(Yh8w d done child message ret Fr Md Ad Ch Ms Run)
as(n&c&last&Visit&Narg&Small&Size&Msg&Active&Pay&Fee&Install&Back).
pose proof(path_mapped _ _ _ _ Md Visit)as Mc.
assert(C:YRw en c child)by(change(YRw(Yl d)c child)in Fee;rewrite Pre in Fee;exact Fee).
assert(Hc:Yo c hp)by(unfold Yo;rewrite(proj1 C);exact H).
destruct(YgrM c last hp n ret Mc Hc Cap Narg Small Install)
as(x&y&rv&Site&Code&Len&Limit&Heap&Globals&Body&Close& (m&key&LocalMsg&Addr&Cell) &High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as<-.
pose proof(Yn _ _ _ _ _ _ Visit Site)as Enter.
exists c,x,y,rv,n,key.
assert(Deb:spendable x child<=spendable en child).
{ change(spendable c child<=spendable(Yl d)child)in Pay;rewrite Pre in Pay.
assert(Same:spendable x child=spendable c child).
{ destruct Fr as(Lo&Roof&_);change(w2n child+280<=2965299200)in Roof.
unfold spendable,Ybi,Yj;rewrite !High by(change(w2n Yz)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
now rewrite Same. }
split;[exact(Yn _ _ _ _ _ _ At Enter)|split;[exact Deb|]].
refine((conj Mc(conj(path_mapped _ _ _ _ Md Enter)
(conj C(conj _(conj Small(conj Code(conj Len(conj Addr(conj Cell(conj Limit(conj Heap(conj Globals(conj High(conj Body _))))))))))))))).
- change(Yj(Yl d)child 128=panSem.Word n)in Size;rewrite Pre in Size;exact Size.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Install)as(Di&_&Bi&_).
rewrite(f_equal(@Yy _)End:Yy mid=Yy done),<-Back,
(f_equal(@Yy _)Close:Yy last=Yy y).
split;[reflexivity|split].
+rewrite(f_equal(@memaddrs _ _)End:memaddrs mid=memaddrs done),D,
<-(f_equal(@memaddrs _ _)Close:memaddrs last=memaddrs y),Di,(proj2 Mc),(proj2 Md);reflexivity.
+rewrite(f_equal(@be _ _)End:be mid=be done),B,
<-(f_equal(@be _ _)Close:be last=be y),Bi,(reached_byte_order _ _ _ _ Visit);reflexivity.
Qed.

Section Install.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yg1 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Theorem Yh8y(s en mid:state 64 F)child message:
mapped en ->YF en child ->YH child ->G en ->Live en ->
returned_deposit s en mid child message ->
exists x y rv hp len key,
reached finish_body s(Yh guestFn_set_code)x/\
spendable x child<=spendable en child/\table_heap_frame en x hp(Yab hp(len+n2w 8)%w) /\mapped x/\G x/\Live x/\YF x child/\
Yo x(Yab hp(len+n2w 8)%w) /\
Ya x(strlit "code")hp/\Ya x(strlit "code_len")len/\Ya x(strlit "addr")key/\
Yj x message 32=panSem.Word key/\w2n len<=65536/\w2n hp+w2n len<=w2n Yz/\
Yb6 en x bs tx msg fence first/\Yfu en x tx msg/\YqM en x bs tx msg/\
Yglw en x child/\Yj x child 160=panSem.Word(n2w 0) /\
evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) /\
Yy mid=Yy y/\memaddrs mid=memaddrs y/\be mid=be y.
Proof.
intros M A Fr Ge Le Ret.
pose proof(proj1(proj1 Ge))as(hp&os&fs&ws&H&Al&Cap&_).
destruct(Yh8x s en mid child message hp Fr M A H Cap Ret)
as(c&x&y&rv&len&key&At&Pay&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YYY en c x child _ _ Fr Fee Heap)as Step.
destruct(YgrO head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor en x _ _ M Ge Le Step(eq_trans Gl(f_equal(fun g=>g|+ (strlit "heap_ptr",ValWord(Yab hp(len+n2w 8)%w))) (proj1 Fee))))as(Gx&Lx).
destruct(YgrI en x bs pl rows n bo arr tx log builder msg fence first _ _ Step
(Yp3 en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge))))as(P&C&R).
destruct(YgrJ en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yj x child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }
exists x,y,rv,hp,len,key.
split;[exact At|split;[exact Pay|split;[exact Step|]]].
exact((conj Mx(conj Gx(conj Lx(conj Ax(conj(table_heap_after _ _ _ _ Step)
(conj Code(conj Len(conj Addr(conj Cell(conj Small(conj Bound(conj P(conj C(conj R(conj Safe(conj Zero(conj Body Back)))))))))))))))))).
Qed.
End Install.
End Qbrr.

Module Qbrs.
Import QcB QdE.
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
Import QbiW Qhh Qbrr Qbfx QpV QvS Qef Q7a QbiM Qbj3 QbiV Qbj4 QY QT Qcx Qan QZ Qap QaC QQ Qa8 Qai QJ Qaa QN QG Qba Qgn Qd0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yh8z input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg1 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped en ->G en ->Live en ->YBm en child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yaj bs tx ->
YcB bs tx msg fence first en child ->Yj en child 112=panSem.Word message ->
YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n rec ->
returned_deposit s en mid child message ->
spendable mid child<=spendable en child.
Proof.
intros D start G Live main Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Loc Msg Fr Rlo Gap Sp Low Ret.
destruct Child as((A&Cur& (ew&Empty) &Stack) &Buf&Links&Reads).
destruct(Yh8y head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia)Array ltac:(lia)s en mid child message M A Fr Ge Le Ret)
as(x&y&rv&hp&len&key&At&Pay&Heap&Mx&Gx&Lx&Ax&H&Code&Len&Addr&Cell&_&_&Res&Calls&R&Safe&Zero&Body&Back&Dom&Byte).
assert(Sep:Ycv bs tx msg fence first x key).
{ destruct Loc as(pm&addr&Ptr&Field&Held&Where).
rewrite Msg in Ptr;injection Ptr as<-.
assert(E:Yj x message 32=Yj en message 32).
{ destruct Where as[->|Above];[exact(proj1 Calls)|].
unfold Yj;apply(proj1 Safe);[pose proof(proj1 Fr);lia|exact(YKY _ _ Fr(or_intror Above))]. }
rewrite E,Field in Cell;injection Cell as<-.
destruct Held as[K|K];[now left|right;exact(Yb9 en x bs tx msg fence first addr Res K)]. }
pose proof(Yn _ _ _ _ _ _ Path At)as Hit.
pose proof(YgsI start x y rv Map Base(Yn _ _ _ _ _ _ Sys Hit)Body)as Scratch.
destruct(R Reads)as(Rx&Cells).
assert(Cx:YBm x child rec bs tx msg).
{ split;[split;[exact Ax|split;[rewrite(proj2 Safe)by(cbn;tauto);exact Cur|split]]|split].
- exists ew;rewrite(proj2 Safe)by(cbn;tauto);exact Empty.
- exact(Ygm5 en x child child Safe Fr(or_introl eq_refl)Stack).
- exact(recovery_buffer en x child child Safe Fr(or_introl eq_refl)Buf).
- split;[exact(Y73 en x child child Safe Fr(or_introl eq_refl)msg Cells Links)|exact Rx]. }
pose proof(YgsH input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key
Yc8 Yc7 YG rv D Map Sys Hit U P Time Gx Lx Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch(conj Sponge(N.le_refl _))Body)as(Effect&Wxy).
pose proof Effect as(Gy&Ly&_).
pose proof(YgrV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)
y mid(YQ _ _ _ _ Body Mx)Gy Ly Back Dom Byte)as End.
destruct(YgrQ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y mid Effect End)
as(Gm&Lm&Prot&Pr&Ca&Rep).
pose proof(YgrD x mid child rec bs tx msg Fr Prot Rep Cx)as Cm.
destruct(Prot sp ltac:(rewrite(proj2 Safe)by(cbn;tauto);exact Sp))as(W&K&Dt&Grow).
assert(Same:spendable mid child=spendable x child).
{ unfold spendable,Ybi,Yj.
destruct Fr as(_&Roof&_);assert(B:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite !W by(rewrite Yq by lia;lia);reflexivity. }
now rewrite Same.
Qed.
End Qbrs.

Module Qbrt.
Import QcB QdE.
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
Import HostMemory.
Import asm.
Import extra.
Import Qqm QIF Qbfy Qbj6 Qbrs Qbfx Q3a QpV QvS Qbfs QbQ8 Qef Q7a Qb6 Qqp Qbfr Qbfp QUF QbiM QbfY QbfZ Qar QY QT QU QjB Qcx Qpt Qan QZ QaF QaC QQ QOb Qa8 Qab Qai QJ Qac QaS Qbz Qaa QN QG Qgn Qd0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yh90 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg1 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yaj bs tx ->
YcB bs tx msg fence first s child ->Yj s child 112=panSem.Word message ->
Yuo s child rec ->
YB7 bs pl rows n bo arr tx log buf msg fence first s ->
Yry before s child rec parent prev(n2w 2)message rest ->
YPu head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
exists mid u last,spendable mid child<=spendable s child/\(exists sn,reached finish_body s Ycr sn/\Yl sn=Yl s/\
Ya sn(strlit "kind")(n2w 2) /\Ya sn(strlit "child")child/\Ya sn(strlit "msg")message/\
evaluate(Ycr,sn)=(None,mid) /\returned_deposit s sn mid child message) /\
YEo s mid bs tx msg fence first/\
memaddrs mid=memaddrs s/\(forall low,YaJ low(globals s) ->YaJ low(globals mid)) /\
G mid/\Live mid/\YBm mid child rec bs tx msg/\Yj mid child 160=panSem.Word(n2w 0) /\
mapped mid/\Yfu s mid tx msg/\YqM s mid bs tx msg/\
(forall a,w2n rec<=w2n a ->Y95 child a ->memory mid a=memory s a) /\
(forall name,List.In name[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals mid)name=FLOOKUP(globals s)name) /\
reached finish_body s Yd4 u/\
Ya u(strlit "child")child/\Ya u(strlit "kind")(n2w 2) /\Ya u(strlit "msg")message/\
Yl u=Yl(Yfj mid parent prev) /\
evaluate(Yd4,u)=(Some result,last) /\Yl last=Yl z/\
Ya u(strlit "child_mark")(Yaa(memory s)rec 48) /\
Ya u(strlit "child_mem_mark")(Yaa(memory s)rec 56) /\
YH1 s u parent prev bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
(_&_&sp&_&_&Sp&Low&_)
(J&ev&r&p&pr&kind&m&Stack&_)
(_&_&_&Fc&Rlo&Rhi&Above&Fp&Top&A&Cur&Link)
(en&mid&Site&Frame&Kind&Ch&Ms&Pre&Le&Ge&Ret&Next).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as M.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev&Rc0&_);unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite Cur in Rc0;injection Rc0 as<-.
pose proof(YQz s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)as Reads.
assert(Child:YBm s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-;exact B.
- destruct J as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-;exact Links. }
pose proof(YgrD s en child rec bs tx msg Fc(YK8 s en(Ymx s en Frame))
(YyQ s en bs tx msg Frame)Child)as Ce.
assert(Loce:YcB bs tx msg fence first en child)by exact(YfT bs tx msg fence first s en child Frame Loc).
pose proof(Yh8z input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp
D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold Yj;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret)as Pay.
destruct(YgsK input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp
D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold Yj;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret)
as(Kept&Dm&Grow&Gm&Lm&Cm&Zero&Pres&Records&Replay&High&Keys).
assert(Hi:forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory s a).
{ intros a H L;rewrite<-Mem;exact(High a H(YKY child a Fc L)). }
destruct Fp as(Lp&Roof&_).
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(R8:Yj mid rec 8=panSem.Word prev).
{ rewrite<-(proj1(proj2 Link));unfold Yj;apply Hi;rewrite Yq by lia;lia. }
destruct(Next R8)as(u&last&At&Ev&Rc&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer).
exists mid,u,last.
split;[change(spendable mid child<=spendable(Yl s)child);rewrite<-Frame;exact Pay|].
split. { exists en;do 6(split;[assumption|]);exact Ret. }
split.
{ refine(YgkU s en mid bs tx msg fence first(Ya1 _ _ _ _ _ _ _ Frame)_ Kept).
intros owns Rt b size Own L a C;now rewrite Mem. }
split;[exact(eq_trans Dm(f_equal(@memaddrs _ _)Frame))|].
split;[rewrite Gl in Grow;exact Grow|].
refine(conj Gm(conj Lm(conj Cm(conj Zero(conj(YQ _ _ _ _ Pre Me)
(conj(YgB s en mid tx msg(Ygy s en tx msg Frame)Records)
(conj(YzC s en mid bs tx msg(YyQ s en bs tx msg Frame)Replay)
(conj _(conj _(conj At(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark(conj Buffer _)))))))))))))))))).
{ intros a B Out;rewrite(High a B Out);exact(f_equal(fun z=>z a)Mem). }
{ intros name I;rewrite(Keys name I),Gl;reflexivity. }
assert(Mu0:memory u=memory mid)by exact(f_equal(@memory _ _)U).
refine(conj Ev(conj Rc(conj _(conj _(conj _ _))))).
- intros a([(i&Small& ->)|HighA] &_);rewrite Mu0;apply Hi;try rewrite Yq by lia;lia.
- refine(YeL s en u _ _ _ _ _(Ya1 _ _ _ _ _ _ _ Frame)_).
refine(YeL en mid u _ _ _ _ _ Pres _).
exact(YeL _ _ _ _ _ _ _ _(proj1(YglN mid parent prev bs tx msg fence first))
(Ya1 _ _ _ _ _ _ _ U)).
- intros i I;unfold Yj;rewrite Mu0,<-Mem;destruct I as[<-|I];[exact(proj1 Records)|].
exact(proj2(Replay(proj1(YyQ s en bs tx msg Frame Reads)))i ltac:(cbn in I;lia)).
- intros i I;unfold Yj;rewrite Mu0;apply Hi;rewrite Yq by lia;lia.
Qed.
End Qbrt.

Module Qbru.
Import QcB QdE.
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
Import HostMemory.
Import asm.
Import extra.
Import Qqm Qbro QbiJ Qbfy QpV Qbrp Qbj8 Qbrt QvS Qbfs QbQ8 Qef Q7a QHg Qbfr Q83 Qbi9 QUF QbR Qar QY QT Qcx Qan QZ QaF Qn5 QaC QQ QJN QOb Qa8 Qai QJ Qac QaS Qoy QaR QN QdB QG Qba Qgn Qd0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yh91 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg1 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yaj bs tx ->
YcB bs tx msg fence first s child ->Yj s child 112=panSem.Word message ->
Yuo s child rec ->
YB7 bs pl rows n bo arr tx log buf msg fence first s ->
Yry before s child rec parent prev(n2w 2)message rest ->
YPu head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
Yk8 s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
YH1 s z parent prev bs tx msg fence first/\
Yj z parent 32=Yj s parent 32/\spendable z parent<=spendable s parent+spendable s child.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow.
split.
{ exact(proj1(normal_finish input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal Bank Pl Bo Flow)). }
destruct(Yh90 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)
as(mid&u&last&ChildPay&_&LowCells&Domain&Grow&Gm&Lm& (St&Bm&Links&Reads) &Zero&Mid&
Records&Replay&High&Keys&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(High a ltac:(lia)(YKY child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(Yp3 mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Yg7X mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;
destruct Fr as(H&EndP&_);rewrite Yq by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YTU mid parent).
{ apply(Ydge s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YPw mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(Yfj mid parent prev)).
unfold Yfj;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Zero. }
set(Credit:=fun y:state 64 HostMemory.HostMemory=>Yj y parent 32=Yj s parent 32/\spendable y parent<=spendable s parent+spendable s child).
change(Credit(Yl z));rewrite<-End;change(Credit last).
refine(Yh8u parent prev Gap Credit _ u last child ew result Um Ku Cu Eu Fu Fr(proj1 Initial)_ Flow Dispatch).
{ intros a b Same;unfold Credit,spendable,Ybi;rewrite !Same by(cbn;tauto);auto. }
intros x y o Eq Name _ Arm Ok.
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yed x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:Yk8 x parent prev).
{ apply(Yzf s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yag true::Yiy) ->
FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(Yfj mid parent prev)).
unfold Yfj;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yiy,YlS in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply Yu4;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(YglU s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,YaJ low(globals s) ->YaJ low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(YgrA s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX
(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)
ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns&Rt&Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O&Lb);exact(LowCells owns Rt b len O Lb a C)))
as(Cx&Px&Lx).
pose proof Tables as(h&os&fs&ws&_&_&_&_&_&FM&_).
destruct(Yg0l x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own&Fl).
destruct(Yh8t head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok)as(Len&Pay).
unfold Credit;split.
- rewrite Len;unfold Yj;rewrite MemX;apply Slot;lia.
- assert(EqParent:spendable x parent=spendable s parent).
{ unfold spendable,Ybi;rewrite<-(Slot 64 ltac:(lia)),<-(Slot 192 ltac:(lia));unfold Yj;now rewrite MemX. }
assert(C:spendable x child=spendable mid child)by(unfold spendable,Ybi,Yj;now rewrite MemX).
lia.
Qed.
End Qbru.

Module Qbrv.
Import QcB QdE.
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
Import HostMemory.
Import asm.
Import extra.
Import QIF Qbfy QpV Qbru QvS Qbfs Qef Qb6 Qqp Qbfr Q83 QUF Qdg QY QT Qcx Qan QZ QaF QaC QQ Qa8 Qai QJ QN QG Qgn Qd0 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yh92 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg1 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yaj bs tx ->
YbR start before ->Yj4 before s ->Yfu before s tx msg ->Yb6 before s bs tx msg fence first ->
YcB bs tx msg fence first before child ->Yj before child 112=panSem.Word message ->
YB7 bs pl rows n bo arr tx log buf msg fence first s ->
Yry before s child rec parent prev(n2w 2)message rest ->
YPu head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
Yk8 s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
YH1 s z parent prev bs tx msg fence first/\
Yj z parent 32=Yj s parent 32/\spendable z parent<=spendable s parent+spendable s child.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow.
pose proof Return as((Ev&Cur&_) &_&_&Fr&_).
destruct Bank as(e&r&tail&root&stack& ((A&C&_) &Ex&_) &_).
unfold YF in A;rewrite Ev in A;injection A as<-.
rewrite Cur in C;injection C as<-.
destruct Protection as(High&Keys&_).
assert(WordKeep:forall i,i<=232 ->Yj s child i=Yj before child i).
{ intros i Small;unfold Yj;apply High.
destruct Fr as(Lo&Hi&_);change(w2n Yz)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
assert(LocS:YcB bs tx msg fence first s child).
{ refine(Ygiz bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yz)with scratchStart;pose proof(proj1 Fr);lia. }
refine(Yh91 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS
(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow).
destruct Ex as(b&cap&top&B&K&T&H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
End Qbrv.

Module Qbrw.
Import QcB QdE.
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
Import HostMemory.
Import asm.
Import extra.
Import QIF Qbfy QbrX Qbrk QpV Qbrn Qbrj Qbrv QvS Qbfs Qef Qb6 Qqp Qbfr Q83 QUF Qdg QY QT Qcx Qan QaC QQ Qa8 Qai QJ QN QG Qgn Qd0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yh93 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg1 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yaj bs tx ->
YbR start before ->Yj4 before s ->Yfu before s tx msg ->Yb6 before s bs tx msg fence first ->
(kind=n2w 2 ->YcB bs tx msg fence first before child/\Yj before child 112=panSem.Word message) ->
YB7 bs pl rows n bo arr tx log buf msg fence first s ->
Yry before s child rec parent prev kind message rest ->
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
evaluate(finish_body,s)=(Some result,z) ->
Yk8 s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
YH1 s z parent prev bs tx msg fence first/\
Yj z parent 32=Yj s parent 32/\spendable z parent<=spendable s parent+spendable s child.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ exact(Yh8s head before s z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
child rec parent prev kind message rest result Return Other Room M Pl Bo Gs Parked Flow Run). }
destruct(classic(YPu head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target&Msg).
exact(Yh92 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass
Target Msg Parked Return Normal Room Pl Bo Flow).
- pose proof Return as(Chain&_&_&_&Lo&_).
destruct(Yh8K start before s child rec _ Bank Chain Lo Protection)as(Cs&Geo).
refine(Yh8n before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest M Room Parked Return Flow _ Fail).
exact(Yh8m head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End Qbrw.

Module Qbrx.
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
Import QkN Qbfy Qb4H Qb8f QpV Qto QbR9 Qok QbQC QvS QbQp Qbfs Qb6 Qqp Qbaz Q83 QUF Qb8E Qdg Qar Qb8 QY Qh0 QmT QZ QaX QaM QaC Qpd QQ Qab QJ Qac Qy3 QaR QN Qba QuA Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Pop.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64).

Theorem Yh94(start head pre x ep en:S)cell dir floor packet stop child0 rec0 p0 prev0 k0 msg0 tail:
mapped(dec_clock pre) ->
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock pre) ->
Yg1 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
YfA start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->
YbR start pre ->
YeM bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) ->
(forall rec p,Yxo pre rec p ->YgXt pre bs tx msg fence first p rec) ->
reached YV(dec_clock pre)Ybv x ->Yl x=Yl pre ->
evaluate(epilogue_call,x)=(None,ep) ->Yl en=Yl ep ->
eval ep YkW=Some(ValWord(n2w 0)) ->
Yry pre en child0 rec0 p0 prev0 k0 msg0 tail ->
Yk8 en p0 prev0/\YB7 bs pl rows n bo arr tx log buf msg fence first en/\
Yb6 pre en bs tx msg fence first/\
Yg1 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en.
Proof.
intros Mp Gp Lp Fit Before After Low Addr Pl Bo Sep Buffer Joint Old Site X Epi Same Test HeadParent.
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock pre)x X Gp)as Gx.
pose proof(YxP bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre x X Lp)as Lx.
assert(Cut:clock x<=clock pre)by(pose proof(YaE _ _ _ _ Site)as P;change(clock x<=clock pre-1)in P;lia).
destruct(Y80 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YQ _ _ _ _ Epi M)).
pose proof(Yoy x ep en High(Ymx ep en Same))as Hentry.
pose proof(YtU start pre x X Cut Buffer)as Bank.
pose proof HeadParent as(Chain&Link0&_&Fc&_&_&Above&Fp&Gap&Child&Cont&EnLink).
pose proof(proj1(proj2 Chain))as Cur0.
split.
{ pose proof(YfG1 start pre child0 rec0 p0 prev0 tail
(proj1(proj1(proj1 Sep)))Chain)as Bk.
destruct(proj1(YcNK pre p0 prev0 tail)(proj1(proj1(Bool.andb_true_iff _ _)Bk)))
as((base&sp&cap&B&_&K&_&_&Side) &Room).
assert(Slot:forall i,i<=232 ->Yj en p0 i=Yj pre p0 i).
{ intros i Small;unfold Yj;rewrite(proj1 Hentry).
- now rewrite(f_equal(@memory _ _)X:memory x=memory pre).
- destruct Fp as(LowP&Roof&_);change scratchEnd with 2965299200 in Roof.
change(w2n Yz)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- unfold Yiq,Ybi;rewrite !Slot by lia;exact Room.
- intros a c Ab Ac.
rewrite Slot,B in Ab by lia;injection Ab as<-.
rewrite Slot,K in Ac by lia;injection Ac as<-;exact Side. }
assert(Reservations0:Yb6 pre en bs tx msg fence first).
{ exact(YeL _ x _ _ _ _ _ _(Ya1 _ _ _ _ _ _ _ X)
(YeL x ep en _ _ _ _ _ Pres(Ya1 _ _ _ _ _ _ _ Same))). }
split.
2:{ split;[exact Reservations0|exact(Ygm6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep en M Lx Before After Low Addr Epi Same)]. }
pose proof(Old rec0 p0(ex_intro _ child0(ex_intro _ rec0(ex_intro _((p0,prev0)::tail)
(conj Chain(or_introl eq_refl))))))as Ready.
destruct(YzH start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
X Bank Sep)as(Head&_&All).
assert(Saved:YglW bs pl rows n bo arr tx log buf msg fence first x).
{ split;[exact(Ypn bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)x X Joint)|].
intros child rec parent prev kind message rest Current Link.
pose proof(proj1(proj2 Current))as Rc.
pose proof(f_equal(@memory _ _)X:memory x=memory pre)as Mem.
rewrite(f_equal(@globals _ _)X:globals x=globals pre),Cur0 in Rc;injection Rc as<-.
pose proof(proj1 Link)as P;rewrite Mem,(proj1 Link0)in P;injection P as<-.
destruct Ready as(L&O&R).
split;[exact(Ynu _ _ _ _ Mem L)|split;[now rewrite Mem|]].
split;[exact(Ysy _ _ _ _ _ _ _ _ X R)|].
intros b len Seg;left;exact(packet_journal x p0 bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)
msg fence first(w2n packet+96)b len(All child rec0 _ Current p0 prev(or_introl eq_refl))(or_introl Seg)). }
pose proof(YzC x ep en bs tx msg Replay(YyQ ep en bs tx msg Same))as Ext.
pose proof(Yp3 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(YeL x ep en bs tx msg fence first Pres(Ya1 ep en bs tx msg fence first Same))as Reservations.
pose proof(Yf2e x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:YgA4 bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(Yf3x x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)owns b len Lx RT O S). }
exact(YglX bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt
(proj1(proj1(proj2 Gen)))ReservedWords(Yeta x ep en log Same Pass)Seed Saved).
Qed.
End Pop.
End Qbrx.

Module Qbry.
Import QcB QdE.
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
Import HostMemory.
Import asm.
Import extra.
Import QIF QblM QbrT Qbb5 QbjB Qbrw Qbrx QpV QvS Q8t Qqp QT Qan QaX QaC QQ Qa8 Qab Qai QJ Qaa QN QG Qd0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yh95 input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg1 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YV(dec_clock pre) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yaj bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G pre ->Live pre ->
YAm bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->
Yey bs tx msg fence first pre ->
Yh87 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp(Sep&Bank&Joint)Ready
mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as Mp.
destruct(Yh94 bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint
(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)
as(Room&Entry&Pass&Le).
pose proof(YgsO bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site)
(YxP bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)
Before After Low Addr Epi)as Restore.
pose proof(YgB pre mid en tx msg(Ygy pre mid tx msg X)
(YgB mid ep en tx msg Restore(Ygy ep en tx msg Same)))as Calls.
refine(Yh93 input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind
D Map Base Sys(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit)))
Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return
M Gen Le Fit Low Addr Run Room Pl Bo Flow).
intros Eq;subst kind;destruct Return as(Chain&Link&_).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YgYa pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End Qbry.

Module Qbrz.
Import QlK.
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

Import Qnp QbrT Qo3 QbrE Qbry Qbr4 QpV Q6d Qhl Qga QvS Q8t Qdg Qar QT Qau Qan QaJ Qc4 QaX Qbe Qb4 Qak QcO QaC QbB Qa4 QQ QaL Qa8 Qcm Qai QaE Qcu QJ Qaa QN Qi5 QG Qat Qd0 Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yg1 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Definition Yh96 cut:Prop:=
(forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->clock y=cut+1 ->
YbR start x ->Y8 x ->
forall base credit,YCE x base credit ->credit<=30000002 ->
source_work YI YV(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->
forall pc(b:word 8),eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->
~Yuc(dec_clock x)b ->~YtV(dec_clock x)b ->List.In(w2n b)Yh88 ->
YBs y base/\YEx x y credit).

Definition Yh97(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=
forall cut,lower<=cut ->YA1 start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cut ->YqX head cut ->
Yh7h start head bs pl rows n bo arr tx log buf msg fence first Extra cut/\
(Yh7h start head bs pl rows n bo arr tx log buf msg fence first Extra cut ->
(forall prev,cut=prev+1 ->lower<=prev ->Yh96 prev) /\
Yh7P start head cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\
Yh7N bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head cut).

Theorem Yh98(Extra:S->Prop)lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
w2n YG<=w2n pl ->Ybc start pl ->Yaj bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
(forall x,Extra x ->G x/\Yey bs tx msg fence first x/\
Yfy x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)) ->
Yh97 Extra lower ->Yh8B start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address Extra lower.
Proof.
intros D Equal main M Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble Order Fit Low Addr Pl Bo Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads&Next);split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Writers&Rest);split;[|exact Rest].
intros prev Eq Bound;split;[|exact(Writers prev Eq Bound)].
intros x y j Pr On Run Again TimeY Meter Clean.
destruct(YeQ x On)as(w&Guard&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
assert(Above:cut<clock x)by lia.
pose proof(Earlier x Pr On Above)as Boundary.
destruct(Extract x(proj1(Heads x Pr On Above)))as(Gx&Read& (_&Active) &_).
assert(L:Live x).
{ destruct Boundary as(_& (ev&rec&tail&root&stack& ((E&_) &_) &_) &_).
destruct(Active ev E)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
pose proof(Yn _ _ _ _ _ _ Path(Yck head x Pr))as Visit.
assert(Iter:reached main sys YV(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).
rewrite Equal in M,Sys,Unp,P,Nibble,Boundary.
exact(Yh95 input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D M(Qau.Yae guestAst _ s0 D)Sys Iter Unp P Time PL Before After Output Array Floor Sponge Nibble(Ykc input ctxt s0 k sys driver head D Sys Path)Order Fit Low Addr Pl Bo Gx L Boundary Read).
Qed.
End Cleanup.
End Qbrz.

Module Qbs0.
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

Import QjA Qnp QbrT Qo3 QbrE QbrW Q6Y Qbr4 Qb7z QpV QbVm Q6d Qhl Qga QvS Q8t Qx2 QbVi Qbrz Qdg Qar QT Qan QaJ Qc4 QaX Qbe Qb4 Qak QaF QcO QaC Qpd QbB Qa4 QQ QaL Qa8 Qcm Qab Qai QaE Qcu QJ Qaa QN Qi5 QG Qat Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yg1 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Definition Yh99 cut:Prop:=
(forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->clock y=cut+1 ->
YbR start x ->Y8 x ->
forall base credit,YCE x base credit ->credit<=30000002 ->
source_work YI YV(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->
forall pc(b:word 8),eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->
~Yuc(dec_clock x)b ->~YtV(dec_clock x)b ->List.In(w2n b)[240;241;242;244;245;250] ->
YBs y base/\YEx x y credit).

Definition Yh9A(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=
forall cut,lower<=cut ->YA1 start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cut ->YqX head cut ->
Yh7h start head bs pl rows n bo arr tx log buf msg fence first Extra cut/\
(Yh7h start head bs pl rows n bo arr tx log buf msg fence first Extra cut ->
(forall prev,cut=prev+1 ->lower<=prev ->Yh99 prev) /\
Yh7P start head cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\
Yh7N bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head cut).

Theorem Yh9B(Extra:S->Prop)lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n YG<=w2n pl ->Yaj bs tx ->
(forall x,Extra x ->G x/\Yey bs tx msg fence first x/\
Yfy x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\
exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb) ->
Yh9A Extra lower ->
Yh97 start head bs pl rows n bo arr tx log buf msg fence first packet address Extra lower.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge Order Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads&Next);split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Writers&Rest);split;[|exact Rest].
intros prev Eq Bound x y j Pr On Run Again TimeY Bank Arena base credit Meter Limit Work NC pc b Pc Fetch NE NS Bytes.
destruct(N.eq_dec(w2n b)255)as[Kind|Other].
2:{ refine(Writers prev Eq Bound x y j Pr On Run Again TimeY Bank Arena base credit Meter Limit Work NC pc b Pc Fetch NE NS _).
unfold Yh88 in Bytes;cbn[List.In]in Bytes|-*;intuition congruence. }
destruct(YeQ x On)as(w&Guard&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
assert(Above:cut<clock x)by lia.
destruct(Earlier x Pr On Above)as((((_&X) &CR) &_) &_&Joint).
destruct(Extract x(proj1(Heads x Pr On Above)))as(Gx&Read&Old&kb&Layout).
pose proof(Yn _ _ _ _ _ _ Path(Yck head x Pr))as Visit.
assert(Iter:reached main sys YV(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).
refine(Yh8J start x y base credit j pc b M(Yn _ _ _ _ _ _ Sys Visit)On Run Bank Arena Meter Limit Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(X ev rec tail Cs)as((l&Xs) &_).
destruct(Ypn bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)x eq_refl Joint)as(Ix& (child&r&aa&ak&Fr&Small&Gap&St&L) &_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(E' &R' &_).
change(YF x child)in E';change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord r))in R'.
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Bal:Ycc en root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak en).
{ apply(Yf6 en x en root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak Frame).
refine(conj Nest(conj(conj Xs(conj(CR ev rec tail Cs)_))(conj(conj(proj1(proj1 Xs))L)Ix))).
intros p _;now rewrite(f_equal(@memory 64 _)Frame:memory en=memory x). }
pose proof(YvV bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x en Frame Old)as Good.
destruct(Ynn bs tx msg fence first x en Frame Read)as(Loc&Marks&_).
pose proof(proj1(proj1(proj1(proj1(proj1(proj2 Bal))))))as Act.
unfold w2w in Fe;rewrite Kind in Fe.
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
rewrite Equal in Sys,U,P.
exact(Yh8I input ctxt s0 k main sys en u start address(w2n packet+96)kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Sys U P Ms(Yn _ _ _ _ _ _ Iter Inside)Fe Bal(Loc ev Act)Order ltac:(lia)Time
(Yjb start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
(Y7I msg tx x en(f_equal(@memory 64 _)Frame) (proj1(proj2 Gx)))Marks(proj1(proj1 Good)ev Act)Call).
Qed.
End Cleanup.
End Qbs0.

Module Qbs1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q0S QT Qkd Qfb Qb3 Qan Qaj Qyr QQ Qa8 Qfv Qab Qai Qao QJ Qk5 Qaa QN QbGM QG Qam.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yh9C input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
w2n rec+104<=w2n ev ->Yay x ev rec ->
Yet x bs pl rows n bo arr tx log builder msg fence first ->
YN site(strlit "ext_code_of")args ->reached(YdK(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YEO bs tx(set_locals ls(dec_clock x)) ->forall a,w2n rec<=w2n a ->memory z a=memory x a.
Proof.
intros D start main Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgI Yg6 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base&cap&top&_&_&Sp&Le&_).
pose proof(YcD x ev rec St)as Low.

intros a Bound.
exact(Yfef input ctxt s0 k sys sys en z target v a top lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
End Qbs1.

Module Qbs2.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbr QaN Qa5w QJ Qac QN.
Open Scope N_scope.

 
Section Relation.
Context {F:Type} (rel:state 64 F->state 64 F->Prop).
Definition Yh9D(s t:state 64 F):=rel(Yl s)(Yl t).
Hypothesis path_refl:forall s,Yh9D s s.
Hypothesis path_trans:forall s u t,Yh9D s u->Yh9D u t->Yh9D s t.
Definition Yh9E root(start:state 64 F)f:=forall s args p ls rt t v,
entry_call s f args p ls rt ->reached root start p(set_locals ls(dec_clock s)) ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->Yh9D s t.
Local Opaque evaluate Yi.
Lemma Yh9F root(start:state 64 F)allow
(env:forall f,allow f=true ->Yh9E root start f)
p:straight_gas allow p=true ->forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->Yh9D s t.
Proof.
induction p;cbn[straight_gas];try discriminate.
- intros _ s t R E;rewrite evaluate_eqn in E;injection E as<-;apply path_refl.
- intros H s t R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:Run;[discriminate|].
eapply path_trans;[eapply IHp1;[exact A|eapply reached_child;[exact R|apply seq_left_run]|exact Run]|
eapply IHp2;[exact B|eapply reached_child;[exact R|apply seq_right_run,Run]|exact E]].
- intros H s t R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval s e)as[[[w]| | ]|]eqn:Guard;try discriminate.
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ _ _ _ _ Guard))as At.
destruct(negb _)eqn:Take;[exact(IHp1 A _ _ At E)|exact(IHp2 B _ _ At E)].
- destruct o as[[[dst|] [h|]]|];try discriminate.
intros H s t R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0)eqn:Clock;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u]eqn:Run;[destruct r|];try discriminate.
destruct(negb _)eqn:Shape;[discriminate|];injection E as<-.
assert(Enter:entry_call s m l body ls rt)by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,Clock]]).
eapply(env m H s l body ls rt u _ Enter);[eapply reached_child;[exact R|eapply called_run;exact Enter]|exact Run].
Qed.

Lemma Yh9G root(start:state 64 F)allow
(env:forall f,allow f=true ->Yh9E root start f)mark target u p s:
caller_path mark target u p s ->prefix_gas mark allow p=true ->reached root start(before_mark mark p)s ->Yh9D s u.
Proof.
induction 1;intros Checked R;[apply path_refl| | |].
- cbn[before_mark]in R;cbn[prefix_gas]in Checked;rewrite H in Checked,R;eapply IHcaller_path;[exact Checked|eapply reached_child;[exact R|eapply dec_run;eassumption]].
- cbn[before_mark]in R;cbn[prefix_gas]in Checked;rewrite H in Checked,R;apply Bool.andb_true_iff in Checked as[A B].
eapply path_trans;[eapply Yh9F;[exact env|exact A|eapply reached_child;[exact R|apply seq_left_run]|exact H0]|
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply seq_right_run;eassumption]]].
- cbn[before_mark]in R;cbn[prefix_gas]in Checked;rewrite H in Checked,R;apply Bool.andb_true_iff in Checked as[A B].
pose proof(env _ A _ _ _ _ _ _ _ H0(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ H0))H1)as Step.
assert(Rest:Yh9D(set_var k v(set_locals(locals s)mid))u)by
(eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply continuation_run;eassumption]]).
exact(path_trans s mid u Step Rest).
Qed.

End Relation.
End Qbs2.

Module Qbs3.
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
Import QmG Qog QU QqM Qx7 Qap Qak QiG QaE QJ Qac QN QaZ Qat Qkl Ql5 Qay.
Open Scope N_scope.
Theorem Yh9H {F}(s t:state 64 F)ev empty flag gas:
Ya s(strlit "gas")gas ->
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
flag=ValWord(n2w 0) /\exists u last,Ya u(strlit "gas")gas/\reached Ybn s YPE u/\
evaluate(YPE,u)=(Some(panSem.Return flag),last) /\Yl t=Yl last/\globals u=globals s/\
(forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros Gas Code Ev Empty Run Nonone.
pose proof(reached_root Ybn s)as Root;rewrite begin_generic_shape in Run;change(reached Ybn s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YEG(Dec(strlit "msg")One(Yba(strlit "ev")112)YaoX)))s)in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e&z&Read&Next&End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(Ydq _ _ _ _ _(Ymh YEG eq_refl)Next)as(y&Clear&Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcMp x y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&last&V&Tail&End2).
destruct(QiG.YQU _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Yba(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YUt(snd YxF),u)=(Some(panSem.Return flag),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YUt,u))as[[r|]mid]eqn:Guard.
2:{ exfalso;exact(Nonone(Yaoa _ _ _ Tail)). }
injection Tail as -> ->;split;[exact(Yap0 _ _ _ Guard)|].
unfold YUt in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u(fst(fst YxF)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate].
assert(Loc:locals y=locals x).
{ destruct(YaN YI YEG x)as(k&W).
destruct(YCu x y _ _ k Clear W)as(vs&p&ls&sh&rv&post&j&Args&Lookup&Call&_& -> &_).
reflexivity. }
exists u,last;split.
{ unfold Ya,u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(strlit "gas"=strlit "msg"));[discriminate|];destruct(decide(strlit "gas"=strlit "empty"));[discriminate|exact Gas]. }
split.
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run(fst(fst YxF))YPE panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]].
Qed.
End Qbs3.

Module Qbs4.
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
Import asm.
Import QmG Qeo QaB QbrY Qbs3 QY QU QqM Qx7 Qj8 Qb3 Qap QaK Qak QaF Q0y QbDI Qa1 QpW QQ Qrj Qab QaE QbCP Qcg QJ Qac QN Qat Qba Qgn Qkl Qa6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Lemma Yh9I {F}(s t:state 64 F)ev rec rv:
mapped s ->YH ev ->Ya3 s ev rec ->
evaluate(YIG,s)=(Some(panSem.Return rv),t) ->spendable t ev=spendable s ev.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Run.
set(args:=[panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]]:list(exp 64)).
change(evaluate(Seq(discard "stack_push" args)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return rv),t))in Run.
destruct(YaD(discard "stack_push" args)_ _ _ _ eq_refl Run)as(u&Push&Ret).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;injection Ret as _<-.
destruct(YaN YI(discard "stack_push" args)s)as(k&W).
destruct(YCu s _ _ _ k Push W)as(vs&p&ls&sh&value&z&j&Args&Lookup&Body&_& -> &_).
assert(Clock:clock s<>0).
{ intro Zero;unfold discard in Push;rewrite evaluate_eqn in Push;cbn[evaluate_body]in Push;rewrite Args,Lookup,Zero in Push;discriminate. }
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;auto).
destruct(YCU s args p ls sh(proj1 M)Enter)as(-> &Width).
exact(YfLi(set_locals ls(dec_clock s))z ev _ M Fr Ev Stack Width Body Logic.I).
Qed.

Lemma Yh9J {F}(s t:state 64 F)ev rec rv gas:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
Ya s(strlit "gas")gas ->evaluate(YPE,s)=(Some(panSem.Return rv),t) ->
spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Fr Gap Stack Gas Run.
assert(Is:Ydw s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(YaD(Yux 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaD(Yux 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaD Ypu _ _ _ _ eq_refl End)as(w&Cond&Push).
pose proof(Yfym s u s ev rec(Yfn(strlit "ev")64)(Op Add[Yba(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfym u v s ev rec(Yfn(strlit "ev")72)(Op Add[Yba(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YQ _ _ _ _ B(YQ _ _ _ _ A M))as Mv.
pose proof(Yfyn v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(Yh9I w t ev rec rv(YQ _ _ _ _ Cond Mv)Fr(proj1(proj1 Iw))Push).
refine(N.le_trans _ _ _(Yh8L v w ev Mv Fr(proj1(proj1(proj1 Iv)))Cond)_).
destruct(Yaob _ _ _ _ A)as(e&reg&g&Act&Amt&Reg&Total&Keep).
destruct(Yaob _ _ _ _ B)as(e' &_&_&Act' &_&_&_&Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Ev;rewrite Ev in Act;injection Act as<-.
rewrite(proj2(Ybj _ _ _ _ A)),Ev in Act';injection Act' as<-.
unfold Ya in Gas,Amt;rewrite Gas in Amt;injection Amt as<-.
unfold spendable,Ybi,Yj in*.
rewrite Other,Other,(Keep(ev+n2w 192)%w)by(intro E;apply Ydn in E;change(dimword 64)with 18446744073709551616 in*;lia).
rewrite Total,Reg;pose proof(Yaxp reg gas);lia.
Qed.

Theorem Yh9K {F}(s t:state 64 F)ev rec flag gas:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
Ya s(strlit "gas")gas ->
evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Fr Gap Sx Gas Run Reject.
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(Yh9H s t ev empty flag gas Gas(proj1 M)Ev Empty Run Reject)as(_&u&last&Amount&At&Branch&End&Gl&Mem).
assert(Iu:Ydw s u ev rec).
{ apply(Yfyl s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjv List.In]in In|-*;tauto. }
assert(Keep:forall i,i=64 \/i=192 ->Yj u ev i=Yj s ev i).
{ intros i I;apply Mem;intros j J E;cbn[List.In]in J;apply Ydn in E;change(dimword 64)with 18446744073709551616 in*;lia. }
change(spendable(Yl t)ev<=spendable s ev+w2n gas);rewrite End.
refine(N.le_trans _ _ _(Yh9J u last ev rec flag gas(path_mapped _ _ _ _ M At)Fr Gap(proj1 Iu)Amount Branch)_).
unfold spendable,Ybi;rewrite !Keep by auto;lia.
Qed.
End Qbs4.

Module Qbs5.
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
Import asm.
Import Qeo QaB Qbr8 QbHS Qbs4 QJs Qe2 QFZ QY QT QU QqM Qx7 QgA Qj8 Qb3 Qff QcA Qap QaK Qak QaF QDW Q0y QbDI Qbq QpW QQ QCY QeF Qrj Qab Qbn Qao QJ Qbw Qac Qag Qa62 QbDF QN Qgn Qkl Qa6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Lemma Yh9L {F}(s t:state 64 F)ev:
mapped s ->YH ev ->YF s ev ->
evaluate(Ypu,s)=(None,t) ->Yj t ev 32=Yj s ev 32.
Proof.
intros M Fr Ev Run.
rewrite evaluate_eqn in Run;cbn[Ypu evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YVp s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycf s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(Yay5 entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybp entry ev 64)(Ybp entry ev 72)(Ybp entry ev 192)Call)as(_&_&_&Other).
unfold Yj;apply Other;intro E;apply Ydn in E;change(dimword 64)with 18446744073709551616 in*;lia.
Qed.

Lemma Yh9M {F}(s t:state 64 F)ev rec rv:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
evaluate(YPE,s)=(Some(panSem.Return rv),t) ->Yj t ev 32=Yj s ev 32.
Proof.
intros M Fr Gap Stack Run.
assert(Is:Ydw s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(YaD(Yux 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaD(Yux 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaD Ypu _ _ _ _ eq_refl End)as(w&Cond&Push).
pose proof(Yfym s u s ev rec(Yfn(strlit "ev")64)(Op Add[Yba(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfym u v s ev rec(Yfn(strlit "ev")72)(Op Add[Yba(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YQ _ _ _ _ B(YQ _ _ _ _ A M))as Mv.
pose proof(Yfyn v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(Yfgg YIG w t ev rec 2 _ reject_push_effect(YQ _ _ _ _ Cond Mv)Fr Gap(proj1 Iw)Push Logic.I).
rewrite(Yh9L v w ev Mv Fr(proj1(proj1(proj1 Iv)))Cond).
destruct(Yaob _ _ _ _ A)as(e&reg&g&Act&Amt&Reg&Total&Keep).
destruct(Yaob _ _ _ _ B)as(e' &_&_&Act' &_&_&_&Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Ev;rewrite Ev in Act;injection Act as<-.
rewrite(proj2(Ybj _ _ _ _ A)),Ev in Act';injection Act' as<-.
unfold Yj;rewrite Other,Keep by(intro E;apply Ydn in E;change(dimword 64)with 18446744073709551616 in*;lia);reflexivity.
Qed.

Theorem Yh9N {F}(a s t:state 64 F)ev rec flag gas:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
Ya s(strlit "gas")gas ->Yeb a s ev rec ->Ydy s ev ->
spendable s ev+w2n gas<=spendable a ev ->
evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
Yl5 a t ev rec.
Proof.
intros M Fr Gap Sx Gas Obs Len Budget Run Reject.
destruct(Yfyq s t ev rec flag M Fr Gap Sx Run Reject)as(_& ((Et&Rt&_) &_) &Keep).
split;[intros p I;rewrite(Keep p I);exact(Obs p I)|].
split.
- apply(YrQ s t ev Len).
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(YfSa s t ev empty flag(proj1 M)Ev Empty Run Reject)as(_&u&last&At&Branch&End&Gl&Mem).
assert(Iu:Ydw s u ev rec).
{ apply(Yfyl s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjv List.In]in In|-*;tauto. }
rewrite(f_equal(@memory 64 _)End:memory t=memory last).
transitivity(Yj u ev 32).
+exact(Yh9M u last ev rec flag(path_mapped _ _ _ _ M At)Fr Gap(proj1 Iu)Branch).
+apply Mem;intros i I E;cbn[List.In]in I;apply Ydn in E;change(dimword 64)with 18446744073709551616 in*;lia.
- left;exact(conj Et(conj Rt(N.le_trans _ _ _(Yh9K s t ev rec flag gas M Fr Gap Sx Gas Run Reject)Budget))).
Qed.

Lemma Yh9O {F}(s t o:state 64 F)ev rec r:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Ydw o s ev rec ->evaluate(QDW.after_started,s)=(r,t) ->YaW r ->Ydw o t ev rec.
Proof.
intros M Fr Gap Qs Run Flow.
set(Q:=fun x=>Ydw o x ev rec).
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _ B;exact(Yrf o x y ev rec E B)).
assert(Calls:forall site f args,YcH f=true ->YN site f args ->YcE QDW.after_started s Q site f args)
by(intros site f args Se Here;exact(Yj7 QDW.after_started s o ev rec site f args M Fr Gap Se Here)).
exact(Yup QDW.after_started s Q Transfer _(YoW QDW.after_started s Q Transfer YcH Calls M 1)M QDW.after_started started_tail_checked s r t(reached_root _ _)Qs Run Flow).
Qed.

Theorem Yh9P {F}(a s t post fin y:state 64 F)ev rec flag gas value:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
Ya s(strlit "gas")gas ->Yeb a s ev rec ->Ydy s ev ->
spendable s ev+w2n gas<=spendable a ev ->
evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
Yl post=Yl t ->mapped post ->
evaluate(QDW.after_started,post)=(Some(panSem.Return value),fin) ->
Yl y=Yl fin ->Yl5 a y ev rec.
Proof.
intros M Fr Gap Sx Gas Obs Len Budget Run Reject Fp Mp Tail Fy.
destruct(Yh9N a s t ev rec flag gas M Fr Gap Sx Gas Obs Len Budget Run Reject)as(Watch&Al&_).
pose proof(proj1(proj2(Yfyq s t ev rec flag M Fr Gap Sx Run Reject)))as St.
assert(B:Ydw a post ev rec)by(change(Ydw a(Yl post)ev rec);rewrite Fp;exact(conj St Watch)).
destruct(Yh9O post fin a ev rec _ Mp Fr Gap B Tail Logic.I)as(((E&R&_) &_) &W).
change(Yl5 a(Yl y)ev rec);rewrite Fy.
split;[exact W|split].
- refine(YrQ post fin ev _(Yfgg _ _ _ _ _ _ _ started_tail_checked Mp Fr Gap(proj1 B)Tail Logic.I)).
change(Ydy(Yl post)ev);rewrite Fp;exact Al.
- left;refine(conj E(conj R _)).
assert(Static:Yef(effect_function Yzb 1)QDW.after_started=true)by reflexivity.
pose proof(proj2(YfLm _ _ _ ev rec _ _ Static Mp Fr(proj1(proj1 B))Tail Logic.I))as Same.
change(spendable fin ev<=spendable a ev);rewrite Same.
change(spendable(Yl post)ev<=spendable a ev);rewrite Fp.
exact(N.le_trans _ _ _(Yh9K s t ev rec flag gas M Fr Gap Sx Gas Run Reject)Budget).
Qed.
End Qbs5.

Module Qbs6.
Import Base Classical.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbr8 Qbs5 Qch QdZ QC2 QjP QT QU QgA Qb3 Qff Qap QOr Qf5 QDW QaN QQ QjE Qaw Qab QaE QoU QJ Qac Qag Qk5 Qa7 QN Qgn Qkl.
Open Scope N_scope.
Import ListNotations.
Import finite_map.
Local Opaque evaluate source_work Yi Yh.
Import asm.

Definition YG9:exp 64:=RField 1(Var Local(strlit "mcg")).

Lemma Yh9Q {F}(s:state 64 F)args vs p ls rt:
List.nth_error args 0=Some YG9 ->
extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code Yi(strlit "generic_call")vs=Some(p,(ls,rt)) ->
exists gas,eval s YG9=Some(ValWord gas) /\FLOOKUP ls(strlit "gas")=Some(ValWord gas).
Proof.
intros First Eval L.
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdFQ in Types.
inversion Types as[|? v0 ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? v1 ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? v2 ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? v3 ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? v4 ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? v5 ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? v6 ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? v7 ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? v8 ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? v9 ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? v10 ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? v11 ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? v12 ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? v13 ? ? ty13 tail13];subst;clear tail12.
inversion tail13 as[|? v14 ? ? ty14 tail14];subst;clear tail13.
inversion tail14 as[|? v15 ? ? ty15 tail15];subst;clear tail14.
inversion tail15;subst. injection L as<- <- <-.
destruct v0 as[[gas]| |];try discriminate ty0.
destruct(QdZ.mmap_nth _ _ _ _ _ Eval First)as(rv& [= <-] &Arg).
exists gas;split;[exact Arg|reflexivity].
Qed.

Theorem Yh9R {F} op(a h t:state 64 F)ev rec ret:
let p:=Yh(Yaz op)in
(op=244 \/op=250) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->
evaluate(p,h)=(Some(panSem.Return ret),t) ->
(forall site pre gas,
caller_path Yg6(Y38 p)site p h ->
evaluate(YdK p,h)=(None,pre) ->Yy pre=Yy site ->
eval site YG9=Some(ValWord gas) ->
Yay site ev rec/\Yeb a site ev rec/\Ydy site ev/\
spendable site ev+w2n gas+2<=spendable a ev) ->
(forall en mid gas,reached p h Ybn en ->Yl7 en ->
Ya en(strlit "gas")gas ->Yay en ev rec ->Yeb a en ev rec ->
Ydy en ev ->spendable en ev+w2n gas+2<=spendable a ev ->
evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Yl5 a mid ev rec) ->
Yl5 a t ev rec.
Proof.
intros p Kind M Fr Gap Run Prefix Launched.
assert(Actual:fst(Ykw p)=fst(Ykw(Yot op)))by(unfold p;destruct Kind as[->| ->];reflexivity).
assert(Cut:prefix_target Yg6[]p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw p))QDW.after_started))by(unfold p;destruct Kind as[->| ->];reflexivity).
destruct(YgF _ _ _ _ Cut _ _ _ _ _(reached_root p h)Run)as(site&last&Path&Site&_&Bind).
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yyr _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs&b&ls&rt&flag&mid&fin&Args&Look&R&Body&Reach&Tail).
assert(Q:Yl7(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite<-(proj1 M),<-(Yll _ _ _ _ Site)).
rewrite Actual in Args;pose proof(YdFS op site vs b ls rt Kind Args Installed)as T;destruct T as(tr&addr&a0&c&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(Yll _ _ _ _ Site),(proj1 M)in Fn;apply Yaod in Fn;subst b.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
assert(End:Yl t=Yl fin).
{ destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs' &b' &ls' &rt' &val&z&u&A&L&B&T&E).
rewrite Args in A;injection A as<-;rewrite Look in L;injection L as<- <- <-;rewrite Body in B;injection B as<- <-;rewrite Tail in T;injection T as<-;rewrite Exit,E;reflexivity. }
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in*.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
assert(First:List.nth_error(fst(Ykw p))0=Some YG9)by(unfold p;destruct Kind as[->| ->];reflexivity).
rewrite(Yll _ _ _ _ Site),(proj1 M)in Look.
destruct(Yh9Q site _ _ _ _ _ First Args Look)as(gas&Arg&Gas).
assert(Path0:caller_path Yg6(Y38 p)site p h).
{ unfold Y38,Ykw;rewrite Cut;exact Path. }
destruct(Prefix site pre gas Path0 Exec Data Arg)as(Live&Obs&Len&Pay).
set(en:=set_locals ls(dec_clock site))in*.
assert(Stack:Yay en ev rec)by exact(Yer site en ev rec eq_refl Live).
destruct(classical_dec(flag=ValWord(n2w 1)))as[->|Reject].
- assert(Same:fin=empty_locals post)by(apply(started_skip _ _ ret);[unfold post,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]).
change(Yl5 a(Yl t)ev rec);rewrite End,Same.
exact(Launched en mid gas R Q Gas Stack Obs Len Pay Body).
- exact(Yh9P a en mid post fin t ev rec flag gas ret(path_mapped _ _ _ _ M R)Fr Gap Stack Gas Obs Len
(N.le_trans _ _ _(N.le_add_r _ 2)Pay)Body Reject eq_refl Mp Tail End).
Qed.
End Qbs6.

Module QNH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZm QLK QYb Qb0 Qbi QmY QaY QbE QdY QaM Qa4 QDh Qdl QmP.
Open Scope N_scope.
Import Qpp Qbx Qaw Qad Qb1J QR0 QBL QagI Qdi Qao Qb1I Qa6C QaT Qbk QmY QaXE QAV QQw Qa7 Qko QbC Qbf Qaa.
Import extra.
Example ordinal_transaction_origin:
forallb(cut_entry Yvf YNY(fun _=>true))(functions guestAst)=true/\
Ye7 Yvf YNY(fun _=>true)QG.entry_call=true/\
Ye7 Yvf YNY(fun _=>true)YcS=false/\
YeZ Yvf QG.entry_call=[Yal].
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yh9S {F} high(start callsite ret u:state 64 F)out:
mapped start ->code ret=Yi ->reached QG.entry_call start YcS callsite ->
reached Yb0(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret))
(Store(YPC high)(YUX high))u ->
exists pub a arr n j,
reached QG.entry_call start Yi8 a/\child_run YtC pub Yi8 a/\reached Yi8 a YcS callsite/\
Ya a(strlit "rcs")arr/\Yo a(Yab arr(YGs n)) /\
(w2n arr<=w2n Yz ->w2n arr+w2n(YGs n)<=w2n(Yab arr(YGs n))<=w2n Yz) /\
reached QG.entry_call start YtC pub/\Ya pub(strlit "ntx")n/\Yo pub arr/\
(w2n arr<=w2n Yz ->w2n arr+w2n(YGs n)<=w2n Yz) /\
Ya u(strlit "index")(n2w j) /\j<=Yahj/\j<w2n n.
Proof.
intros M Cr Call At;destruct ordinal_transaction_origin as(Closed&Root&Bad&Only).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Root Bad Call)as(p&en&Mark&Seen&Path).
pose proof(Yc5 _ _ _ _ _(proj1 M)Seen Mark)as In;rewrite Only in In;destruct In as[<-|[]].
destruct receipt_index_checks as(Ex&Check&Slot&_).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _(proj1(path_mapped _ _ _ _ M Seen))Path eq_refl)as Way.
pose proof(YazR _ _ _ _ _ _ Way Slot)as Name.
pose proof(YejL high(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret))u Cr At)as Name2.
cbn[set_var set_locals locals]in Name2;rewrite FLOOKUP_UPDATE in Name2.
destruct(YJu start en M Seen)as(init&head&j&ls&rv&last&Visit&Through&Past&On&Id&Cap&_).
destruct(Ycqp start init M Visit)as(pub&P&Steps&Same).
pose proof Steps as View;cbn[Ycqm spine_route YtC]in View.
destruct View as(q&a& [= <-] &Edge&Tail).
change(child_run(DecCall(strlit "rcs")One(strlit "alloc")[Ycqd]Yi8)pub Yi8 a)in Edge.
assert(Cp:=proj1(path_mapped _ _ _ _ M P)).
destruct(Yl4 _ _ _ _ _ _ _ _ pub a(proj1 array_loop_path)Cp Edge)
as(body&ls0&rt&val&z& (vs&A&L&_) &Run&Caller).
destruct(Ycqg _ _ A)as(n&Ntx& ->).
unfold lookup_code in L;rewrite Cp,Yew in L;destruct(_&&_)%bool in L;
[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>destruct(YdT st z(YGs n)val Cp eq_refl Run)as(arr&Ptr&Bound&Top&Val&_&G)end.
assert(Route:reached Yi8 a YcS callsite).
{ eapply Yn;[exact(YdO _ _ _ _ _ Tail)|eapply Yn;[exact Through|exact Path]]. }
exists pub,a,arr,n,(N.of_nat j);split;[eapply reached_child;eassumption|split;[exact Edge|split;[exact Route|]]].
split;[rewrite Caller,Val;apply YaS|split;[rewrite Caller;unfold Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity|split;[auto|]]].
split;[exact P|split;[exact Ntx|split;[exact Ptr|split;[intros H;specialize(Bound H);lia|split;[unfold Ya;rewrite Name2,Name;exact Id|split;[exact Cap|]]]]]].
apply(Ycqo start init head j n M Visit Past);[unfold Ya;rewrite Same;exact Ntx|exact On].
Qed.
Theorem Yh9T {F} high(start callsite ret u:state 64 F)out:
mapped start ->code ret=Yi ->reached QG.entry_call start YcS callsite ->
reached Yb0(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret))
(Store(YPC high)(YUX high))u ->
exists pub arr n j,reached QG.entry_call start YtC pub/\Ya pub(strlit "ntx")n/\Yo pub arr/\
(w2n arr<=w2n Yz ->w2n arr+w2n(YGs n)<=w2n Yz) /\
Ya u(strlit "index")(n2w j) /\j<=Yahj/\j<w2n n.
Proof.
intros M Cr Call At;destruct(Yh9S high start callsite ret u out M Cr Call At)
as(pub&a&arr&n&j&_&_&_&_&_&_&Fields).
exists pub,arr,n,j;exact Fields.
Qed.
Theorem Yh9U {F} high(start callsite ret u:state 64 F)out:
mapped start ->code ret=Yi ->reached QG.entry_call start YcS callsite ->
reached Yb0(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret))
(Store(YPC high)(YUX high))u ->
exists pub n j,reached QG.entry_call start YtC pub/\Ya pub(strlit "ntx")n/\
Ya u(strlit "index")(n2w j) /\j<=Yahj/\j<w2n n.
Proof.
intros M Cr Call At;destruct(Yh9T high start callsite ret u out M Cr Call At)
as(pub&arr&n&j&P&Ntx&_&_&Id&Cap&Count).
exists pub,n,j;auto 8.
Qed.
End QNH.

Module Q9A.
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
Import QT QN QJ QF7 Qb0 QaE Qat Qag Qgx Qax Qab QQ Qav Qcz Qai QcG QbV QZ Qbk Qam Qaa QG.
Import alignment.
Import Qb5z Qpp QZm QaV QZQ Qa4 QaM Qah QLK QYb QaY QbE QmP Qbr QaT QNH Qb1J Qb1I Qch Qa7 QeJ QaN Qdi Qao.
Import words alignment.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qdq Qb0 Qrm QmK Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 QiK QRF Qb1 Qar Qez QeJ QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO QJQ Qn1 Qc1 Qa7 QaN Qdi Qam.

Open Scope N_scope.

 
Lemma Yh9V {F}(m1 m2:prog 64->bool)(target:prog 64)(u:state 64 F)(p:prog 64)(s:state 64 F):
caller_path m1 target u p s ->m2 target=true ->
(forall q,List.In q(Qci.subs p) ->m2 q=true ->m1 q=true) ->caller_path m2 target u p s.
Proof.
induction 1 as[Mk|k sh e b s v Mf Ev Sh R IH|a b s mid Mf Ev R IH|k sh f args q s pc ls rt v mid Mf En Ev S1 S2 R IH];intros M2 C.
- apply at_mark;exact M2.
- assert(N:m2(Dec k sh e b)=false).
{ destruct(m2(Dec k sh e b))eqn:E;[rewrite(C _(Qci.Ydjp _)E)in Mf;discriminate|reflexivity]. }
eapply after_dec;[exact N|exact Ev|exact Sh|].
apply IH;[exact M2|intros q0 I;apply C;cbn[Qci.subs];right;exact I].
- assert(N:m2(Seq a b)=false).
{ destruct(m2(Seq a b))eqn:E;[rewrite(C _(Qci.Ydjp _)E)in Mf;discriminate|reflexivity]. }
eapply after_seq;[exact N|exact Ev|].
apply IH;[exact M2|intros q0 I;apply C;cbn[Qci.subs];right;apply in_app_iff;right;exact I].
- assert(N:m2(DecCall k sh f args q)=false).
{ destruct(m2(DecCall k sh f args q))eqn:E;[rewrite(C _(Qci.Ydjp _)E)in Mf;discriminate|reflexivity]. }
eapply after_bind;[exact N|exact En|exact Ev|exact S1|exact S2|].
apply IH;[exact M2|intros q0 I;apply C;cbn[Qci.subs];right;exact I].
Qed.

Lemma Y0F {F}(m:prog 64->bool)(target:prog 64)(u:state 64 F)(a b:prog 64)(s:state 64 F):
caller_path m target u(Seq a b)s ->m(Seq a b)=false ->exists mid,evaluate(a,s)=(None,mid) /\caller_path m target u b mid.
Proof.
intros C Mf;remember(Seq a b)as p0 eqn:Ep.
destruct C as[Mk|k sh e b0 s0 v Mf0 Ev Sh R|a0 b0 s0 mid Mf0 Ev R|k sh f args q s0 pc ls rt v mid Mf0 En Ev S1 S2 R];try discriminate Ep.
- congruence.
- injection Ep as -> ->;exists mid;exact(conj Ev R).
Qed.

Lemma Yh9W:Yal=Seq Qc1.fresh_tx_call(Yde false).
Proof. vm_compute;reflexivity. Qed.
Lemma Yh9X:YNY(Seq Qc1.fresh_tx_call(Yde false))=false.
Proof. vm_compute;reflexivity. Qed.
Lemma Yh9Y:Ym0 YcS=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yh9Z:List.forallb(fun q=>negb(Ym0 q)||YNY q)(Qci.subs(Yde false))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yh9a q:List.In q(Qci.subs(Yde false)) ->Ym0 q=true ->YNY q=true.
Proof.
intros I B;pose proof(proj1(forallb_forall _ _)Yh9Z q I)as X;cbv beta in X;rewrite B in X;exact X.
Qed.

 
Theorem Yh9b {F}(start site:state 64 F):
mapped start ->reached QG.entry_call start YcS site ->
exists en mid,reached QG.entry_call start Yal en/\
evaluate(Qc1.fresh_tx_call,en)=(None,mid) /\
caller_path Ym0 YcS site(Yde false)mid.
Proof.
intros M Site.
destruct ordinal_transaction_origin as(Closed&Root&Bad&Only).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Root Bad Site)as(p&en&Mark&Seen&Path).
pose proof(Yc5 _ _ _ _ _(proj1 M)Seen Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
destruct receipt_index_checks as(Ex&Check&_).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _(proj1(path_mapped _ _ _ _ M Seen))Path eq_refl)as Way.
rewrite Yh9W in Way.
destruct(Y0F _ _ _ _ _ _ Way Yh9X)as(mid&Ev&R).
exists en,mid;split;[exact Seen|split;[exact Ev|]].
exact(Yh9V YNY Ym0 _ _ _ _ R Yh9Y Yh9a).
Qed.
End Q9A.

Module Qbs7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmG QbeK Qbs6 Qa52 QVd Qa54 QY QT QU Qgw Qap QaK QaG Qak QaF Qf5 Q9A QaN QQ QGw QiG Qc5 QaE QJ Qag Qk5 Qa55 QN Qat Qba Qgn QNd Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yh9c {F} mark target(u s:state 64 F)key sh f args b:
mark(DecCall key sh f args b)=false ->caller_path mark target u(DecCall key sh f args b)s ->
exists pc ls rt v mid,entry_call s f args pc ls rt/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
caller_path mark target u b(set_var key v(set_locals(locals s)mid)) /\
reached(DecCall key sh f args b)s b(set_var key v(set_locals(locals s)mid)).
Proof.
intros Off P;inversion P;subst;try congruence.
do 5 eexists;split;[eassumption|split;[eassumption|split;[eassumption|]]].
eapply reached_child;[apply reached_root|eapply continuation_run;first[eassumption|reflexivity]].
Qed.

 
Theorem Yh9d {F}(s site:state 64 F)target tail ev request:
mapped s ->YH ev ->YF s ev ->Ya s(strlit "gw")request ->
caller_path Yg6 target site(YaoC tail)s ->
exists next child,caller_path Yg6 target site tail next/\
FLOOKUP(locals next)(strlit "mcg")=Some(panSem.RStruct[ValWord child;ValWord child]) /\
reached(YaoC tail)s tail next/\YF next ev/\spendable next ev+w2n child=spendable s ev.
Proof.
intros M Fr Act Gw Path.
pose proof(proj1 M)as C.
unfold YaoC in Path.
destruct(Yh9c Yg6 target site s(strlit "mcg") (Comb[One;One]) (strlit "calculate_message_call_gas")YaoA(Seq YaoB tail)eq_refl Path)as(pc&ls&rt&v&mid& (vs&A&L&_) &Calc&More&Visit).
cbn[YaoA OPT_MMAP]in A;change(eval s Yao9)with(Some YI1)in A;
change(eval s(loc "gw"))with(FLOOKUP(locals s)(strlit "gw"))in A;rewrite Gw in A.
destruct(eval s(Yba(strlit "ev")64))as[val|]eqn:G;[|discriminate A].
destruct(YQU _ _ _ G)as([left] & ->);injection A as<-.
fold(ValWord left)in L;rewrite C in L;pose proof(YaoF request left)as RL;rewrite RL in L;injection L as<- <- <-.
destruct(YaoG(dec_clock s)mid request left v C Calc)as(child& -> &Clamp&Frame).
unfold Yy in Frame;injection Frame as Mem Gl.
pose proof(evaluate_code_invariant _ _ _ _ Calc)as Cm;change(code mid=code s)in Cm.
set(cont:=set_var(strlit "mcg") (panSem.RStruct[ValWord child;ValWord child]) (set_locals(locals s)mid))in*.
destruct(Y0F _ _ _ _ _ _ More eq_refl)as(next&Charge&Rest).
destruct(YaN YI YaoB cont)as(j&W).
destruct(YCu cont next _ _ j Charge W)as(args&sub&ls&sh&rv&paid&grade&Args&Look&Pay&_& -> &_).
assert(Mcg:FLOOKUP(locals cont)(strlit "mcg")=Some(panSem.RStruct[ValWord child;ValWord child]))by
(unfold cont;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[OPT_MMAP eval loc]in Args;rewrite Mcg in Args;injection Args as<-.
change(code cont)with(code mid)in Look;rewrite Cm,C,YaTF in Look;injection Look as<- <- <-.
exists(set_locals(locals cont)paid),child;split;[exact Rest|split;[exact Mcg|]].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(YQ _ _ _ _ Calc M).
assert(E:YF mid ev)by(unfold YF;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in*end.
split.
- destruct(Yao2 _ _ _ Pay)as(e&before&Ptr&_&Read).
change(YF mid e)in Ptr;unfold YF in Ptr,E;rewrite E in Ptr;injection Ptr as<-.
destruct(YaoH entry paid ev before child rv E eq_refl Read Pay)as(_&_&_&Gp).
change(YF paid ev);unfold YF;rewrite Gp;exact E.
- change(spendable paid ev+w2n child=spendable s ev).
rewrite(YfLj entry paid ev child rv Mid Fr E eq_refl Pay).
change(spendable mid ev=spendable s ev);unfold spendable,Qba.Ybi,Yj.
change(memory mid=memory s)in Mem;now rewrite Mem.
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Qbs7.

Module Qbs8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmG QfI Qbs7 Qa52 Qa2S QVd Qa54 QY Q6n QT QU Qgw Qap QaF QdU Q9A QaN QQ Qab QaE QJ Qag Qaa QN Qat Qba Qgn Qa53 QNd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yh9e {F} target(s site:state 64 F)ev access tail:
mapped s ->YH ev ->YF s ev ->Ya s(strlit "access_cost")access ->
caller_path Ytk target site(Yao5 tail)s ->
exists next,caller_path Ytk target site tail next/\
reached(Yao5 tail)s tail next/\YF next ev/\spendable next ev+w2n access<=spendable s ev.
Proof.
intros M Fr Act A Path.
pose proof(proj1 M)as C.
unfold Yao5 in Path.
destruct(Yh9c Ytk target site s(strlit "need")One(strlit "add_sat")
[YHI "access_cost";RField 0(YHI "x")] (Seq(panLang.Call(Some(None,None))(strlit "charge_gas")[YHI "need"])tail)
eq_refl Path)as(pc&ls&rt&val&mid& (vs&Args&D&_) &Call&More&Visit).
assert(Check:arithmetic_function 1(strlit "add_sat")=true)by(vm_compute;reflexivity).
rewrite C in D.
pose proof(Yta 1 _ Check _ _ _ _ D(set_locals ls(dec_clock s))_ _ C Call)as Frame.
unfold Yy in Frame;injection Frame as Mem Gl.
cbn[OPT_MMAP]in Args;change(eval s(YHI "access_cost"))with(FLOOKUP(locals s)(strlit "access_cost"))in Args;rewrite A in Args.
destruct(eval s(RField 0(YHI "x")))as[memory_cost|];[|discriminate Args];injection Args as<-.
assert(Found:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in D;rewrite Found in D;destruct(_&&_)%bool;[injection D as<- <- <-|discriminate D].
match type of Call with evaluate(_,?entry)=_=>destruct(YaL4 entry mid access val ltac:(unfold Ya;change(FLOOKUP((FEMPTY|+ (strlit "a",ValWord access)) |+ (strlit "b",memory_cost)) (strlit "a")=Some(ValWord access));rewrite !FLOOKUP_UPDATE;reflexivity)Call)as(fee& -> &Bound)end.
set(entry:=set_var(strlit "need") (ValWord fee) (set_locals(locals s)mid))in*.

destruct(Y0F _ _ _ _ _ _ More eq_refl)as(next&Charge&Rest).
destruct(YaN YI(panLang.Call(Some(None,None))(strlit "charge_gas")[YHI "need"])entry)as(j&W).
destruct(YCu entry next _ _ j Charge W)as(args&sub&ls&sh&rv&paid&grade&V&Look&Pay&_& -> &_).
assert(Need:Ya entry(strlit "need")fee)by(unfold Ya,entry;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

cbn[YHI eval extra.OPT_MMAP]in V;rewrite Need in V;injection V as<-.
pose proof(evaluate_code_invariant _ _ _ _ Call)as Cm;change(code mid=code s)in Cm.
change(code entry)with(code mid)in Look;rewrite Cm,C,YaTF in Look;injection Look as<- <- <-.
exists(set_locals(locals entry)paid);split;[exact Rest|].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(YQ _ _ _ _ Call M).
assert(E:YF mid ev)by(unfold YF;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(debit:=st)in*end.
split.
- destruct(Yao2 _ _ _ Pay)as(e&before&Ptr&_&Read).
change(YF mid e)in Ptr;unfold YF in Ptr,E;rewrite E in Ptr;injection Ptr as<-.
destruct(YaoH debit paid ev before fee rv E eq_refl Read Pay)as(_&_&_&Gp).
change(YF paid ev);unfold YF;rewrite Gp;exact E.
- change(spendable paid ev+w2n access<=spendable s ev).
apply N.le_trans with(spendable paid ev+w2n fee);[lia|].
rewrite(YfLj debit paid ev fee rv Mid Fr E eq_refl Pay).
change(spendable mid ev<=spendable s ev);unfold spendable,Qba.Ybi,Yj.
change(memory mid=memory s)in Mem;now rewrite Mem.
Qed.

Lemma Yh9f {F} target(s site:state 64 F)ev tail:
mapped s ->YH ev ->YF s ev ->
caller_path Ytk target site(Y2d tail)s ->
exists next,caller_path Ytk target site tail next/\
reached(Y2d tail)s tail next/\YF next ev/\spendable next ev+100<=spendable s ev.
Proof.
intros M Fr Act Path.
unfold Y2d in Path.
destruct(YUg _ _ _ _ _ _ _ _ Path eq_refl)as(init& [= <-] &SeqPath).
set(first:=set_var(strlit "access_cost")(ValWord(n2w 100))s)in*.
assert(First:reached(Y2d tail)s(Seq Yao6(Yao5 tail))first).
{ eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
destruct(Y0F _ _ _ _ _ _ SeqPath eq_refl)as(after&Step&Next).
pose proof(reached_child _ _ _ _ _ _ First(seq_right_run _ _ _ _ Step))as Rafter.
assert(A:Yy after=Yy s/\exists fee,Ya after(strlit "access_cost")fee/\100<=w2n fee).
{
rewrite(evaluate_eqn Yao6)in Step;unfold Yao6 at 1 in Step;cbn[evaluate_body]in Step.
destruct(eval first _)as[[[w]|vs|nm vs]|];try discriminate Step.
destruct(negb _)in Step.
- rewrite(evaluate_eqn(panLang.Assign _ _ _))in Step;cbn[evaluate_body eval]in Step;
destruct(is_valid_value _ _ _ _)in Step;[|discriminate Step].
injection Step as<-.

split;[reflexivity|exists(n2w 3000);split;[|vm_compute;discriminate]].
unfold Ya;cbn[set_kvar set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Step;injection Step as<-.
split;[reflexivity|exists(n2w 100);split;[|vm_compute;discriminate]].
unfold Ya,first;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
}
destruct A as(Same&fee&Bind&Floor).
assert(E:YF after ev)by(unfold YF;rewrite(f_equal snd Same:globals after=globals s);exact Act).
destruct(Yh9e _ _ _ _ _ _(path_mapped _ _ _ _ M Rafter)Fr E Bind Next)as(u&Walk&R&Eu&Paid).
exists u;split;[exact Walk|split;[exact(Yn _ _ _ _ _ _ Rafter R)|split;[exact Eu|]]].
unfold spendable,Qba.Ybi,Yj in Paid|-*;rewrite(f_equal fst Same:memory after=memory s)in Paid;lia.
Qed.
End Qbs8.

Module Qbs9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaN.
Open Scope N_scope.

 
Lemma YTR {F} (stop cut:prog 64->bool)target(site:state 64 F)body h first:
caller_path stop target site body h ->
prefix_target(fun p=>stop p||cut p) []body=Some first ->stop first=false ->
exists x,caller_path cut first x body h/\caller_path stop target site first x.
Proof.
intros P;induction P;intros Check Before.
- destruct target;cbn[prefix_target]in Check;rewrite H in Check;injection Check as<-;congruence.
- cbn[prefix_target]in Check;rewrite H in Check;cbn[orb]in Check.
destruct(cut(Dec k sh e b))eqn:C.
+injection Check as<-;exists s;split;[apply at_mark;exact C|eapply after_dec;eassumption].
+destruct(IHP Check Before)as(x&A&B);exists x;split;[eapply after_dec;eassumption|exact B].
- cbn[prefix_target]in Check;rewrite H in Check;cbn[orb]in Check.
destruct(cut(Seq a b))eqn:C.
+injection Check as<-;exists s;split;[apply at_mark;exact C|eapply after_seq;eassumption].
+destruct(_&&_)%bool in Check;[|discriminate].
destruct(IHP Check Before)as(x&A&B);exists x;split;[eapply after_seq;eassumption|exact B].
- cbn[prefix_target]in Check;rewrite H in Check;cbn[orb]in Check.
destruct(cut(DecCall k sh f args q))eqn:C.
+injection Check as<-;exists s;split;[apply at_mark;exact C|eapply after_bind;eassumption].
+destruct(IHP Check Before)as(x&A&B);exists x;split;[eapply after_bind;eassumption|exact B].
Qed.
End Qbs9.

Module QbsA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbs8 Qbs9 Qbs2 QVd QT QU Qap Qbr QaF Qf5 QaN QQ Qa5w Qab Qii QJ Qa7 Qaa QN Qgn Qa53 QNd QRd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Access.
Context {F:Type} (ev:word 64).
Definition Yh9g(s t:state 64 F):=YF s ev ->YF t ev/\spendable t ev<=spendable s ev.
Lemma Yh9h s:Yh9D Yh9g s s.
Proof. intros E;split;[exact E|reflexivity]. Qed.
Lemma Yh9i s u t:Yh9D Yh9g s u->Yh9D Yh9g u t->Yh9D Yh9g s t.
Proof. intros A B E;destruct(A E)as(Eu&I);destruct(B Eu)as(Et&J);split;[exact Et|eapply N.le_trans;eassumption]. Qed.
Lemma Yh9j root(start:state 64 F):mapped start->YH ev->
Yh9E Yh9g root start(strlit "charge_gas").
Proof.
intros M Fr s args p ls rt t val(vs&Args&Look&Clock)R Run.
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(proj1 M)as Code.
assert(C:code s=Yi)by(change(code(set_locals ls(dec_clock s))=Yi);rewrite(Yll _ _ _ _ R);exact Code).
assert(D:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite C in Look;unfold lookup_code in Look;rewrite D in Look.
lazymatch type of Look with context[if ?b then _ else _]=>destruct b eqn:Shape in Look end;[|discriminate Look].
apply Bool.andb_true_iff in Shape as[_ Shape];apply bool_decide_spec in Shape.
inversion Shape as[|nm arg ns rest Ty Rest];subst;inversion Rest;subst.
destruct arg as[[amount]| |];try discriminate Ty;injection Look as<- <- <-.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(A:Ya entry(strlit "amount")amount)by(change(FLOOKUP(FEMPTY|+ (strlit "amount",ValWord amount)) (strlit "amount")=Some(ValWord amount));rewrite FLOOKUP_UPDATE;reflexivity).

change(Yh9g s t);intros E.
destruct(YJV entry t ev val E Run)as(G&_).
split;[unfold YF;rewrite G;exact E|].
pose proof(YfLj entry t ev amount val Me Fr E A Run)as Debit.
change(spendable t ev+w2n amount=spendable s ev)in Debit;lia.
Qed.
Definition Yh9k(f:mlstring):bool:=existsb(fun x=>bool_decide(x=f))
(List.map strlit["stack_pop";"to_address_masked";"extend_memory_cost2";"is_warm_address"]).


End Access.
End QbsA.

Module QbsB.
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

Import QhY Qbs2 QbHU QbsA QY QT Qon Qoe QAT QZ Qap QaF Qh3 QQ Qab Qii Qac QN Qba Qgn QeV.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yh9l {F} root(start:state 64 F)ev f:
mapped start ->YH ev ->Yh9k f=true ->
Yh9E(Yh9g ev)root start f.
Proof.
intros M Fr Name x args body ls rt z v En At Body.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1 Mx)as C;change(code x=Yi)in C.
change(Yh9g ev en z);intro Ev.
apply existsb_exists in Name as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG;destruct InG as[<-|[<-|[<-|[<-|[]]]]].
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En QAT.YeXf)as ->.
destruct(YCi en ev 16 Mx Fr Ev ltac:(lia)eq_refl)as(sp&Sp).
destruct(YEq en z ev sp v Ev Sp Body)as(G&_&Words).
split;[unfold YF;now rewrite G|].
unfold spendable,Ybi,Yj;rewrite !Words by(intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate);reflexivity.
- assert(D:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En D)as ->.

assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
split;[unfold YF;rewrite(proj1(YwW en z ev v C Ev ltac:(lia)Body));exact Ev|].
assert(Keep:forall i,i=64 \/i=192 ->Yj z ev i=Yj en ev i).
{ intros i I;unfold Yj;apply(proj2(YwW en z ev v(proj1 Mx)Ev ltac:(lia)Body));rewrite Yq by lia;lia. }
rewrite(YML en z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.

- assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Yj en ev 32)as[len]eqn:R.
destruct(YUm en z ev len v C Ev R Body)as(W&G).
split;[unfold YF;now rewrite G|unfold spendable,Ybi,Yj;now rewrite W].

- assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Has:@YaXj F(Yh guestFn_htab_has)).
{ eapply(@YB9 F _(fun s=>s) (fun f=>bool_decide(f=strlit "htab_find_leaf") ||bool_decide(f=strlit "memeq"))%bool);[|vm_compute;reflexivity].
intros f Good;apply Bool.orb_true_iff in Good as[G|G];apply bool_decide_spec in G;subst f.
- eapply(Yaec _[(strlit "t",One);(strlit "key",One)]guestFn_htab_find_leaf One);[vm_compute;reflexivity|exact YyK].
- eapply(Yaec _[(strlit "a",One);(strlit "b",One);(strlit "n",One)]guestFn_memeq One);[vm_compute;reflexivity|exact Y0J]. }
assert(Warm:@YaXj F(Yh guestFn_is_warm_address)).
{ eapply(@YB9 F _(fun s=>s) (fun f=>bool_decide(f=strlit "htab_has")));[|vm_compute;reflexivity].
intros f G;apply bool_decide_spec in G;subst f;eapply(Yaec _[(strlit "t",One);(strlit "key",One)]guestFn_htab_has One);[vm_compute;reflexivity|exact Has]. }

pose proof(Warm en z _ C Body)as Eq.
change(Yl z=Yl en)in Eq.
change(YF(Yl z)ev/\spendable(Yl z)ev<=spendable en ev).
rewrite Eq;split;[exact Ev|reflexivity].
Qed.
End QbsB.

Module QbsC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qmw Qbg QhY QbVy QCx QOu QSF QbXo QyK QY QT Qon Qd3 QcA QZ Qap QbU Qbr QbM QgF QqH QpW Qyx QQ QjE Qe8 QeF Qab QJ Qag Qbz Qkw Qk5 QN Qam Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Definition Y3A(p:prog 64):=match p with
|Seq _(DecCall k _ _ _ _)=>bool_decide(k=strlit "dl")
|_=>false end.
Definition Yh9m f0:=before_mark Y3A(YdK(Yh f0)).
Definition Yh9n f:=YHp f||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2") ||
bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "to_address_masked").
Lemma Yh9o f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yj3(fun _=>false)(effect_function Yh9n 5)(Yh9m f0)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykx o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Hand:YeC ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Yo2 x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).

Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y8 x).

Lemma Yh9p(e y:state 64 F)f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
Live e ->evaluate(Yh9m f0,e)=(None,y) ->Live y.
Proof.
intros Kind M Ie Run.
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:Yle x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YUZ o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold Ypg;intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }

refine(YAa _ e Live T _(YoW _ _ Live T Yh9n _ M 5)M(fun _=>false)_ _(Yh9o f0 Kind)e None y(reached_root _ _)Ie Run Logic.I).
2:{ intros q Sp;discriminate. }
intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
unfold Yh9n in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Rd|Chg]|Cost]|Pop]|Mask].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHp in Rd;apply Ymc in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Live f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;split.
*exact(YgSM o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Yvs _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YUm(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split.
*exact(YgSM o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Yvs _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgNl o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx
(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa&Pln).
exact(conj Wa(Move x z Pln Px)).

Qed.
End Prefix.
End QbsC.

Module QbsD.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbg QhY QbsC QDf QJs QyK QT Qon Qff QcA QZ Qap QaG QbU Qbq QqH QpW Qyx QQ QjE Qe8 QeF Qab QJ Qag Qbz Qkw QN Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Definition YlT {F}(o:state 64 F)ev rec(x:state 64 F):=rjbL o ev rec x/\Ydy x ev.

Lemma Yh9q {F} stmt(e y o:state 64 F)ev rec r:
Yj3 Ypt(effect_function Yh9n 5)stmt=true ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->
YlT o ev rec e ->evaluate(stmt,e)=(r,y) ->YaW r ->YlT o ev rec y.
Proof.
intros Check M Fe Gap Ie Run Flow.
set(Q:=YlT o ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z).
{ intros x z E _ _(I&L);split;[exact(rjbL_data o x z ev rec E I)|].
apply(YrQ x z ev L);now rewrite(f_equal fst E:memory z=memory x). }
refine(YAa _ e Q T _(YoW _ _ Q T Yh9n _ M 5)M Ypt _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix&Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold Yh9n in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Rd|Chg]|Cost]|Pop]|Mask].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHp in Rd;apply Ymc in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(Yfgl _ e ev rec M Fe Gap site(strlit "charge_gas")args eq_refl Here x p ls rt r0 z At(conj Sx Len)Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YUm(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact(conj Ix Len)].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(Yfgl _ e ev rec M Fe Gap site(strlit "stack_pop")args eq_refl Here x p ls rt r0 z At(conj Sx Len)Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
split.
2:{ apply(YrQ x z ev Len);apply Mem;left;rewrite Yq by lia;lia. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].

- intros q Sp x r0 z At(Ix&Len)Body Fl;destruct q;try discriminate Sp.
split;[exact(Yfys x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl)|].
apply(YrQ x z ev Len).
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e0)as[[[dst]| |]|]eqn:A,(eval x e1)as[v|]eqn:V;
try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YAb _ _ _ x ev dst v Sp Ev A V)as(i&wv&In& -> & ->).

apply(proj2(proj2(YbH _ _ _ _ _ _ A V Body))).
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;cbn in In;destruct In as[<-|[<-|[]]];discriminate.
Qed.

Lemma YHv {F}(o x y:state 64 F)ev rec:
Yy y=Yy x ->YlT o ev rec x ->YlT o ev rec y.
Proof.
intros E(I&L);split;[exact(rjbL_data o x y ev rec E I)|].
apply(YrQ x y ev L);now rewrite(f_equal fst E:memory y=memory x).
Qed.

Lemma Yh9r {F}(h y o:state 64 F)ev rec f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
mapped h ->YH ev ->w2n rec+104<=w2n ev ->YlT o ev rec h ->
evaluate(Yh9m f0,h)=(None,y) ->YlT o ev rec y.
Proof.
intros Kind M Fr Gap H E.
assert(Check:Yj3 Ypt(effect_function Yh9n 5)(Yh9m f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(Yh9q _ h y o ev rec None Check M Fr Gap H E Logic.I).
Qed.
End QbsD.

Module QbsE.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qao Qbr QaN Qa5w QJ Qac QN.
Open Scope N_scope.


Section PricePath.
Context {F:Type} (P:state 64 F->Prop).
Hypothesis Data:forall x y,Yl y=Yl x ->P x ->P y.
Definition Yh9s root(start:state 64 F)f:=forall site s args p ls rt t v,
YN site f args ->reached root start site s ->P s ->entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->P t.
Local Opaque evaluate Yi.
Lemma Yh9t root(start:state 64 F)allow
(env:forall f,allow f=true ->Yh9s root start f)
p:straight_gas allow p=true ->forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->P s ->P t.
Proof.
induction p;cbn[straight_gas];try discriminate.
- intros _ s t R E;rewrite evaluate_eqn in E;injection E as<-;trivial.
- intros H s t R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:Run;[discriminate|].
intro Ps;
eapply IHp2;[exact B|eapply reached_child;[exact R|apply seq_right_run,Run]|exact E|].
eapply IHp1;[exact A|eapply reached_child;[exact R|apply seq_left_run]|exact Run|exact Ps].
- intros H s t R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval s e)as[[[w]| | ]|]eqn:Guard;try discriminate.
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ _ _ _ _ Guard))as At.
destruct(negb _)eqn:Take;[exact(IHp1 A _ _ At E)|exact(IHp2 B _ _ At E)].
- destruct o as[[[dst|] [h|]]|];try discriminate.
intros H s t R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0)eqn:Clock;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u]eqn:Run;[destruct r|];try discriminate.
destruct(negb _)eqn:Shape;[discriminate|];injection E as<-.
assert(Enter:entry_call s m l body ls rt)by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,Clock]]).
intro Ps;refine(Data u(set_locals(locals s)u)eq_refl(env m H _ s l body ls rt u _ _ R Ps Enter Run));split;reflexivity.
Qed.

Lemma prefix_price_sound root(start:state 64 F)allow
(env:forall f,allow f=true ->Yh9s root start f)mark target u p s:
caller_path mark target u p s ->prefix_gas mark allow p=true ->reached root start p s ->P s ->P u.
Proof.
induction 1;intros Checked R Ps;[exact Ps| | |].
- cbn[prefix_gas]in Checked;rewrite H in Checked;eapply IHcaller_path;[exact Checked|eapply reached_child;[exact R|eapply dec_run;eassumption]|eapply(Data s);[reflexivity|exact Ps]].
- cbn[prefix_gas]in Checked;rewrite H in Checked;apply Bool.andb_true_iff in Checked as[A B].
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply seq_right_run;eassumption]|].
eapply Yh9t;[exact env|exact A|eapply reached_child;[exact R|apply seq_left_run]|exact H0|exact Ps].
- cbn[prefix_gas]in Checked;rewrite H in Checked;apply Bool.andb_true_iff in Checked as[A B].
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply continuation_run;eassumption]|].
eapply(Data mid);[reflexivity|];refine((env _ A _ _ _ _ _ _ _ _ _ R Ps H0 H1));split;reflexivity.
Qed.
End PricePath.
End QbsE.

Module QbsF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx QbXv Qbb8 QbVz Q0S QbbS QQ6 Q7U QbcK Q6e Qbcp QbXt QTC QbY7 Qar QT QYd QEs Qfb Qb3 Qap QaC QaU Qk3 QQ Qfv Qab Qao QJ Qac Qk5 QN QAh Qam QEw QbRI Qav Qa6.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywe s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yuz s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu0 s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition Yh9u(h:S)f0 ev rec:=
forall site f args x p ls rt val z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->
YN site f args ->reached(YdK(Yh f0))h site x ->
Live ev rec(ev+n2w 112)%w x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
Live ev rec(ev+n2w 112)%w z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.

Lemma Yh9v h f0 ev rec:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yl h=Yl s ->

w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Y8 s ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Qb3.Yay s ev rec ->

YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
YgTU s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Ygdd bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
(forall site args x p ls rt v z,
Yay x ev rec ->Yet x bs pl rows n bo arr tx log builder msg fence first ->
YN site(strlit "ext_code_of")args ->reached(YdK(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YEO bs tx(set_locals ls(dec_clock x)) ->(forall q,w2n rec<=w2n q ->memory z q=memory x q)) ->

Yh9u h f0 ev rec.
Proof.
intros Kind H Before After Arena M Fr Gap Stack Init Safe Price Lookup.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
destruct(Yj9 s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }

intros site f args x p ls rt val z Fns Here Visit I0 Enter Body.
assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
YN q(strlit "ext_code_of")args' ->reached(YdK(Yh f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\(forall q,w2n rec<=w2n q ->memory z' q=memory y q)).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YEO bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Ygdf s bs pl rows n bo arr tx log buf address msg fence first lo
h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YE1(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Yh5 opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgT6 opcode h x site args Op Mh Visit Here _).
destruct(wmark(YgJ opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y59 x ev ls Fr(proj2(proj2 I0))).
exact(YgSa opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YJB bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y34 s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
destruct Key as(addr&Arg&_).
destruct(YgTC x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
split;[|intros q Q;apply High;pose proof(YcD x ev rec(proj1(proj2 Wa)));lia].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yp8 s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.

+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(YdK(Yh f0))h YiM en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(Y1A en z val(fun y=>Live ev rec a y/\(forall q,w2n rec<=w2n q ->memory y q=memory x q))Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
intros i I;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru);split.
-- exact(YgZz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_&_&_&_&Hi).
intros q Q;rewrite Hi;[exact(Ru q Q)|pose proof(YcD s ev rec Stack);lia].
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YiM en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp).
exact(conj Ly Kp).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp).
exact(conj Lz Kp).

Qed.
End Loss.
End QbsF.

Module QbsG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsD QCx Qbb8 QDf QbVz Q0S QbbS QQ6 QbsE QbsF QNC QbsA QbXt QTC QSF QbXo Que Qar QJs QY QT Qb3 Qff QZ Qap QaC QaU QdH QaN Qyx QQ Qa5w QJ Qac Qag Qk5 QN Qba Qgn QNd Qa6.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywe s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yuz s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu0 s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma Yh9w h f0 ev rec target x u p:
mapped h ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yh9u s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->
reached(YdK(Yh f0))h p x ->
caller_path Ytk target u p x ->prefix_gas Ytk middle_calls p=true ->
Live ev rec(ev+n2w 112)%w x ->
Live ev rec(ev+n2w 112)%w u/\spendable u ev<=spendable x ev/\
(forall o,YlT o ev rec x ->YlT o ev rec u).
Proof.
intros M Fr Gap Stack Before After Writers Visit Walk Check Seed.
assert(Refund:forall x0 z,refund_path x0 z ->Data x0 ->Data z).
{ intros x0 z Path(R&C);split.
- intros L Input;exact(YGQ x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YGP x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x0 z,Yo2 x0 z ev ->(Links ev x0/\Tables x0/\Yln s x0 ev msg) ->(Links ev z/\Tables z/\Yln s z ev msg)).
{ intros x0 z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yp8 s x0 z ev msg Saved(YPR x0 z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxn _ _ _ _ _ _ _ _ _ _ _ _ x0 z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x0 z(refund_memory x0 z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyL x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(Yj9 s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }

set(I:=fun y=>Live ev rec a y/\spendable y ev<=spendable x ev/\
(forall o,YlT o ev rec x ->YlT o ev rec y)).
refine(prefix_price_sound I _ _ _ _ _ _ _ _ _ _ Walk Check Visit(conj Seed(conj(N.le_refl _) (fun _ A=>A)))).
- intros y z E(Ly&Y&V);split.
+exact(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y z Fr Gap Cls Before After
(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)Ly).
+split;[|intros o View;exact(YHv o y z ev rec(f_equal(@Yy _)E)(V o View))].
change(spendable(Yl z)ev<=spendable x ev);rewrite E;exact Y.
- intros f Name site y args b ls rt z val Here At(Iy&Y&V)Enter Body.
apply existsb_exists in Name as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
+pose proof Iy as(((_&Sx&_) &Px) &Bf&Ga).
assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
split.
*split.
-- exact(YgSM s bs tx msg fence first ev rec a Fr Gap Cls
(fun w=>Links ev w/\Tables w/\Yln s w ev msg)Move _ h site _ args M(or_introl eq_refl)Here y b ls rt _ z At(proj1 Iy)Enter Body Good).
-- exact(proj2(Yvs _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
*split.
2:{ intros o View;destruct(V o View)as((Bank&_) &Len).
split.
- split;[exact(Yj7 _ h o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(Yvs _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
- exact(proj2(Yfgl _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)). }
pose proof(Yh9j ev _ h M Fr y args b ls rt z val Enter
(reached_child _ _ _ _ _ _ At(YdJx _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
+destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At Iy Enter Body)as(Lz&Keep).
split;[exact Lz|].
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yq;[lia|].
destruct Fr as(_&Room&_);change(w2n ev+280<=2965299200)in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[unfold spendable,Ybi,Yj;rewrite !High by lia;exact Y|].
intros o View;destruct(V o View)as(((_&Obs) &_) &Len).
split;[|exact(YrQ y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact(proj1(proj2(proj1(proj1 Lz))))|]|exact(proj2 Lz)].
intros q W;rewrite Keep;[exact(Obs q W)|].
destruct W as([(i&Small& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
End Loss.
End QbsG.

Module QbsH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsC QCx Qbb8 QbVz Q0S QbbS QQ6 QNC QbXt QTC QSF Qx2 Qar QY QT Qb3 Qap Qbr QbM QaC QpW QdH Qk3 QaN QQ Qac Qag Qk5 QN Qa53 Qav Qa6.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Theorem Yh9x {F} mark target(u:state 64 F)p s:
caller_path mark target u p s ->
exists t,evaluate(before_mark mark p,s)=(None,t) /\Yl t=Yl u.
Proof.
induction 1.
- rewrite(before_target _ _ H);exists u;rewrite evaluate_eqn;auto.
- destruct IHcaller_path as(t&Tail&Mem).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite H0.
destruct(bool_decide _)eqn:Sh;[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|].
match type of Sh with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
- cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H0;exact IHcaller_path.
- destruct IHcaller_path as(t&Tail&Mem);destruct H0 as(vs&Args&Look&Cl).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_&&_)%bool eqn:Shapes.
+lazymatch goal with|- context[evaluate(before_mark mark q,?st)]=>change(evaluate(before_mark mark q,st)=(None,t))in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+apply Bool.andb_false_iff in Shapes;destruct Shapes as[Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywe s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yuz s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu0 s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma Yh9y start0 kb0 h f0 ev rec u:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yl h=Yl s ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yad s ev ->Y8 s ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Qb3.Yay s ev rec ->
storage_layout start0 s bs pl rows n bo arr tx log buf address msg fence first lo kb0 ->
YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->caller_path Y3A(after_access(YdK(Yh f0)))u(YdK(Yh f0))h ->
Live ev rec(ev+n2w 112)%w u.
Proof.
intros Kind H Before After Buffer Arena M Fr Gap Stack
(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Alive)Init Seed Walk.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YGQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YGP x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Yo2 x z ev ->(Links ev x/\Tables x/\Yln s x ev msg) ->(Links ev z/\Tables z/\Yln s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yp8 s x z ev msg Saved(YPR x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxn _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyL x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(Yj9 s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }

destruct(Yh9x _ _ _ _ _ Walk)as(y&Run&E).
refine(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y u Fr Gap Cls Before After
(f_equal(@Yy _)(eq_sym E))(f_equal(@memaddrs _ _)(eq_sym E))(f_equal(@be _ _)(eq_sym E))_).
refine(Yh9p s bs tx msg fence first ev rec a Fr Gap Cls
(fun x=>Links ev x/\Tables x/\Yln s x ev msg)Move h y f0 Kind Mh _ Run).
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxn _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBI s h H));split;auto|].
exact(YNR s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End QbsH.

Module QbsI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qbs8 QbsC Qap Qbr QaF QaN QQ Qk5 Qgn Qa53 QNd.
Open Scope N_scope.

Lemma Yh9z {F} target(x:state 64 F)body h:
caller_path Ytk target x body h ->
prefix_target(fun p=>Yg6 p||Ytk p) []body=Some target ->
Yg6 target=false ->
caller_path Ytk(YdK target)x(YdK body)h.
Proof.
intros Path;unfold YdK;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target Yg6 Ytk orb]in Test.
cbn[before_mark Yg6];eapply after_dec;[reflexivity|eassumption|eassumption|auto].
- cbn[prefix_target Yg6 Ytk orb]in Test.
destruct(_&&_)%bool in Test;[|discriminate].
cbn[before_mark Yg6];eapply after_seq;[reflexivity|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(Yg6(DecCall k sh f args q))eqn:C;[injection Test as<-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.

Lemma YhA0 {F} (s w:state 64 F)ev tail:
mapped s ->YH ev ->YF s ev ->Y3A tail=true ->
caller_path Y3A tail w(Y2d tail)s ->
spendable w ev+100<=spendable s ev.
Proof.
intros M Fr E Hit Path.
 
assert(P:caller_path Ytk(request_site Skip)w(Y2d(request_site Skip))s).
{ unfold Y2d,Yao5 in*.
inversion Path;subst;[discriminate|].
eapply after_dec;[reflexivity|eassumption|eassumption|].
match goal with H:caller_path _ _ _(Seq _ _)_|- _=>inversion H;subst end;[discriminate|].
eapply after_seq;[reflexivity|eassumption|].
match goal with H:caller_path _ _ _(DecCall _ _ _ _ _)_|- _=>inversion H;subst end;[discriminate|].
eapply after_bind;[reflexivity|eassumption|eassumption|eassumption|reflexivity|].
match goal with H:caller_path _ _ _(Seq(Call _ _ _)_)_|- _=>inversion H;subst end.
{ destruct tail;first[discriminate Hit|discriminate H]. }
eapply after_seq;[reflexivity|eassumption|].
match goal with H:caller_path _ ?t _ ?t _|- _=>inversion H;subst;try congruence end.
apply at_mark;reflexivity. }
destruct(Yh9f _ _ _ _ _ M Fr E P)as(u&Q&_&_&Paid).
inversion Q;subst;try discriminate;exact Paid.
Qed.
End QbsI.

Module QbsJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsB QbsC QbsD Qbs9 Qbs2 Q0S QQ6 QbsG QbsH QbsF QbsA QbsI QbXt QTC Qx2 Qar Qaw1 QT Qb3 Qff Qap Qbr QaF Qf5 QbM QaC Qk3 QaN QQ Qa5w Qab QJ Qac Qag Qk5 QN Qgn Qa53 QNd QRd Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywe s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yuz s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu0 s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YhA1 start kb h op ev rec x:
let f0:=Yaz op in let body:=Yh f0 in let pre:=YdK body in
(op=244 \/op=250) ->Yl h=Yl s ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yad s ev ->Y8 s ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Yh9u s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->
caller_path Ytk(request_site(YNQ body))x body h ->
Live ev rec(ev+n2w 112)%w x/\spendable x ev+100<=spendable s ev/\
(Ydy s ev ->YlT s ev rec x).
Proof.
intros f0 body pre Op H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Writers Path.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(E:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Cut:prefix_target(fun p=>Yg6 p||Ytk p) []body=Some(request_site(YNQ body)))
by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(Yh9z _ _ _ _ Path Cut eq_refl)as P.
assert(A:prefix_target(fun p=>Ytk p||Yao7 p) []pre=Some(Y2d(after_access pre)))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YTR _ _ _ _ _ _ _ P A eq_refl)as(u&Early&Rest).
assert(Pre:prefix_gas Yao7 Yh9k pre=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
pose proof(Yh9G(Yh9g ev) (Yh9h ev) (Yh9i ev)_ _ _
(fun f=>Yh9l(before_mark Yao7 pre)h ev f Mh Fr)_ _ _ _ _ Early Pre(reached_root _ _))as Kept.
destruct(Kept E)as(Eu&I).
change(spendable u ev<=spendable(Yl h)ev)in I;rewrite H in I;change(spendable u ev<=spendable s ev)in I.
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
assert(Mark:Y3A(after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(A2:prefix_target(fun p=>Y3A p||Yao7 p) []pre=Some(Y2d(after_access pre)))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(B:prefix_target(fun p=>Ytk p||Y3A p) []pre=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Off:Ytk(after_access pre)=false)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YTR _ _ _ _ _ _ _ P B Off)as(v&Init&Walk).
destruct(YTR _ _ _ _ _ _ _ Init A2 eq_refl)as(w&Entry&Debit).
assert(u=w)by exact(YYB _ _ _ _ _ _ Early Entry);subst w.
pose proof(YhA0 u v ev _(path_mapped _ _ _ _ Mh Visit)Fr Eu Mark Debit)as Fee.
pose proof(Yh9y s bs pl rows n bo arr tx log buf address msg fence first lo start kb h f0 ev rec v
Kind H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Init)as V.
assert(Check:prefix_gas Ytk middle_calls(after_access pre)=true)
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(Yh9w s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec _ v x _
Mh Fr Gap Stack Before After Writers(cut_path_reaches _ _ _ _ _ Init)Walk Check V)as(L&J&Keep).
split;[exact L|split;[lia|]].
intros Len;apply Keep.
destruct(Yh9x _ _ _ _ _ Init)as(y&Eval&Same).
apply(YHv s y v ev rec(f_equal(@Yy _)(eq_sym Same))).
refine(Yh9r h y s ev rec f0 Kind Mh Fr Gap _ Eval).
apply(YHv s s h ev rec(f_equal(@Yy _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len).
Qed.
End Loss.
End QbsJ.

Module QbsK.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qbs6 Qbs7 Qch QY QT Qah QU Q0D QAN Qax Qce Qap QbU Qbr Qbu QaF Qf5 Qtb Q9A Qa1 QaN QQ QjE QbdM Qaf QJ Qk5 Qa55 QN Qba Qgn QNd QbX Qa6.
Open Scope N_scope.

Import Parameters SourceSemantics.

Import string.
Import mlstring.
Import Ast.

Import backend_common.
Local Opaque Yi evaluate.
Definition YhA2 op:=before_mark Yg6(Ygeq op).
Lemma YhA3 {F} op(s t:state 64 F)ev:
(op=244 \/op=250) ->code s=Yi ->YF s ev ->evaluate(YhA2 op,s)=(None,t) ->
YF t ev/\forall addr,addr<>(ev+n2w 72)%w ->memory t addr=memory s addr.
Proof.
intros Op C Ev Run.
assert(Writes:YbRE(Yvn[72])(fun _ _=>false)YHp(YhA2 op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(Valid:Ypk(YhA2 op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(G:keeps_key(strlit "ev")YmA(YhA2 op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
split;[exact(eq_trans(Yap _ _(proj1 active_writer_table)(YhA2 op,s)C G _ _ Run)Ev)|].
intros addr Away;assert(Foot:YeW(YhA2 op)s addr).
{ apply(YbRF(Yvn[72])(fun _ _=>false)YHp _ _ _ Writes).
- intros p u f args b ls rt At Site Pure En.
pose proof(Yeq Y0x YHp setup_reads_only u f args b ls rt(YP _ _ C _ _ At)En Pure)as Clean.
split;intros a e st dst;[intros v Reach|intro Reach];pose proof(YaT Y0x YHp setup_reads_only _(set_locals ls(dec_clock u))_ st(YP _ _ C _ _ At)Clean Reach)as Bad;discriminate Bad.
- intros a e u dst v At Ok D V.
destruct(YAb _ _ _ _ _ _ _ Ok(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _ C G At))Ev)D V)as(i&w& [<-|[]] & -> & ->).
split;[exact Away|exact Logic.I].
- intros a e u dst At Bad;discriminate Bad. }
exact(YgR(YhA2 op)s addr C Foot(_,_) (reached_root _ _)Valid _ _ Run).
Qed.

Lemma YhA4 {F} op target(site s:state 64 F)ev:
(op=244 \/op=250) ->mapped s ->YF s ev ->
caller_path Yg6 target site(Ygeq op)s ->
spendable site ev=spendable s ev.
Proof.
intros Kind M Ev Path.
destruct(YfH _ _ _ _ _ Path)as(z&Run&Same).
destruct(YhA3 op s z ev Kind(proj1 M)Ev Run)as(_&Keep).
unfold spendable,Ybi,Yj;rewrite<-(f_equal fst Same:memory z=memory site).
rewrite !Keep by(intro E;apply Ydn in E;change(dimword 64)with 18446744073709551616 in*;lia);reflexivity.
Qed.
End QbsK.

Module QbsL.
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
Import QmG QbsD QMa QDf QbsK Qch Qh2 Qap Qa1 QpW QaN QQ Qbm Qab QbdM QaE QJ Qk5 QN SiteEm QG Qat Qgn.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YhA5 {F}(start s t o:state 64 F)ev rec args:
mapped start ->reached QG.entry_call start(discard "extend_memory" args)s ->
YH ev ->w2n rec+104<=w2n ev ->YlT o ev rec s ->evaluate(discard "extend_memory" args,s)=(None,t) ->
mapped t/\YlT o ev rec t/\spendable t ev<=spendable s ev.
Proof.
intros M At Fr Gap View Call.
pose proof View as(((St&_) &Buf&Arena) &Len).
assert(Stack:Yh4 s ev rec)by exact(conj St Len).
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[exact(YQ _ _ _ _ Call Ms)|].
destruct(YaN YI(discard "extend_memory" args)s)as(j&W).
destruct(YCu s t _ _ j Call W)as(vs&p&ls&rt&rv&z&grade&Args&Look&Body&_& -> &_).
assert(Tick:clock s<>0)by(intro Z;rewrite evaluate_eqn in Call;cbn[discard evaluate_body]in Call;rewrite Args,Look,Z in Call;discriminate).
assert(Enter:QJ.entry_call s(strlit "extend_memory")args p ls rt)by(exists vs;auto).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as Hit.
destruct(YdJw QG.entry_call start _(proj1 M)eq_refl Hit)as(amount&Arg&Small&_).
destruct(YZu start s ev rec M Fr Gap _ z amount rv Hit Ms
(conj Stack(N.le_refl _)) (proj1 Stack)Buf Arena Arg Small Body)as((_&Aligned) &Pay).
split;[split;[|exact Aligned]|exact Pay].
exact(YFm start s z o(discard "extend_memory" args)ev rec args _ _ _ _(proj1 M)At(conj eq_refl eq_refl)Ms Fr Gap(proj1 View)Enter Body Logic.I).
Qed.

Lemma YhA6 {F} op(o s t:state 64 F)target ev rec:
(op=244 \/op=250) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YlT o ev rec s ->
caller_path Yg6 target t(Ygeq op)s ->
YlT o ev rec t/\spendable t ev=spendable s ev.
Proof.
intros Kind M Fr Gap View Walk.
pose proof(proj1(proj1(proj1(proj1(proj1 View)))))as E.
split;[|exact(YhA4 op _ t s ev Kind M E Walk)].
destruct(YfH _ _ _ _ _ Walk)as(y&Eval&Same).
apply(YHv o y t ev rec(eq_sym Same)).
refine(Yh9q _ s y o ev rec None _ M Fr Gap View Eval Logic.I).
destruct Kind as[->| ->];vm_compute;reflexivity.
Qed.
End QbsL.

Module QbsM.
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
Import QmG QMa QDf Qbs6 QbsK QT QU Qh2 Qap QaF Qf5 QbM Qtb Qa1 QaN QQ Qbm Qab QbdM QaE QJ Qk5 Qa55 Qaa QN SiteEm QG Qat Qgn QNd Qav.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YhA7 {F}(start s t:state 64 F)ev rec args:
mapped start ->reached QG.entry_call start(discard "extend_memory" args)s ->
YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->
Yad s ev ->Y8 s ->evaluate(discard "extend_memory" args,s)=(None,t) ->
mapped t/\YF t ev/\spendable t ev<=spendable s ev.
Proof.
intros M At Fr Gap Stack Buf Arena Call.
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[exact(YQ _ _ _ _ Call Ms)|].
destruct(YaN YI(discard "extend_memory" args)s)as(j&W).
destruct(YCu s t _ _ j Call W)as(vs&p&ls&rt&rv&z&grade&Args&Look&Body&_& -> &_).
assert(Tick:clock s<>0)by(intro Z;rewrite evaluate_eqn in Call;cbn[discard evaluate_body]in Call;rewrite Args,Look,Z in Call;discriminate).
assert(Enter:QJ.entry_call s(strlit "extend_memory")args p ls rt)by(exists vs;auto).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as Hit.
destruct(YdJw QG.entry_call start _(proj1 M)eq_refl Hit)as(amount&Arg&Small&_).
destruct(YZu start s ev rec M Fr Gap _ z amount rv Hit Ms
(conj Stack(N.le_refl _)) (proj1 Stack)Buf Arena Arg Small Body)as((((E&_) &_) &_) &Pay).
exact(conj E Pay).
Qed.
End QbsM.

Module QbsN.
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
Import QfI Qbs9 Qbr8 QDf Qbs6 QbsM QY QT QU QgA Qb3 Qff Qap QaF Qf5 QbM QaN QQ Qbm Qab QoU QbD QJ Qag Qk5 Qa55 Qaa QN QG Qba Qgn QNd Qkl QRd Qav.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YhA8 {F} target(site s:state 64 F)tail:
code s=Yi ->caller_path Yg6 target site(request_site tail)s ->
exists x request,caller_path Yg6 target site(YaoC tail)x/\
reached(request_site tail)s(YaoC tail)x/\
Ya x(strlit "gw")request/\Yy x=Yy s.
Proof.
intros C Path.
unfold request_site in Path.
inversion Path as[Hit| | |key sh f args q st pc ls rt v mid Off Enter Call Sv St P];subst;[discriminate|].
destruct(Ye9 _ Sv)as(request& ->).
pose proof Enter as(vs&Args&Look&Tick);rewrite C in Look.
assert(Check:arithmetic_function 1(strlit "sat_word")=true)by(vm_compute;reflexivity).
pose proof(Yta 1 _ Check _ _ _ _ Look(set_locals ls(dec_clock s))_ _ C Call)as Same.
eexists;exists request;split;[exact P|split].
- eapply reached_child;[apply reached_root|eapply continuation_run;first[eassumption|reflexivity]].
- split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Same].
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QbsN.

Module QbsO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbsD QbeK Qbs6 Qbs7 Qch QY QT QU Qap QaG Qak QaF Qf5 Q9A QaN QQ QJ Qk5 Qa55 QN Qba Qgn QNd Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition YhA9:prog 64:=DecCall(strlit "started")One(strlit "generic_call") []Skip.
Lemma YhAA {F}(s site:state 64 F)target tail:
caller_path Yg6 target site(YaoC(Seq YaoI tail))s ->
exists paid rest,caller_path Yg6 target site(Seq YaoI tail)paid/\
evaluate(YaoI,paid)=(None,rest) /\caller_path Yg6 target site tail rest/\
caller_path Yg6 YhA9 paid(YaoC YhA9)s/\
caller_path Yg6 YhA9 rest(YaoC(Seq YaoI YhA9))s/\
reached(YaoC(Seq YaoI tail))s tail rest.
Proof.
intros Path;unfold YaoC in Path.
inversion Path as[Hit| | |key sh f args q st pc ls rt v mid Off Enter Call Sv St P];subst;[discriminate|].
destruct(Y0F _ _ _ _ _ _ P eq_refl)as(paid&Charge&More).
destruct(Y0F _ _ _ _ _ _ More eq_refl)as(rest&Store&Exit).
exists paid,rest;split;[exact More|split;[exact Store|split;[exact Exit|]]].
split.
- eapply after_bind;[reflexivity|exact Enter|exact Call|exact Sv|reflexivity|].
eapply after_seq;[reflexivity|exact Charge|apply at_mark;reflexivity].
- split.
+eapply after_bind;[reflexivity|exact Enter|exact Call|exact Sv|reflexivity|].
eapply after_seq;[reflexivity|exact Charge|].
eapply after_seq;[reflexivity|exact Store|apply at_mark;reflexivity].
+unfold YaoC.
eapply reached_child;[|exact(seq_right_run _ _ _ _ Store)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Charge)].
eapply reached_child;[apply reached_root|eapply continuation_run;first[eassumption|reflexivity]].
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhAB(s site o:S)op ev rec request gas:
let body:=Yh(Yaz op)in
(op=244 \/op=250) ->mapped s ->YH ev ->YF s ev ->Ya s(strlit "gw")request ->
w2n rec+104<=w2n ev ->YlT o ev rec s ->
caller_path Yg6(Y38 body)site(YaoC(YNQ body))s ->
eval site YG9=Some(ValWord gas) ->
exists rest,caller_path Yg6(Y38 body)site(YL0 body)rest/\
reached(YaoC(YNQ body))s(YL0 body)rest/\
YlT o ev rec rest/\spendable rest ev+w2n gas=spendable s ev.
Proof.
intros body Kind M Fr Act Req Gap View Path Field.
assert(Shape:YNQ body=Seq YaoI(YL0 body))by(unfold body;destruct Kind as[->| ->];reflexivity).
rewrite Shape in Path.
destruct(YhAA _ _ _ _ Path)as(paid&rest&Walk&Store&Exit&ToPaid&ToRest&Visit).
destruct(Yh9d _ _ _ _ _ _ M Fr Act Req ToPaid)as(u&child&Stop&Mcg&_&E&Debit).
assert(u=paid)by(inversion Stop;subst;try discriminate;reflexivity);subst u.
rewrite<-Shape in Walk.
assert(Stable:preserves_to Yg6(strlit "mcg")(YNQ body)=true).
{ unfold body;destruct Kind as[->| ->];vm_compute;reflexivity. }
pose proof(path_local _ _ _ _ _ _ Walk Stable)as Seen.
rewrite Mcg in Seen;unfold YG9 in Field;cbn[eval]in Field;rewrite Seen in Field;injection Field as<-.

exists rest;split;[exact Exit|split;[rewrite Shape;exact Visit|]].
split.
- destruct(YfH _ _ _ _ _ ToRest)as(y&Eval&Same).
apply(YHv o y rest ev rec(eq_sym Same)).
refine(Yh9q _ s y o ev rec None _ M Fr Gap View Eval Logic.I).
vm_compute;reflexivity.
- destruct(YtD _ _ _ _ Store)as(v&V).
destruct(YaoJ _ _ _ _ V)as(a&b&_&_& ->).
destruct(YbH _ _ _ _ _ _(Ydx paid _ ev 184 E)V Store)as(_&_&Keep).
rewrite<-Debit;unfold spendable,Ybi,Yj.
rewrite !Keep by(intro H;apply Ydn in H;change(dimword 64)with 18446744073709551616 in*;lia);reflexivity.
Qed.
End QbsO.

Module QbsP.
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
Import QbsD Qbs9 QbsL Qbr8 QbsN Qbs6 QbsO QY QT QU QgA Qb3 Qff Qap Qf5 Qtb Q9A Qa1 QaN QQ Qbm Qab QbdM QoU QJ Qk5 Qa55 Qaa QN QG Qba Qgn QNd Qkl QRd.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhAC(start a h t:S)op ev rec ret:
let body:=Yh(Yaz op)in
(op=244 \/op=250) ->mapped start ->reached QG.entry_call start body h ->
YH ev ->w2n rec+104<=w2n ev ->evaluate(body,h)=(Some(panSem.Return ret),t) ->
(forall x,caller_path Ytk(request_site(YNQ body))x body h ->
YlT a ev rec x/\spendable x ev+2<=spendable a ev) ->
(forall en mid gas,reached body h Ybn en ->Yl7 en ->
Ya en(strlit "gas")gas ->Yay en ev rec ->Yeb a en ev rec ->
Ydy en ev ->spendable en ev+w2n gas+2<=spendable a ev ->
evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Yl5 a mid ev rec) ->
Yl5 a t ev rec.

Proof.
intros body Kind M At Fr Gap Run Before Launched.
refine(Yh9R op a h t ev rec ret Kind(path_mapped _ _ _ _ M At)Fr Gap Run _ Launched).
intros site pre gas Path Exec Data Field.
assert(Cut:prefix_target(fun p=>Yg6 p||Ytk p) []body=Some(request_site(YNQ body)))
by(unfold body;destruct Kind as[->| ->];reflexivity).
destruct(YTR _ _ _ _ _ _ _ Path Cut eq_refl)as(x&Early&After).
destruct(Before x Early)as(Vx&Paid).
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Visit))as Mx.
destruct(YhA8 _ _ _ _(proj1 Mx)After)as(u&request&Walk&Step&Req&Same).
pose proof(Yn _ _ _ _ _ _ Visit Step)as Local.
pose proof(Yn _ _ _ _ _ _ At Local)as All.

pose proof(YHv a x u ev rec Same Vx)as Vu.
pose proof(proj1(proj1(proj1(proj1(proj1 Vu)))))as Eu.
destruct(YhAB u site a op ev rec request gas Kind(path_mapped _ _ _ _ M All)Fr Eu Req Gap Vu Walk Field)
as(rest&More&R&Vr&Debit).
assert(Shape:YL0 body=Seq(discard "extend_memory"[Y1E])(Ygeq op))
by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(Yn _ _ _ _ _ _ All R)as Hit.
fold body in Hit,More;rewrite Shape in Hit,More.
destruct(Y0F _ _ _ _ _ _ More eq_refl)as(z&Call&Tail).
destruct(YhA5 start rest z a ev rec _ M(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))
Fr Gap Vr Call)as(Mz&Vz&Drop).
destruct(YhA6 op a z site _ ev rec Kind Mz Fr Gap Vz Tail)as((((Stack&Obs) &_) &Len) &Final).
refine(conj Stack(conj Obs(conj Len _))).
assert(B:spendable u ev=spendable x ev)by(unfold spendable,Ybi,Yj;now rewrite(f_equal fst Same:memory u=memory x)).
lia.
Qed.
End QbsP.

Module QbsQ.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import Qag QU QQ QY QhR Qc0 Qbn Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qac Qaa Qkl Qe8 Qjs.
Local Opaque evaluate Yi.
Import QbDM QmG.
Theorem YhAD {F}(s t:state 64 F)ev empty err gas:
Ya s(strlit "gas")gas ->
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybn,s)=(Some(Exception evm_tag err),t) ->
exists u last branch,Ya u(strlit "gas")gas/\ (branch=YPE \/branch=snd YxF) /\
reached Ybn s branch u/\
evaluate(branch,u)=(Some(Exception evm_tag err),last) /\Yl t=Yl last/\globals u=globals s/\
(forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros Gas Code Ev Empty Run.
pose proof(reached_root Ybn s)as Root;rewrite begin_generic_shape in Run;change(reached Ybn s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YEG(Dec(strlit "msg")One(Yba(strlit "ev")112)YaoX)))s)in Root.
destruct(Yd7x true _ _ _ _ _ _ err Run)as(e&z&Read&Next&End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YFx YEG _ x z err Code ltac:(vm_compute;reflexivity)Next)as(y&Clear&Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcMp x y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(Yd7x true _ _ _ _ _ _ err Body)as(v&last&V&Tail&End2).
destruct(QiG.YQU _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
assert(Loc:locals y=locals x).
{ destruct(YaN YI YEG x)as(k&W).
destruct(YCu x y _ _ k Clear W)as(vs&p&ls&sh&rv&post&j&Args&Lookup&Call&_& -> &_).
reflexivity. }
assert(Amt:Ya u(strlit "gas")gas).
{ unfold Ya,u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(strlit "gas"=strlit "msg"));[discriminate|];destruct(decide(strlit "gas"=strlit "empty"));[discriminate|exact Gas]. }
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Yba(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YUt(snd YxF),u)=(Some(Exception evm_tag err),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YUt,u))as[[r|]mid]eqn:Guard.
2:{ destruct(Yaoz _ _ Guard)as(-> &_).
exists u,last,(snd YxF);split;[exact Amt|split;[now right|split]].
- exact(reached_child _ _ _ _ _ _ D(seq_right_run _ _ _ _ Guard)).
- split;[exact Tail|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]]. }
injection Tail as -> ->.
unfold YUt in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u(fst(fst YxF)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate Guard].
exists u,last,YPE;split;[exact Amt|split;[now left|split]].
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run(fst(fst YxF))YPE panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]].
Qed.
End QbsQ.

Module QbsR.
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
Import asm.
Import QmG Qeo QaB QbrY Qbs3 QY QU QqM Qx7 Qj8 Qb3 Qap QaK Qak QaF Q0y QbDI Qa1 QpW QQ Qrj Qab QaE QbCP Qcg QJ Qac QN Qat Qba Qgn Qkl Qa6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.


Import QbsQ QbXw QbDM QwW QH5 Qe8 Qav Qk4 QZ.
Lemma YhAE {F}(s t:state 64 F)ev rec rv:
mapped s ->YH ev ->Ya3 s ev rec ->
evaluate(YIG,s)=(Some(Exception evm_tag rv),t) ->spendable t ev=spendable s ev.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Run.
set(args:=[panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]]:list(exp 64)).
change(evaluate(Seq(discard "stack_push" args)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(Exception evm_tag rv),t))in Run.

rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(discard "stack_push" args,s))as[[r|]u]eqn:Call.
- injection Run as -> ->.
destruct(YcMG s t args ev rv M Fr Ev(YesR _ _ Stack)Call)as(_&_&Data).
unfold spendable,Ybi,Yj;rewrite(f_equal fst Data:memory t=memory s);reflexivity.
- rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;discriminate.
Qed.
Lemma YhAF {F}(s t:state 64 F)ev rec rv gas:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
Ya s(strlit "gas")gas ->evaluate(YPE,s)=(Some(Exception evm_tag rv),t) ->
spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Fr Gap Stack Gas Run.
assert(Is:Ydw s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(YFx(Yux 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YFx(Yux 72 "reservoir")_ u t rv(proj1(YQ _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YFx Ypu _ v t rv(proj1(YQ _ _ _ _ B(YQ _ _ _ _ A M)))ltac:(vm_compute;reflexivity)End)as(w&Cond&Push).
pose proof(Yfym s u s ev rec(Yfn(strlit "ev")64)(Op Add[Yba(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfym u v s ev rec(Yfn(strlit "ev")72)(Op Add[Yba(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YQ _ _ _ _ B(YQ _ _ _ _ A M))as Mv.
pose proof(Yfyn v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(YhAE w t ev rec rv(YQ _ _ _ _ Cond Mv)Fr(proj1(proj1 Iw))Push).
refine(N.le_trans _ _ _(Yh8L v w ev Mv Fr(proj1(proj1(proj1 Iv)))Cond)_).
destruct(Yaob _ _ _ _ A)as(e&reg&g&Act&Amt&Reg&Total&Keep).
destruct(Yaob _ _ _ _ B)as(e' &_&_&Act' &_&_&_&Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Ev;rewrite Ev in Act;injection Act as<-.
rewrite(proj2(Ybj _ _ _ _ A)),Ev in Act';injection Act' as<-.
unfold Ya in Gas,Amt;rewrite Gas in Amt;injection Amt as<-.
unfold spendable,Ybi,Yj in*.
rewrite Other,Other,(Keep(ev+n2w 192)%w)by(intro E;apply Ydn in E;change(dimword 64)with 18446744073709551616 in*;lia).
rewrite Total,Reg;pose proof(Yaxp reg gas);lia.
Qed.

Theorem YhAG {F}(s t:state 64 F)ev rec flag gas:
mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
Ya s(strlit "gas")gas ->
evaluate(Ybn,s)=(Some(Exception evm_tag flag),t) ->
spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Ga Fr Gap Sx Gas Run.
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).

destruct(YhAD s t ev empty flag gas Gas(proj1 M)Ev Empty Run)as(u&last&branch&Amount&Kind&At&Branch&End&Gl&Mem).
assert(Iu:Ydw s u ev rec).
{ apply(Yfyl s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjv List.In]in In|-*;tauto. }
assert(Keep:forall i,i=64 \/i=192 ->Yj u ev i=Yj s ev i).
{ intros i I;apply Mem;intros j J E;cbn[List.In]in J;apply Ydn in E;change(dimword 64)with 18446744073709551616 in*;lia. }
change(spendable(Yl t)ev<=spendable s ev+w2n gas);rewrite End.

destruct Kind as[->| ->].
- refine(N.le_trans _ _ _(YhAF u last ev rec flag gas(path_mapped _ _ _ _ M At)Fr Gap(proj1 Iu)Amount Branch)_).
unfold spendable,Ybi;rewrite !Keep by auto;lia.
- assert(Gu:Y8 u)by(unfold Y8,YaL in*;rewrite Gl;exact Ga).
assert(Ar:child_arena u rec).
{ destruct Gu as(hp&fp&top& (_&Fp&T) &_&_&_&Ord&_).
destruct(proj1 Iu)as(_& (b&cap&top1&_&_&T1&Tr&_) &_).
rewrite T in T1;injection T1 as<-;exists fp,top;auto. }
destruct(YgSb u last rec flag(path_mapped _ _ _ _ M At)Gu Ar Branch)as(_&Words).
assert(Same:forall i,i=64 \/i=192 ->Yj last ev i=Yj u ev i).
{ intros i I;apply Words;right;rewrite Yq by(destruct Fr as(_&Rf&_);change(w2n ev+280<=2965299200)in Rf;change(dimword 64)with 18446744073709551616;lia);lia. }
change(spendable last ev<=spendable s ev+w2n gas).
unfold spendable,Ybi;rewrite !Same,!Keep by auto;lia.
Qed.
End QbsR.

Module QbsS.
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
Import asm.
Import Qeo QaB Qbr8 QbHS Qbs4 QJs Qe2 QFZ QY QT QU QqM Qx7 QgA Qj8 Qb3 Qff QcA Qap QaK Qak QaF QDW Q0y QbDI Qbq QpW QQ QCY QeF Qrj Qab Qbn Qao QJ Qbw Qac Qag Qa62 QbDF QN Qgn Qkl Qa6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Import QbsR QbXw Qbs5 Qbr9 QbDM Qe8 Qav Qk4 QZ.
Lemma YhAH {F}(s t:state 64 F)ev rec rv:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
evaluate(YPE,s)=(Some(Exception evm_tag rv),t) ->Yj t ev 32=Yj s ev 32.
Proof.
intros M Fr Gap Stack Run.
assert(Is:Ydw s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(YFx(Yux 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YFx(Yux 72 "reservoir")_ u t rv(proj1(YQ _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YFx Ypu _ v t rv(proj1(YQ _ _ _ _ B(YQ _ _ _ _ A M)))ltac:(vm_compute;reflexivity)End)as(w&Cond&Push).
pose proof(Yfym s u s ev rec(Yfn(strlit "ev")64)(Op Add[Yba(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfym u v s ev rec(Yfn(strlit "ev")72)(Op Add[Yba(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YQ _ _ _ _ B(YQ _ _ _ _ A M))as Mv.
pose proof(Yfyn v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(Yfgg YIG w t ev rec 2 _ reject_push_effect(YQ _ _ _ _ Cond Mv)Fr Gap(proj1 Iw)Push eq_refl).
rewrite(Yh9L v w ev Mv Fr(proj1(proj1(proj1 Iv)))Cond).
destruct(Yaob _ _ _ _ A)as(e&reg&g&Act&Amt&Reg&Total&Keep).
destruct(Yaob _ _ _ _ B)as(e' &_&_&Act' &_&_&_&Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Ev;rewrite Ev in Act;injection Act as<-.
rewrite(proj2(Ybj _ _ _ _ A)),Ev in Act';injection Act' as<-.
unfold Yj;rewrite Other,Keep by(intro E;apply Ydn in E;change(dimword 64)with 18446744073709551616 in*;lia);reflexivity.
Qed.

Theorem YhAI {F}(a s t:state 64 F)ev rec flag gas:
mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
Ya s(strlit "gas")gas ->Yeb a s ev rec ->Ydy s ev ->
spendable s ev+w2n gas<=spendable a ev ->
evaluate(Ybn,s)=(Some(Exception evm_tag flag),t) ->
Yra a t ev rec.
Proof.
intros M Ga Fr Gap Sx Gas Obs Len Budget Run.

assert(Ar:child_arena s rec).
{ destruct Ga as(hp&fp&top& (_&Fp&T) &_&_&_&Ord&_).
destruct Sx as(_& (b&cap&top1&_&_&T1&Tr&_) &_).
rewrite T in T1;injection T1 as<-;exists fp,top;auto. }
destruct(Yfyy s t ev rec flag M Fr Gap Ga Ar Sx Run)as(((Et&Rt&Em&_) &_) &Keep).
split;[exact Et|split;[exact Rt|split;[exact Em|]]].
split;[intros p I;rewrite(Keep p I);exact(Obs p I)|].
split;[|exact(N.le_trans _ _ _(YhAG s t ev rec flag gas M Ga Fr Gap Sx Gas Run)Budget)].
apply(YrQ s t ev Len).
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(YfSo s t ev empty flag(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
assert(Iu:Ydw s u ev rec).
{ apply(Yfyl s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjv List.In]in In|-*;tauto. }
rewrite(f_equal(@memory 64 _)End:memory t=memory last).
transitivity(Yj u ev 32).
- destruct Cases as[->| ->].
+exact(YhAH u last ev rec flag(path_mapped _ _ _ _ M At)Fr Gap(proj1 Iu)Branch).
+assert(Gu:Y8 u)by(unfold Y8,YaL in*;rewrite Gl;exact Ga).
assert(Au:child_arena u rec)by(unfold child_arena;rewrite Gl;exact Ar).
apply(proj2(YgSb u last rec flag(path_mapped _ _ _ _ M At)Gu Au Branch)).
right;rewrite Yq by(destruct Fr as(_&Rf&_);change(w2n ev+280<=2965299200)in Rf;change(dimword 64)with 18446744073709551616;lia);lia.
- apply Mem;intros i I E;cbn[List.In]in I;apply Ydn in E;change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
End QbsS.

Module QbsT.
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
Import QbsD Qbs9 QbsL Qbr8 QbsN Qbs6 QbsO QY QT QU QgA Qb3 Qff Qap Qf5 Qtb Q9A Qa1 QaN QQ Qbm Qab QbdM QoU QJ Qk5 Qa55 Qaa QN QG Qba Qgn QNd Qkl QRd.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qbr9 QbsS Qch QjP QC2 QDW QRT Qe8 Qac Qag Qa7 Qaw QjE Qav.
Import extra.
Local Opaque Yh.
Theorem YhAJ(start a h t:S)op ev rec ret:
let body:=Yh(Yaz op)in
(op=244 \/op=250) ->mapped start ->reached QG.entry_call start body h ->
YH ev ->w2n rec+104<=w2n ev ->evaluate(body,h)=(Some(Exception(strlit "EvmErr")ret),t) ->
(forall x,caller_path Ytk(request_site(YNQ body))x body h ->
YlT a ev rec x/\spendable x ev+2<=spendable a ev) ->

(forall en,reached body h Ybn en ->Y8 en) ->
(evaluate(YdK body,h)=(Some(Exception(strlit "EvmErr")ret),t) ->Yra a t ev rec) ->
Yra a t ev rec.
Proof.
intros body Kind M0 At0 Fr Gap Run Before Arena EarlyFault.
pose proof(path_mapped _ _ _ _ M0 At0)as M.
assert(Cut:prefix_target Yg6[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw body))QDW.after_started))by(unfold body;destruct Kind as[->| ->];reflexivity).
destruct(YDo _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)
as[Early|(site&last&Path&Site&Bind)];[exact(EarlyFault Early)|].
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(res&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Bind].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate Bind].
destruct(clock site=?0)eqn:Tick;[discriminate Bind|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Bind.
pose proof Look as Fn;rewrite(Yll _ _ _ _ Site),(proj1 M)in Fn;apply Yaod in Fn;subst b.
assert(Entry:QJ.entry_call site(strlit "generic_call")(fst(Ykw body))(Yh guestFn_generic_call)ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ _ _ _ _ Entry))as At.
destruct(evaluate(Yh guestFn_generic_call,_))as[[r|]mid]eqn:Body;[destruct r|];try discriminate Bind.
- destruct(_&&_)%bool;[|discriminate Bind].
destruct(evaluate(after_started,_))as[r fin]eqn:Tail;injection Bind as ->_.
exfalso;refine(Yjw(after_started,_)_(eq_refl:evm_free YeH after_started=true)_ _ Tail ret eq_refl).
exact(proj1(YQ _ _ _ _ Body(path_mapped _ _ _ _ M At))).

- injection Bind as -> -> <-.
assert(First:List.nth_error(fst(Ykw body))0=Some YG9)by(unfold body;destruct Kind as[->| ->];reflexivity).
rewrite(Yll _ _ _ _ Site),(proj1 M)in Look.
destruct(Yh9Q site _ _ _ _ _ First Args Look)as(gas&Arg&Gas).
change(Yra a(Yl t)ev rec);rewrite Exit.

assert(Paid:Yay site ev rec/\Yeb a site ev rec/\Ydy site ev/\
spendable site ev+w2n gas+2<=spendable a ev).
{ assert(P0:caller_path Yg6(Y38 body)site body h)by(unfold Y38,Ykw;rewrite Cut;exact Path). clear Cut At;rename M into Mh;rename M0 into M;rename At0 into At.
assert(Cut:prefix_target(fun p=>Yg6 p||Ytk p) []body=Some(request_site(YNQ body)))
by(unfold body;destruct Kind as[->| ->];reflexivity).
destruct(YTR _ _ _ _ _ _ _ P0 Cut eq_refl)as(x&Early&After).
destruct(Before x Early)as(Vx&Paid).
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Visit))as Mx.
destruct(YhA8 _ _ _ _(proj1 Mx)After)as(u&request&Walk&Step&Req&Same).
pose proof(Yn _ _ _ _ _ _ Visit Step)as Local.
pose proof(Yn _ _ _ _ _ _ At Local)as All.

pose proof(YHv a x u ev rec Same Vx)as Vu.
pose proof(proj1(proj1(proj1(proj1(proj1 Vu)))))as Eu.
destruct(YhAB u site a op ev rec request gas Kind(path_mapped _ _ _ _ M All)Fr Eu Req Gap Vu Walk Arg)
as(rest&More&R&Vr&Debit).
assert(Shape:YL0 body=Seq(discard "extend_memory"[Y1E])(Ygeq op))
by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(Yn _ _ _ _ _ _ All R)as Hit.
fold body in Hit,More;rewrite Shape in Hit,More.
destruct(Y0F _ _ _ _ _ _ More eq_refl)as(z&Call&Tail).
destruct(YhA5 start rest z a ev rec _ M(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))
Fr Gap Vr Call)as(Mz&Vz&Drop).
destruct(YhA6 op a z site _ ev rec Kind Mz Fr Gap Vz Tail)as((((Stack&Obs) &_) &Len) &Final).
refine(conj Stack(conj Obs(conj Len _))).
assert(B:spendable u ev=spendable x ev)by(unfold spendable,Ybi,Yj;now rewrite(f_equal fst Same:memory u=memory x)).
lia.

}
destruct Paid as(Stack&Obs&Len&Pay).
exact(YhAI a _ mid ev rec ret gas(path_mapped _ _ _ _ M At) (Arena _ At)Fr Gap
(Yer site(set_locals ls(dec_clock site))ev rec eq_refl Stack)Gas Obs Len
(N.le_trans _ _ _(N.le_add_r _ 2)Pay)Body).
Qed.
End QbsT.

Module QbsU.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbg QhY QbsC QDf QJs QyK QT Qon Qff QcA QZ Qap QaG QbU Qbq QqH QpW Qyx QQ QjE Qe8 QeF Qab QJ Qag Qbz Qkw QN Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Import QbsD QbsA QbsB Qbr9 QAT Qh3 QjR QVz QaF Qgn Qba QY QiA.
Lemma YhAK {F}(h t:state 64 F)stmt ev r:
Yj3(fun _=>false)(effect_function Yh9n 5)stmt=true ->
mapped h ->YH ev ->YF h ev ->
evaluate(stmt,h)=(r,t) ->YaW r ->spendable t ev<=spendable h ev.
Proof.
intros Kind M Fr Ev Run Flow.
set(Q:=fun x:state 64 F=>YF x ev/\spendable x ev<=spendable h ev).
assert(Same:forall x y,Yy y=Yy x ->Q x ->Q y).
{ intros x y E;unfold Q,YF,spendable,Ybi,Yj;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x);auto. }
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(Same x z E)).
refine(proj2(YAa _ h Q T _(YoW _ _ Q T Yh9n _ M 5)M(fun _=>false)_ _
Kind h r t(reached_root _ _)(conj Ev(N.le_refl _))Run Flow)).
- intros site f args B Here x p ls rt rr z At(E&I)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(reached_child _ _ _ _ _ _ At(call_child site x f args p ls rt Here Enter))as Hit.
unfold Yh9n in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Rd|Chg]|Cost]|Pop]|Mask].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHp in Rd;apply Ymc in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h Q f Ar T M site args Here x p ls rt rr z At(conj E I)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
*destruct(Yh9j ev _ h M Fr x args p ls rt z v Enter Hit Body E)as(V&J).
exact(conj V(N.le_trans _ _ _ J I)).
*assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Fn)as ->.
exact(Same x z(YbNC(set_locals ls(dec_clock x))z tag ex(proj1 Mx)Body)(conj E I)).
+apply bool_decide_spec in Cost;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
*destruct(Yh9l _ h ev(strlit "extend_memory_cost2")M Fr eq_refl x args p ls rt z v Enter Hit Body E)as(V&J).
exact(conj V(N.le_trans _ _ _ J I)).
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
*destruct(Yh9l _ h ev(strlit "stack_pop")M Fr eq_refl x args p ls rt z v Enter Hit Body E)as(V&J).
exact(conj V(N.le_trans _ _ _ J I)).
*pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter QAT.YeXf)as ->.
exact(Same x z(YOG(set_locals ls(dec_clock x))z tag ex(proj1 Mx)Body)(conj E I)).
+apply bool_decide_spec in Mask;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
*destruct(Yh9l _ h ev(strlit "to_address_masked")M Fr eq_refl x args p ls rt z v Enter Hit Body E)as(V&J).
exact(conj V(N.le_trans _ _ _ J I)).
*destruct Enter as(vs&_&Lg&_);rewrite(proj1 Mx)in Lg.
change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
- intros;discriminate.
Qed.

Lemma YhAL {F}(h t:state 64 F)f0 ev r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
mapped h ->YH ev ->YF h ev ->
evaluate(Yh9m f0,h)=(r,t) ->YaW r ->spendable t ev<=spendable h ev.
Proof.
intros Kind;exact(YhAK h t _ ev r(Yh9o f0 Kind)).
Qed.
End QbsU.

Module QbsV.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qao Qbr QaN Qa5w QJ Qac QN.
Open Scope N_scope.



Import Qaf QbsE Qe8.

Import QT QbU Qk5 Qa53 QjE QqH.
Definition YhAM f:=middle_calls f||YHp f.
Lemma YhAN f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
prefix_gas(evm_free YeH)YhAM(after_access(YdK(Yh f0)))=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Lemma YhAO f:YhAM f=true ->f<>strlit "charge_gas" ->YeH f=true.
Proof.
intros N Diff;unfold YhAM in N;apply Bool.orb_true_iff in N as[N|N].
- apply List.existsb_exists in N as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG;destruct InG as[<-|[<-|[<-|[<-|[]]]]];try contradiction;vm_compute;reflexivity.
- unfold YHp in N;apply Ymc in N.
assert(C:List.forallb YeH YcNT=true)by(vm_compute;reflexivity).
exact(proj1(List.forallb_forall _ _)C f N).
Qed.
End QbsV.

Module QbsW.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qao Qbr QaN Qa5w QJ Qac QN.
Open Scope N_scope.



Import Qaf QbsE Qe8.
Section FaultPath.
Context {F:Type} (P:state 64 F->Prop).
Hypothesis Data:forall x y,Yl y=Yl x ->P x ->P y.
Context(root:prog 64)(start:state 64 F)(allow:mlstring->bool).
Hypothesis Normal:forall f,allow f=true ->Yh9s P root start f.
Hypothesis Fault:forall f,allow f=true ->forall site s args p ls rt t v,
YN site f args ->reached root start site s ->P s ->entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(Exception evm_tag v),t) ->P t.
Local Opaque evaluate Yi.
Lemma YhAP p:straight_gas allow p=true ->forall s t err,reached root start p s ->
evaluate(p,s)=(Some(Exception evm_tag err),t) ->P s ->P t.
Proof.
induction p;cbn[straight_gas];try discriminate 1.
- intros _ s t err R E;rewrite evaluate_eqn in E;discriminate E.
- intros H s t err R E Ps;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:Run.
+injection E as -> ->;exact(IHp1 A _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run Ps).
+exact(IHp2 B _ _ _(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))E
(Yh9t P Data root start allow Normal p1 A s u(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run Ps)).
- intros H s t err R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval s e)as[[[w]| | ]|]eqn:Guard;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ _ _ _ _ Guard))as At.
destruct(negb _)eqn:Take;[exact(IHp1 A _ _ _ At E)|exact(IHp2 B _ _ _ At E)].
- destruct o as[[[dst|] [h|]]|];try discriminate 1.
intros H s t err R E Ps;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u]eqn:Run;[destruct r|];try discriminate E.
+destruct(negb _)in E;discriminate E.
+injection E as -> -> <-.
assert(Enter:entry_call s m l body ls rt)by(exists vs;auto).
refine(Data u _ _ _);[reflexivity|];refine(Fault m H _ s l body ls rt u err _ R Ps Enter Run);split;reflexivity.
Qed.

Hypothesis Code:code start=Yi.
Lemma YhAQ(mark:prog 64->bool) (Stop:forall p,mark p=true ->evm_free YeH p=true)
p:prefix_gas mark allow p=true ->forall s t err,reached root start p s ->
evaluate(p,s)=(Some(Exception evm_tag err),t) ->P s ->P t.
Proof.
induction p;intros Q st t err Reach E Ps;cbn[prefix_gas]in Q;
match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;
try solve[match type of Reach with reached _ _ ?q _=>exfalso;exact(Yjw(q,st) (YP _ _ Code _ _ Reach) (Stop q Mark)_ _ E err eq_refl)end];try discriminate Q.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[val|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate E].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
refine(Data z _ _ _);[reflexivity|];exact(IHp Q _ _ _(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))Tail(Data st(set_var _ _ st)eq_refl Ps)).
- apply Bool.andb_true_iff in Q as[A B].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:Left.
+injection E as -> ->;exact(YhAP _ A _ _ _(reached_child _ _ _ _ _ _ Reach(seq_left_run _ _ _))Left Ps).
+exact(IHp2 B _ _ _(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ Left))E
(Yh9t P Data root start allow Normal p1 A st z(reached_child _ _ _ _ _ _ Reach(seq_left_run _ _ _))Left Ps)).
- apply Bool.andb_true_iff in Q as[A B].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock st=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
2:{ injection E as -> -> <-;refine(Data z _ _ _);[reflexivity|];refine(Fault m0 A _ st l b ls rt z err _ Reach Ps Called Call);split;reflexivity. }
destruct(_&&_)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
refine(Data endst _ _ _);[reflexivity|];apply(IHp B _ _ _ R Tail).
refine(Data z _ _ _);[reflexivity|];refine(Normal m0 A _ st l b ls rt z _ _ Reach Ps Called Call);split;reflexivity.
Qed.
End FaultPath.
End QbsW.

Module QbsX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsD QCx Qbb8 QDf QbVz Q0S QbbS QQ6 QbsE QbsF QNC QbsA QbXt QTC QSF QbXo Que Qar QJs QY QT Qb3 Qff QZ Qap QaC QaU QdH QaN Qyx QQ Qa5w QJ Qac Qag Qk5 QN Qba Qgn QNd Qa6.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Import Qbg Qaf Qab QbsV QbsW QjE QqH QbU Qe8 QVz Qam Qel.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywe s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yuz s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu0 s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YhAR h f0 ev rec err x u p:
mapped h ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yh9u s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->
reached(YdK(Yh f0))h p x ->
evaluate(p,x)=(Some(Exception evm_tag err),u) ->prefix_gas(evm_free YeH)YhAM p=true ->
Live ev rec(ev+n2w 112)%w x ->
Live ev rec(ev+n2w 112)%w u/\spendable u ev<=spendable x ev/\
(forall o,YlT o ev rec x ->YlT o ev rec u).
Proof.
intros M Fr Gap Stack Before After Writers Visit Walk Check Seed.
assert(Refund:forall x0 z,refund_path x0 z ->Data x0 ->Data z).
{ intros x0 z Path(R&C);split.
- intros L Input;exact(YGQ x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YGP x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x0 z,Yo2 x0 z ev ->(Links ev x0/\Tables x0/\Yln s x0 ev msg) ->(Links ev z/\Tables z/\Yln s z ev msg)).
{ intros x0 z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yp8 s x0 z ev msg Saved(YPR x0 z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxn _ _ _ _ _ _ _ _ _ _ _ _ x0 z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x0 z(refund_memory x0 z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyL x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(Yj9 s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }

set(I:=fun y=>Live ev rec a y/\spendable y ev<=spendable x ev/\
(forall o,YlT o ev rec x ->YlT o ev rec y)).

assert(Transfer:forall y z,Yy z=Yy y ->memaddrs z=memaddrs y ->be z=be y ->I y ->I z).
{ intros y z E Dom Byte(Ly&Y&V);split.
- exact(YkK s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y z Fr Gap Cls Before After E Dom Byte Ly).
- split;[|intros o View;exact(YHv o y z ev rec E(V o View))].
unfold spendable,Ybi,Yj;rewrite(f_equal fst E:memory z=memory y);exact Y. }
refine(YhAQ I _ _ _ YhAM _ _(proj1 M) (evm_free YeH) (fun _ A=>A)p Check x u err Visit Walk
(conj Seed(conj(N.le_refl _) (fun _ A=>A)))).
- intros y z E;exact(Transfer y z(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
- intros f Name site y args b ls rt z val Here At(Iy&Y&V)Enter Body.
unfold YhAM in Name;apply Bool.orb_true_iff in Name as[Name|Rd].
2:{ assert(Ar:Qbg.arithmetic_reader 5 f=true).
{ unfold YHp in Rd;apply Ymc in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h I f Ar Transfer M site args Here y b ls rt _ z At(conj Iy(conj Y V))Enter Body Logic.I). }
apply existsb_exists in Name as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
+pose proof Iy as(((_&Sx&_) &Px) &Bf&Ga).
assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
split.
*split.
-- exact(YgSM s bs tx msg fence first ev rec a Fr Gap Cls
(fun w=>Links ev w/\Tables w/\Yln s w ev msg)Move _ h site _ args M(or_introl eq_refl)Here y b ls rt _ z At(proj1 Iy)Enter Body Good).
-- exact(proj2(Yvs _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
*split.
2:{ intros o View;destruct(V o View)as((Bank&_) &Len).
split.
- split;[exact(Yj7 _ h o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(Yvs _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
- exact(proj2(Yfgl _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)). }
pose proof(Yh9j ev _ h M Fr y args b ls rt z val Enter
(reached_child _ _ _ _ _ _ At(YdJx _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
+destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At Iy Enter Body)as(Lz&Keep).
split;[exact Lz|].
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yq;[lia|].
destruct Fr as(_&Room&_);change(w2n ev+280<=2965299200)in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[unfold spendable,Ybi,Yj;rewrite !High by lia;exact Y|].
intros o View;destruct(V o View)as(((_&Obs) &_) &Len).
split;[|exact(YrQ y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact(proj1(proj2(proj1(proj1 Lz))))|]|exact(proj2 Lz)].
intros q W;rewrite Keep;[exact(Obs q W)|].
destruct W as([(i&Small& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.

- intros f Name site y args b ls rt z val Here At Iy Enter Body.
pose proof(YP _ _(proj1 M)_ _ At)as Cy.
destruct(classic(f=strlit "charge_gas"))as[->|Other].
+assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Fn Found)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Transfer y z(YbNC(set_locals ls(dec_clock y))z _ _ Cy Body)D B Iy).
+exfalso;exact(Yjw(b,set_locals ls(dec_clock y))Cy(YrU y f args b ls rt Cy Enter(YhAO f Name Other))_ _ Body val eq_refl).
Qed.
End Loss.
End QbsX.

Module QbsY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsB QbsC QbsD Qbs9 Qbs2 Q0S QQ6 QbsG QbsH QbsF QbsA QbsI QbXt QTC Qx2 Qar Qaw1 QT Qb3 Qff Qap Qbr QaF Qf5 QbM QaC Qk3 QaN QQ Qa5w Qab QJ Qac Qag Qk5 QN Qgn Qa53 QNd QRd Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Import QbsU QbsX QbsV Qbr9 QRT QjP Qe8 QyK QeF QaU QpW QqH QbU Qe2 QjE.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywe s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yuz s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu0 s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YhAS start kb h op ev rec t err:
let f0:=Yaz op in let body:=Yh f0 in let pre:=YdK body in
(op=244 \/op=250) ->Yl h=Yl s ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yad s ev ->Y8 s ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Yh9u s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->

Ydy s ev ->evaluate(pre,h)=(Some(Exception evm_tag err),t) ->Yra s t ev rec.
Proof.
intros f0 body pre Op H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Writers Len Run.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(E:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).

assert(Start:YlT s ev rec h).
{ apply(YHv s s h ev rec(f_equal(@Yy _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Final:forall z,YlT s ev rec z ->spendable z ev<=spendable h ev ->Yra s z ev rec).
{ intros z(((((Ez&Cz&Em&_) &_) &Obs) &_) &Al)Pay.
change(spendable z ev<=spendable(Yl h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))). }
assert(Cut:prefix_target Y3A[]pre=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YDo _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|(v&last&Init&Site&Body)].
- apply(Final t).
+assert(Check:Yj3 Ypt(effect_function Yh9n 5)(Yh9m f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(Yh9q _ h t s ev rec _ Check Mh Fr Gap Start Early eq_refl).
+exact(YhAL h t f0 ev _ Kind Mh Fr E Early eq_refl).
- destruct(YjO _ _ _ _ _ Init _ _ Body)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
pose proof(Yh9y s bs pl rows n bo arr tx log buf address msg fence first lo start kb h f0 ev rec v
Kind H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Init)as V.
destruct(YhAR s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec err v last _
Mh Fr Gap Stack Before After Writers Site Body(YhAN f0 Kind)V)as(_&J&Keep).
destruct(Yh9x _ _ _ _ _ Init)as(y&Eval&Same).
change(Yra s(Yl t)ev rec);rewrite Exit;apply(Final last).
+apply Keep;apply(YHv s y v ev rec(f_equal(@Yy _)(eq_sym Same))).
exact(Yh9r h y s ev rec f0 Kind Mh Fr Gap Start Eval).
+transitivity(spendable v ev);[exact J|].
change(spendable(Yl v)ev<=spendable h ev);rewrite<-Same.
exact(YhAL h y f0 ev _ Kind Mh Fr E Eval Logic.I).
Qed.
End Loss.
End QbsY.

Module QbsZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbr8 Q0S QQ6 Qbs1 QbsJ QbsF Qbcp QbsP Qx2 Qar QT QU QgA Qb3 Qan Qff Qap Qf5 QbM Qaj QaC Qk3 QQ Qa8 Qai QoU QJ Qac Qaa QN QG Qgn Qaz Qkl Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Tables:=(YjZ bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(Ye4 s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YhAT input ctxt s0 k sys lower h op t ret ev rec kb:
let f0:=Yaz op in let body:=Yh f0 in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yaj bs tx ->
(op=244 \/op=250) ->
Yl h=Yl s ->
evaluate(body,h)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yad s ev ->Y8 s ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Qb3.Yay s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YjM s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
Ydy s ev ->
(forall en mid gas,reached body h Ybn en ->Yl7 en ->
Ya en(strlit "gas")gas ->Yay en ev rec ->Yeb s en ev rec ->
Ydy en ev ->spendable en ev+w2n gas+2<=spendable s ev ->
evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Yl5 s mid ev rec) ->
Yl5 s t ev rec.
Proof.

intros f0 body D start main Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len Launched.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YNF s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(Ygde s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.

refine(YhAC start s h t op ev rec ret Op M(Yn _ _ _ _ _ _ Sys Hit)Fr Gap Run _ Launched).
intros x Path.
assert(W:Yh9u s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec).
{ refine(Yh9v s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec
Kind H Before After Arena Mx Fr Gap St Init Safe Pricing _).
intros site args y p ls rt v z.
exact(Yh9C input ctxt s0 k sys lower h f0 site args y p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Hit U P Time Sponge Order Gap). }
destruct(YhA1 s bs pl rows n bo arr tx log buf address msg fence first lo start kb h op ev rec x Op H Before After Buf Arena Mx Fr Gap St Layout Init Seed W Path)
as(_&Fee&View).
split;[exact(View Len)|lia].
Qed.
End Loss.
End QbsZ.

Module Qbsa.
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
Import Qzt QNk QY QT QU QaK Qak MessageFields QeY Qaw QiG QN QaZ.
Import QjK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.

Lemma YhAU {F} (s t:state 64 F)m parent gas bank ret:
Ya s(strlit "m")m ->Ya s(strlit "pm")parent ->Yaoo s gas bank ->

evaluate(Yadj,s)=(Some(panSem.Return ret),t) ->
ret=ValWord m/\ Yj t m 40=panSem.Word gas/\ Yj t m 48=panSem.Word bank.
Proof.
intros M P(Sc&G&B& (a&b&c&d&Quad) &tr&st&dis&Tr&St&Dis).
rewrite checked_message_program;intro E.
destruct(Yaoj Yaof _ _ _ _ _ M Sc Yaom E)as(v&Lv&Fv&T).
assert(Mv:Ya v(strlit "m")m)by(unfold Ya;rewrite Lv;exact M).
assert(Gv:Ya v(strlit "gas")gas)by(unfold Ya;rewrite Lv;exact G).
destruct(YcO _ _ _ _ _ _ T)as(w&Put&T1).
destruct(local_store_frame _ _ _ _ _ 40 Mv Gv Put)as(Lw&Gas&Fw).
assert(Mw:Ya w(strlit "m")m)by(unfold Ya;rewrite Lw;exact Mv).
assert(Bw:Ya w(strlit "reservoir")bank)by(unfold Ya;rewrite Lw,Lv;exact B).
destruct(YcO _ _ _ _ _ _ T1)as(x&Put1&T2).
destruct(local_store_frame _ _ _ _ _ 48 Mw Bw Put1)as(Lx&Bank&Fx).
assert(Mx:Ya x(strlit "m")m)by(unfold Ya;rewrite Lx;exact Mw).
assert(Qx:FLOOKUP(locals x)(strlit "value")=Some(quad a b c d))by(rewrite Lx,Lw,Lv;exact Quad).
destruct(YcO _ _ _ _ _ _ T2)as(y&Put2&T3).
pose proof(Yaon x y m a b c d Mx Qx Put2)as Fy.
destruct(Ybj _ _ _ _ Put2)as(Ly&_).
assert(My:Ya y(strlit "m")m)by(unfold Ya;rewrite Ly;exact Mx).
assert(LS:locals y=locals s)by congruence.
assert(Sy:scalar_inputs y)by(unfold scalar_inputs,Ya;rewrite LS;exact Sc).
destruct(Yaoj Yaog _ _ _ _ _ My Sy Yaol T3)as(z&Lz&Fz&T4).
assert(L:locals z=locals s)by congruence.
destruct(Yadp z t m parent tr st dis ret)as(actual&Read& -> &Depth&Ft);
try solve[unfold Ya;rewrite L;assumption];try exact T4.

split;[reflexivity|split].
- unfold Yj;rewrite Ft,Fz,Fy,Fx;[exact Gas|frame_offsets| | |].
all:intros off In;cbn in In;repeat destruct In as[<-|In];try contradiction;frame_offsets.
- unfold Yj;rewrite Ft,Fz,Fy;[exact Bank| | |].
all:intros off In;cbn in In;repeat destruct In as[<-|In];try contradiction;frame_offsets.
Qed.

Lemma YhAV {F}(s t:state 64 F)fp sp gas bank ret:
code s=Yi ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->Yaoo s gas bank ->

evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m/\ Yj t m 40=panSem.Word gas/\ Yj t m 48=panSem.Word bank.
Proof.
intros C Sp Fp Ordered Args E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
destruct(QiG.YQU _ _ _ Read)as([parent] & ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args&pc&ls&sh&val&u&z&V&L&New&Fields& ->).
injection V as<-;assert(Fn:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(Yh guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[code set_var set_locals]in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st)in New end.
destruct(Yaop alloc u fp sp val C Sp Fp Ordered New)as(m& -> &Low&Room&Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st)in Fields end.
assert(Ptrs:Ya entry(strlit "m")m/\ Ya entry(strlit "pm")parent)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as(M&P).

exists m;exact(YhAU entry z m parent gas bank ret M P(Yaoq s u parent m gas bank Args)Fields).
Qed.
End Qbsa.

Module Qbsb.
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
Import Qbsa Qup QkQ Qqa QY QT Qk4 QO1 QU QZ Q2R Qs3 QMT QaN QcI MessageFields Qaw Qq7 Qbn QoU Qj3 QJ Qac Qa7 QN Qkl Qbi QeJ QnE.
Import QPp Q2q.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.

Lemma YhAW {F}(s:state 64 F)vs ls rt gas:
Ya s(strlit "gas")gas ->
extra.OPT_MMAP(eval s)Yaow=Some vs ->
lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->
Ya(set_locals ls(dec_clock s))(strlit "gas")gas.
Proof.
intros Arg Args Look.
cbn[Yaow List.map local_arg extra.OPT_MMAP eval]in Args.
rewrite Arg in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.

Theorem YhAX {F}(s t:state 64 F)ev empty:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists v last,reached Ybn s Qs3.child_msg_site v/\
evaluate(Qs3.child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Yl t=Yl last/\YAS(strlit "gas"::YgNN)s v/\globals v=globals s/\
(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
apply YdEr;[reflexivity|].
intros key[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];repeat split;discriminate||reflexivity.
Qed.

Theorem YhAY {F}(s t:state 64 F)ev rec tail empty forwarded:
Ya s(strlit "gas")forwarded ->
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
child_arena s rec ->Yjf ev rec tail ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists site last m fp sp,reached Ybn s launch_tail site/\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Ya site(strlit "cm")m/\memaddrs s m/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m/\w2n m+176<=w2n sp/\globals site=globals s|+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 40=panSem.Word forwarded/\(exists bank,Yj site m 48=panSem.Word bank) /\
Yl t=Yl last/\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a/\ forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(Yl7 s ->Yiw site m) /\transfer_arguments s site m.
Proof.
intros Arg C Ev Empty Arena Geo Run.
destruct(YhAX s t ev empty C Ev Empty Run)as(v&last&Here&Bind&Outer&Slots&G&Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qs3.child_msg_site,Ybn in Bind,Here;rewrite Yaox in Bind,Here.
destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs&p&ls&rt&rv&endc&final&Args&Look&Body&Rest&BindingExit).
pose proof(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body)as Shape.
destruct(rv)as[[m]| |];try discriminate Shape.
pose proof(YSi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body)as Launch.
assert(Cv:code v=Yi)by(rewrite(Yll _ _ _ _ Here);exact C).

destruct(Av)as(fp&sp&Fp&Sp&Order&Below).
destruct Geo as((Floor&Fit&Al) &Gap&_);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(YJa(dec_clock v)vs p ls rt Fn)as(-> &gas&bank&Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(Yd58(set_locals ls(dec_clock v))endc ev fp sp gas bank(ValWord m)
Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia)Typed Body)as(m' & [= <-] &Valid&Low&High&A&B).
destruct(YP7(set_locals ls(dec_clock v))endc fp sp(ValWord m)Cv Sp Fp Order Body)as(m' & [= <-] &_&_&Globals).

assert(Gas:Ya v(strlit "gas")forwarded)by(unfold Ya;rewrite Slots by(now left);exact Arg).
pose proof(YhAW v vs ls rt forwarded Gas Args Fn)as Input.
pose proof(proj1(proj2 Typed))as Value.
unfold Ya in Input,Value;rewrite Input in Value;injection Value as<-.
destruct(YhAV(set_locals ls(dec_clock v))endc fp sp forwarded bank(ValWord m)
Cv Sp Fp Order Typed Body)as(m' & [= <-] &Debit&Bank).
destruct(YVK(set_locals ls(dec_clock v))endc fp sp forwarded bank(ValWord m)
Cv Sp Fp Order Typed Body)as(region&Above&End&Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(YbD _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite<-G;exact Sp|split;[rewrite<-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite<-G;exact Globals|]]].

split;[exact Debit|split;[exists bank;exact Bank|]].
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ split.
2:{ intros sender recipient Caller To;apply(YgNM v endc vs ls rt fp sp forwarded bank m Cv Args Fn Sp Fp Order Typed Body sender recipient);
unfold Ya;rewrite Slots by(unfold YgNN;cbn;auto);assumption. }
intro Q;change(Yiw endc m);eapply YdF1;[exact Cv|exact(YdF0 s v Q(fun k I=>Slots k(or_intror(or_intror(or_intror I)))))|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a[LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite Yq in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
End Qbsb.

Module Qbsc.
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
Import Qbsb QY Qgu QT Qk4 QU QgA Qb3 Qff QZ Qap QaF Qbn QoU Qj3 QJ Qac QadT Qa7 QN Qba Qgn Qkl Qav Qa6 QPp.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.

Local Opaque evaluate Yi.
Theorem YhAZ {F}(a s t:state 64 F)ev rec gas:
code s=Yi ->YH ev ->w2n rec+104<=w2n ev ->Y8 s ->
Yay s ev rec ->Yeb a s ev rec ->Ydy s ev ->
Ya s(strlit "gas")gas ->spendable s ev+w2n gas+2<=spendable a ev ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists en fin ret m fp bank,
reached Ybn s(Yh guestFn_start_child)en/\
evaluate(Yh guestFn_start_child,en)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin/\
Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 1) /\YiP en YfD/\
YF en ev/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m) /\
FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n rec/\
Yj en m 40=panSem.Word gas/\Yj en m 48=panSem.Word bank/\
(Yl7 s ->Yiw en m) /\
transfer_arguments s en m/\globals en=globals s|+ (strlit "scratch_ptr",ValWord m) /\
(forall a,w2n a<scratchStart ->memory en a=memory s a) /\

Yeb a en ev rec/\Ydy en ev/\spendable en ev+w2n gas+2<=spendable a ev.
Proof.
intros C Fr Gap(hp&fp&sp& (_&Fp&Sp) &_&_&Low&Ord&_)
((Ev&Cur& (empty&Em) &_) & (base&cap&top&_&_&Top&Bound&_) &_)Obs Len Arg Credit Run.
rewrite Sp in Top;injection Top as<-.
assert(Ar:child_arena s rec)by(exists fp,sp;auto).
assert(Geo:Yjf ev rec[])by(refine(conj Fr(conj Gap _));intros f I;contradiction).
destruct(YhAY s t ev rec[]empty gas Arg C Ev Em Ar Geo Run)
as(site&last&m&fp' &sp' &At&Launch&Cm&_&Sp' &Fp' &Fit&Room&G&Gas& (bank&Bank) &End&Keep&Quiet&Transfer).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Sp';injection Sp' as<-.
destruct(YdF5 _ _ _ _ _ _(eq_trans(Yll _ _ _ _ At)C)Cm At Launch)
as(en&fin&ret&Hit&Start&Exit&Same&Msg&Kind&Keys&_).
exists en,fin,ret,m,fp,bank.
pose proof(f_equal(@memory 64 F)Same:memory en=memory site)as W.
pose proof(f_equal(@globals 64 F)Same:globals en=globals site)as Gl.
assert(High:forall i,i=32 \/i=64 \/i=192 ->memory en(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i I;rewrite W;apply Keep;right;split.
- rewrite Yq by(destruct Fr as(_&R&_);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia);lia.
- intros off In Eq;apply Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in In;intuition lia. }
refine(conj Hit(conj Start(conj(eq_trans End Exit)(conj Msg(conj Kind(conj Keys _)))))).
unfold YF;rewrite Gl,G,!FLOOKUP_UPDATE.
refine(conj Ev(conj Cur(conj eq_refl(conj Fp(conj Low(conj Fit(conj(N.le_trans _ _ _ Room Bound)_))))))).
split;[unfold Yj;rewrite W;exact Gas|split;[unfold Yj;rewrite W;exact Bank|]].
split.
- intros Q;change(Yiw(Yl en)m);rewrite Same;exact(Quiet Q).
- split.
{ intros sender recipient A B;unfold Yj;rewrite W;exact(Transfer sender recipient A B). }
split;[reflexivity|].
split;[intros q Below;rewrite W;apply Keep;left;lia|].
split.
+intros q Link;rewrite W,Keep;[exact(Obs q Link)|].
right;destruct Link as([(i&Small& ->)|Hi] &_).
*split;[rewrite Yq by(pose proof(w2n_lt ev);lia);lia|].
intros off In Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&R&_);change(w2n ev+280<=2965299200)in R;
change(dimword 64)with 18446744073709551616 in*;cbn in In;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
*split;[lia|];intros off In Eq;subst q;cbn in In;rewrite Yq in Hi by(pose proof(w2n_lt(ev+n2w off)%w);intuition lia);intuition lia.
+split;[apply(YrQ s en ev Len);apply High;auto|].
unfold spendable,Ybi,Yj;rewrite !High by auto;exact Credit.
Qed.
End Qbsc.

Module Qbsd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbK Qiq QT Qah Qau Qax QQ4 Qce Qdo QaF Qaj QQ Qai Qcz QfM QJ Qag Qk5 QJ8 QN QG Qkl Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.


Definition YhAa(p:prog 64):=match p with
|Dec k _ _(Seq(If _ _ _)_) =>bool_decide(k=strlit "csnap")
|_=>false end.
Example child_observer:YhAa(Yh guestFn_start_child)=true.
Proof. reflexivity. Qed.
Example YhAb:forallb(YaG YhAa YlV)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example child_init:forallb(YaG YhAa Yje)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YhAc input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_start_child)en ->lower<=clock en ->Y8 en.
Proof.
intros D start U P R Time.
refine(YkR YhAa start en(Yh guestFn_start_child)lower YhAb child_init
_ _ _ _ _ _(Yae guestAst _ s0 D)U P child_observer R Time).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- intros;reflexivity.
- intros;reflexivity.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
Qed.
End Qbsd.

Module Qbse.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qbu QbX Qrg Qaf QaU QJ Qao Qa2 QN QT.

Open Scope N_scope.
Local Opaque evaluate.

Import Qvq.
Definition YBp {F}(s:state 64 F)(a:word 64):N:=
match memory s a with panSem.Word w=>w2n w end.
Lemma YhAd {F}(s t:state 64 F)a:
memory t a=memory s a ->YBp t a<=YBp s a.
Proof. intros E;unfold YBp;rewrite E;reflexivity. Qed.

Local Lemma word_store_cell {F}(s t:state 64 F)e v r a:
local_store_frame a(Store e v)s ->evaluate(Store e v,s)=(r,t) ->
memory t a=memory s a.
Proof.
intros Frame Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[dst]| | ]|]eqn:Dst;try solve[injection Run as<- <-;reflexivity].
destruct(eval s v)as[value|]eqn:Val;[|injection Run as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Store;injection Run as<- <-;[|reflexivity].
exact(YB3 _ _ _ _ _ _(Frame dst value Dst Val)Store).
Qed.

Local Lemma byte_store_cell {F}(s t:state 64 F)e v r a:
local_store_frame a(StoreByte e v)s ->evaluate(StoreByte e v,s)=(r,t) ->
memory t a=memory s a.
Proof.
intros Frame Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[dst]| | ]|]eqn:Dst;try solve[injection Run as<- <-;reflexivity].
destruct(eval s v)as[[[w]| | ]|];try solve[injection Run as<- <-;reflexivity].
pose proof(Frame dst Dst)as Apart.
unfold mem_store_byte in Run;destruct(memory s _)as[old];destruct(classical_dec _)in Run;
injection Run as<- <-;[|reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.

Definition YhAe {F} a p(s:state 64 F):Prop:=
forall r t,evaluate(p,s)=(r,t) ->resumable r ->YBp t a<=YBp s a.
Definition YhAf {F} a(s:state 64 F)body ls:Prop:=
forall r t,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->
Yaf r ->YBp t a<=YBp s a.

Theorem YhAg {F} a p(s:state 64 F):
Ypk p=true ->YeSf p=true ->local_store_frame a p s ->
(forall q u,lchild p s q u ->YhAe a q u) ->
(forall f args body ls rt,YN p f args ->QJ.entry_call s f args body ls rt ->
YhAf a s body ls) ->
YhAe a p s.
Proof.
intros Checked Handler Stores Lexical Invoke r t E Flow.
destruct p;try solve[apply YhAd;first[exact(f_equal(fun m=>m a)(Yae2 _ _ _ _ _ _ E))|
exact(f_equal(fun m=>m a)(Yawt _ _ _ _ _ _ _ E))|
exact(word_store_cell s t _ _ _ a Stores E)|exact(byte_store_cell s t _ _ _ a Stores E)|
discriminate Checked]|discriminate Checked].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>
destruct len;try discriminate Checked;apply bool_decide_spec in Checked;subst;
apply YhAd;exact(f_equal(fun m=>m a)(Yae3 _ _ _ _ _ _ _ E))end.
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat first[solve[injection E as<- <-;reflexivity]|
match type of E with context[match ?x with _=>_ end]=>destruct x in E end];
injection E as<- <-;destruct v;reflexivity].
- destruct(eval s e)as[val|]eqn:V;[|injection E as<- <-;reflexivity].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:Run;injection E as<- <-.
exact(Lexical _ _(l_dec _ _ _ _ _ _ V S)_ _ Run Flow).
- destruct(evaluate(p1,s))as[[o|]u]eqn:Left.
+injection E as<- <-;exact(Lexical _ _(l_seql _ _ _)_ _ Left Flow).
+refine(N.le_trans _ _ _(Lexical _ _(l_seqr _ _ _ _ Left)_ _ E Flow)_).
exact(Lexical _ _(l_seql _ _ _)_ _ Left Logic.I).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
pose proof(Lexical _ _(l_branch _ _ _ _ _ G))as Branch.
destruct(negb _);exact(Branch _ _ E Flow).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection E as<- <-;reflexivity].
apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock s))as[o u]eqn:Run.
pose proof(Lexical _ _(l_wbody _ _ _ _ G Nz C)_ _ Run)as Body.
destruct o as[[]|];try solve[injection E as<- <-;exact(Body Flow)|
injection E as<- <-;exact(Body Logic.I)].
all:refine(N.le_trans _ _ _(Lexical _ _(l_wnext _ _ _ _ _ _ G Nz C Run ltac:(auto))_ _ E Flow)_);
exact(Body Logic.I).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock s=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s m l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[out|]u]eqn:Run;[|injection E as<- <-;contradiction].
pose proof(Invoke _ _ _ _ _(conj eq_refl eq_refl)Entry _ _ Run)as Body.
destruct out as[| | | |ret|tag payload|event];
try solve[injection E as<- <-;contradiction].
+destruct(negb _)in E;[injection E as<- <-;contradiction|].
destruct o as[[[[kind key]|]caught]|];try solve[injection E as<- <-;exact(Body Logic.I)].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;
[destruct kind;exact(Body Logic.I)|contradiction].
+destruct o as[[dst[[label[key handler]]|]]|];try solve[injection E as<- <-;exact(Body Flow)].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|
injection E as<- <-;exact(Body Flow)].
destruct(FLOOKUP(eshapes s)tag)as[shape|]eqn:Sh;[|injection E as<- <-;contradiction].
destruct(_&&_)%bool eqn:OK in E;[|injection E as<- <-;contradiction].
cbn[YeSf]in Handler;apply bool_decide_spec in Handler.
apply andb_true_iff in OK as[T V];apply bool_decide_spec in T.
exact(N.le_trans _ _ _(Lexical _ _(l_handler _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Run Sh T V)_ _ E Flow)
(Body Handler)).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock s=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s m0 l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[out|]u]eqn:Run;[|injection E as<- <-;contradiction].
pose proof(Invoke _ _ _ _ _(conj eq_refl eq_refl)Entry _ _ Run)as Body.
destruct out as[| | | |ret|tag payload|event];
try solve[injection E as<- <-;contradiction|injection E as<- <-;exact(Body Flow)].
destruct(_&&_)%bool eqn:OK in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in OK as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
exact(N.le_trans _ _ _(Lexical _ _(l_cont _ _ _ _ _ _ _ _ _ _ _ Entry Run S T)_ _ Tail Flow)(Body Logic.I)).
Qed.
End Qbse.

Module Qbsf.
Import Base Classical.
Import words.
Import string.
Import list.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qvq QiA Qbu QbX Qos Qci QdZ QmZ QN QT Qax Qa2 QJ Qaf Qao.

Open Scope N_scope.
Local Opaque evaluate.

Import Qbse.
Section ActivationFrame.
Context {F:Type}(summary:funname->bool)(root:prog 64)(start:state 64 F)(a:word 64).
Hypothesis code_fixed:code start=Yi.
Hypothesis checked:Ypk root=true.
Hypothesis handlers:forall p s,reached root start p s ->YeSf p=true.
Hypothesis stores:forall b en p s,act summary root start b en p s ->local_store_frame a p s.
Hypothesis calls:forall b en p s f args body ls rt,
act summary root start b en p s ->YN p f args ->summary f=true ->
QJ.entry_call s f args body ls rt ->YhAf a s body ls.

Local Lemma YhAh(x:prog 64*state 64 F):
forall b en,act summary root start b en(fst x)(snd x) ->YhAe a(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
cbn[fst snd];intros b en At.
pose proof(YjR summary _ _ _ _ _ _ At)as Visit.
refine(YhAg a p s(Y1G _ _ _ _ code_fixed checked Visit)
(handlers p s Visit)(stores b en p s At)_ _).
- intros q t Step.
exact(IH(q,t)(YL9 _ _ _ _(Yvb _ _ _ _ Step))
b en(act_step summary _ _ _ _ _ _ _ _ At Step)).
- intros f args body ls rt Here Entry.
destruct(summary f)eqn:Kind;[exact(calls b en p s f args body ls rt At Here Kind Entry)|].
set(entry:=set_locals ls(dec_clock s)).
assert(Callee:act summary root start body entry body entry).
{ exact(act1 summary root start b en p s f args body ls rt body entry
At Here Kind Entry(lr0 _ _)). }
pose proof(call_child p s f args body ls rt Here Entry)as Step.
pose proof(IH(body,entry)(YL9 _ _ _ _ Step)body entry Callee)as Post.
intros r t Run Flow;apply(Post r t Run).
destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.

Theorem YhAi:YhAe a root start.
Proof. exact(YhAh(root,start)root start(act0 _ _ _ _ _(lr0 _ _))). Qed.
End ActivationFrame.
End Qbsf.

Module Qbsg.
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
Import QZ Qoa QcH QFV Qos Qce Qah Qap Qnf Qdv QJ Qaf QN QT QiA QvN Qa2 QbX QoO Qox Qvq Qbu Qao.

Open Scope N_scope.

 
Fixpoint ev_stores_avoid_handles_gas(se:senv)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>ev_stores_avoid_handles_gas se a&&ev_stores_avoid_handles_gas se b
|While _ b=>ev_stores_avoid_handles_gas se b
|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_handles_gas((key,sh)::se)b
|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_handles_gas(srem key se)b
|Store dst value=>match Yjn dst with
|None=>true
|Some offset=>match vsize se value with
|Some count=>(w2n offset+8*count<=?64) ||
((72<=?w2n offset) && (w2n offset+8*count<=?192)) ||
((200<=?w2n offset) && (w2n offset+8*count<=?280))
|None=>false
end
end
|_=>true
end.

Local Lemma YhAj {F} p(s:state 64 F)q u se:
ev_stores_avoid_handles_gas se p=true ->sok se s ->lchild p s q u ->
exists se',ev_stores_avoid_handles_gas se' q=true/\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_handles_gas]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YEp _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YEW(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YEW(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(Y8m se s _ key Shape);intros x Apart.
rewrite Ygt by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YEp se(set_locals(locals s)u)key sh val Shape H1).
Qed.

Local Lemma YhAk {F} root(start s:state 64 F)se p:
ev_stores_avoid_handles_gas se root=true ->sok se start ->lreach root start p s ->
exists se',ev_stores_avoid_handles_gas se' p=true/\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(YhAj a u b t se' Ok Exact Edge).
Qed.

Theorem YhAl {F} root(start s:state 64 F)se dst value offset v:
ev_stores_avoid_handles_gas se root=true ->sok se start ->
lreach root start(Store dst value)s ->
Yjn dst=Some offset ->eval s value=Some v ->
w2n offset+8*LENGTH(flatten v)<=64 \/
(72<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=192) \/
(200<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(YhAk root start s se _ Check Shape At)as(se' &Test&Exact).
cbn[ev_stores_avoid_handles_gas]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(Ydj3 se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test;tauto.
Qed.
Local Example precompile_handle_table_gas:
forallb(fun item=>negb(YZI(fst item)) ||bool_decide(fst item=strlit "charge_gas") ||
ev_stores_avoid_handles_gas(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.
Local Strategy opaque[YZI].
Local Lemma YhAm {F}(s:state 64 F)f args body ls rt:
code s=Yi ->YZI f=true ->f<>strlit "charge_gas" ->
QJ.entry_call s f args body ls rt ->ev_stores_avoid_handles_gas(params f)body=true.
Proof.
intros Code Reach Other(vs&Args&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table_gas _
(QoO.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked;destruct(bool_decide(f=strlit "charge_gas"))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
unfold params;rewrite D;exact Checked.
Qed.

Import QCc Q5Q.

Theorem YhAn {F}
summary(caller u:state 64 F)f args body ls rt e value offset dst v ev off b en:
code caller=Yi ->YoO f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
summary(strlit "charge_gas")=true ->
act summary body(set_locals ls(dec_clock caller))b en(Store e value)u ->
YH ev ->(off=64 \/off=192) ->
Yjn e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words(ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Charge Act Record Outside Offset Address Value.
pose proof(YjR _ _ _ _ _ _ _ Act)as Visit.
pose proof(YB8 caller f args body ls rt ev Code Name Entry Active _ _ Visit)as At.
rewrite(YdAg u e offset ev dst Offset At Address).
assert(Safe:w2n offset+8*LENGTH(flatten v)<=64 \/
(72<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=192) \/
(200<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280)).
{ inversion Act as[? ? Within|b0 e0 p s g actual pc als art q z Path Here Non Call Within];subst.
- assert(Diff:f<>strlit "charge_gas")by(intros ->;vm_compute in Name;discriminate).
exact(YhAl b(set_locals ls(dec_clock caller))u(params f)e value offset v
(YhAm caller f args b ls rt Code(YeSl f Name)Diff Entry)
(entry_sok caller f args b ls rt Code Entry)Within Offset Value).
- pose proof(YjR _ _ _ _ _ _ _ Path)as Site.
assert(Cs:code s=Yi)by exact(YP body(set_locals ls(dec_clock caller))Code p s Site).
pose proof(YeSm caller f args body ls rt Code Name Entry p s g actual Site Here)as Reach.
exact(YhAl b(set_locals als(dec_clock s))u(params g)e value offset v
(YhAm s g actual b als art Cs Reach ltac:(congruence)Call)
(entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof(proj1(proj2 Record))as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply YdJI;rewrite !Yq by
(change(dimword 64)with 18446744073709551616;lia).
- change(dimword 64)with 18446744073709551616;lia.
- lia.
Qed.
End Qbsg.

Module Qbsh.
Import lemmas.
Import QU QaU Qbn Qam Qc0.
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
Import QRb QFV Qos Qce Qah Qap Qnf Qdv QJ Qaf QN QT QiA QvN Qa2 QbX QoO Qox Qvq Qbu Qao.

Open Scope N_scope.

Import QayA QCc QZ Qbse Qbsf Qbsg.
Theorem YhAo {F}
summary(caller:state 64 F)f args body ls rt ev off:
code caller=Yi ->YoO f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->(off=64 \/off=192) ->summary(strlit "charge_gas")=true ->
let a:=(ev+n2w off)%w in scratchStart<=w2n a ->
let en:=set_locals ls(dec_clock caller)in
(forall b entry dst value s ptr v,act summary body en b entry(Store dst value)s ->
Yjn dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->
w2n ptr+8*LENGTH(flatten v)<=scratchStart) ->
(forall b entry dst value s ptr,act summary body en b entry(StoreByte dst value)s ->
eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) ->
(forall b entry site s g actual pc ls0 sh0,
act summary body en b entry site s ->YN site g actual ->summary g=true ->
QJ.entry_call s g actual pc ls0 sh0 ->YhAf a s pc ls0) ->
YhAf a caller body ls.
Proof.
intros Code Name Entry Active Record Outside Charge a Above en Raw Bytes Called r t Run Flow.
refine(YhAi summary body en a Code
(checked_callee _ _ _ _ _ _ Code Entry)
(YeSn caller f args body ls rt Code Name Entry)
_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+intros dst v Address Value.
destruct(Yjn e)as[offset|]eqn:Place.
*exact(YhAn summary caller s f args body ls rt e e0 offset dst v ev off b entry
Code Name Entry Active Charge At Record Outside Place Address Value).
*apply YXF.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.


Import QDt QVz Qak QY QQ QVd QjK.
Local Opaque evaluate Yi.
Lemma YhAp {F}(s:state 64 F)args p ls rt ev off:
mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
QJ.entry_call s(strlit "charge_gas")args p ls rt ->
(off=64 \/off=192) ->YhAf(ev+n2w off)%w s p ls.
Proof.
intros M Fr E Entry[->| ->]r t Run Flow.
2:{ apply YhAd;refine(YeT0 s t args p ls rt r ev(proj1 M)E Entry Run Flow _ _ _).
all:intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;apply(f_equal w2n)in Eq;vm_compute in Eq;discriminate. }
destruct r as[[| | | |ret|tag payload|event]|];cbn[Yaf]in Flow;try contradiction.
2:{ destruct Entry as(vs&Args&Lookup&Tick).
assert(Decl:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Decl Lookup)as ->.
apply YhAd;exact(f_equal(fun x=>fst x(ev+n2w 64)%w)
(YbNC(set_locals ls(dec_clock s))t tag payload(proj1 M)Run)). }
destruct Entry as(vs&Args&Look&Tick);pose proof(proj1 M)as C.
assert(D:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite C in Look;unfold lookup_code in Look;rewrite D in Look.
lazymatch type of Look with context[if ?b then _ else _]=>destruct b eqn:Shape in Look end;[|discriminate Look].
apply Bool.andb_true_iff in Shape as[_ Shape];apply bool_decide_spec in Shape.
inversion Shape as[|nm arg ns rest Ty Rest];subst;inversion Rest;subst.
destruct arg as[[amount]| |];try discriminate Ty;injection Look as<- <- <-.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(A:Ya entry(strlit "amount")amount)by(change(FLOOKUP(FEMPTY|+ (strlit "amount",ValWord amount)) (strlit "amount")=Some(ValWord amount));rewrite FLOOKUP_UPDATE;reflexivity).

destruct(Yj entry ev 64)as[before]eqn:R.
assert(Access:memaddrs entry(ev+n2w 64)%w)by(apply(Ycf _ _ _ M Fr);[lia|reflexivity]).
destruct(Y2w entry t ev before amount ret E A(YeI _ ev _ _ E Access R)Run)as(after&Out&Debit).
change(memory s(ev+n2w 64)%w=panSem.Word before)in R.
unfold YBp;rewrite Out,R;lia.
Qed.
End Qbsh.

Module Qbsi.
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
Import QRb QFV Qos Qce Qah Qap Qnf Qdv QJ Qaf QN QT QiA QvN Qa2 QbX QoO Qox Qvq Qbu Qao.

Open Scope N_scope.

Import QayA QCc QZ Qbse Qbsh QQ Qab QaU.
Definition YhAq(ev a:word 64):Prop:=exists off,(off=64 \/off=192) /\ a=(ev+n2w off)%w.
Lemma YhAr {F} a(s:state 64 F)body ls:
Yn6 a s body ls ->YhAf a s body ls.
Proof. intros H r t E Flow;apply YhAd;exact(H r t E Flow). Qed.
Import Qvq QDt Qxu QayB Qm6 QdW Qe8 Qd9 Qap Qbu QbX QmZ SiteEm QJ QN QT.

Import QGI.
Local Example buffer_read_quiet:YeH(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem YhAs {F}(s:state 64 F)f args body ls rt ev a rs:
code s=Yi ->Yyu f=true ->
QJ.entry_call s f args body ls rt ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YhAq ev a ->
wreq1 f args=Some rs ->
(forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->
mapped s ->YhAf a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits Map.

destruct Outside as(off&Handle& ->).
set(a:=(ev+n2w off)%w)in*.
destruct(decide(f=strlit "charge_gas"))as[->|Other].
{ exact(YhAp s args body ls rt ev off Map Record Active Entry Handle). }
apply YhAr.
unfold Yyu in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(YeSz s t f args body ls rt r Code Heap Entry Run a).
- apply(YFi s f args body ls rt a Code Entry).
exact(YeT9 s f args body ls rt scratchStart rs
(Yri _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply Yri in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+apply(YFi s _ args body ls rt a Code Entry).
exact(YdkE s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+apply(YFi s _ args body ls rt a Code Entry).
exact(YdkF s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+intros r t Run Flow.
destruct(YcF s t(strlit "buffer_read")args body ls rt r Code
buffer_read_quiet Entry Run Flow)as(ret& ->).
exact(proj2(YdkH s t args body ls rt ret scratchStart rs
Code Entry Need Fits scratch_narrow Run)a Above).
+contradiction.
Qed.
End Qbsi.

Module Qbsj.
Import QLR.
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
Import QgC QvP QYD Qxu QiA QBe QH4 Qos QqO QCc QGI QHn Qvq Qap QG QJ Qao Qaf QN QT QQ.

Import Qbsi Qbsh Qbse Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import QbAz QbBD.
Local Example batch1_call_check_lh:
forallb(fun r=>YRs isW1
(QgC.bodyof r)(rootS r)Yyu)closed=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch4_call_check_lh:
YRs isW3
(QgC.bodyof b2R)b2S Yyu=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch1_portable_lh r:In r closed ->YoO r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.

Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[b2S rootS].

Theorem YhAt input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed ->YN site r args ->
QJ.entry_call caller r args(QgC.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YhAq ev a ->
YhAf a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTa input ctxt initial k site caller r args
(QgC.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map&_&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
pose proof Outside as(off&Which&Eq);subst a;set(a:=(ev+n2w off)%w)in*.
refine(YhAo isW1 caller r args _ ls rt ev off Code Name Entry Active
Record Which eq_refl Above _ _ _).
- exact(Y8O isW1 wreq1 spT _[]scratchStart(QgC.bodyof r)en[] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(YdzI r Batch)
(okG0 r scratchStart en)(okH0 _ _)(sok0 _)(YdzH r Batch)).
- exact(YdzJ r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YSC isW1(QgC.bodyof r)en
(rootS r)Yyu b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)batch1_call_check_lh r Batch)At Called Summary)as Standard.
pose proof(YB8 caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YdzK r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap
b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(YhAs s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits(path_mapped _ _ _ _ Map AtSite)).
Qed.

Theorem YhAu input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YN site b2R args ->
QJ.entry_call caller b2R args(QgC.bodyof b2R)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YhAq ev a ->
YhAf a caller(QgC.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:YoO b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(YTa input ctxt initial k site caller b2R args
(QgC.bodyof b2R)ls rt Decls Visit Name Here Entry)
as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
pose proof Outside as(off&Which&Eq);subst a;set(a:=(ev+n2w off)%w)in*.
refine(YhAo isW3 caller b2R args _ ls rt ev off Code Name Entry
Active Record Which eq_refl Above _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(QgC.bodyof b2R)en
[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(proj1 b2_ok)
(b4_HG scratchStart en(proj1 Map)Room)(okH4 _ _)(sok4 _)YfGC).
- exact(YfGD scratchStart en(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YSC isW3(QgC.bodyof b2R)en
b2S Yyu b be p s f actual(proj1 Map)
batch4_call_check_lh At Called Summary)as Standard.
pose proof(YB8 caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YfGE scratchStart en(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YhAs s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits(path_mapped _ _ _ _ Map AtSite)).
Qed.
End Qbsj.

Module Qbsk.
Import QLR.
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
Import QvP QgC Qxu QiA QH4 Qos QqO ShaEffect RmdEffect QzL QzV QIo Qe8 QdW QCc QFV QGI QHn Qvq Qap Qnf QG QJ Qao Qaf QN QT QQ Qae Qad QmZ SiteEm.

Import Qbsi Qbsh Qbse Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import QbAy QbBD QbBE QbBF.
Local Definition omitted3_lh:=map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked_lh:
forallb(fun f=>Yyu f||memb f omitted3_lh)g1W=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch3_omits_lh:
forallb(fun r=>forallb(fun f=>YeTF isW3
(QgC.bodyof r)(rootS3 r)f(fun _=>false))omitted3_lh)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS3].
Local Opaque Yi.

Local Lemma batch3_helper_cases_lh f:isW3 f=true ->
Yyu f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3_lh.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply Yri in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked_lh f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply Yri;exact Other.
- apply Yri in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable_lh r:In r closed3 ->YoO r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem YhAv input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed3 ->YN site r args ->
QJ.entry_call caller r args(QgC.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YhAq ev a ->
YhAf a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTa input ctxt initial k site caller r args
(QgC.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map&Room&Sha&Rmd&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
pose proof Outside as(off&Which&Eq);subst a;set(a:=(ev+n2w off)%w)in*.
refine(YhAo isW3 caller r args _ ls rt ev off Code Name Entry Active
Record Which eq_refl Above _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(Y8O isW3 wreq3 spT3 _ statT scratchStart(QgC.bodyof r)en[] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(c3_chk r Batch)
(c3_HG r scratchStart en Batch(proj1 Map)Room)(okH3 _ _)(sok3 _)
(YeSH r Batch)b be de dv s dst v At Raw Address Value).
- exact(YeSJ r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
destruct(batch3_helper_cases_lh f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+pose proof(YB8 caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YeSK r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YhAs s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits(path_mapped _ _ _ _ Map AtSite)).
+subst f;apply YhAr;intros o t Run Flow.
destruct(YcF s t(strlit "sha256")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(proj2(YeTm r scratchStart en Batch(proj1 Map)scratch_word_lh
(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+subst f;apply YhAr;intros o t Run Flow.
destruct(YcF s t(strlit "ripemd160")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(YeTn r scratchStart en Batch(proj1 Map)scratch_word_lh
(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits_lh r Batch)as Check.
exact(Bool.diff_false_true(YeTH isW3(QgC.bodyof r)en
(rootS3 r)f(fun _=>false)b be p s actual(proj1 Map)
(proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End Qbsk.

Module Qbsl.
Import QLR.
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
Import QzC QgC Qxu QiA QH4 Qos QqO QCc QGI QHn Qvq Qap QbB0 QvN Qci Qax Qaa Qe8 QdW QG QJ Qao Qaf QN QT QQ QaO Qnf QbX QmZ SiteEm.

Import Qbsi Qbsh Qbse Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import QbB1 QbBD QbBE.
Local Definition division_callers_lh f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store_lh(p:prog 64):bool:=match p with StoreByte _ _=>true|Store e _=>match Yjn e with Some _=>true|_=>false end|_=>false end.
Local Example division_without_bytes_lh:
forallb(YaG byte_store_lh division_callers_lh)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition signature_helper_lh f:=Yyu f||
bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked_lh:
forallb(fun r=>YRs isW1(QgC.bodyof r)(rootS r)
signature_helper_lh)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch2_portable_lh r:In r closed2 ->YoO r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[rootS].
Local Opaque Yi.

Theorem YhAw input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed2 ->YN site r args ->
QJ.entry_call caller r args(QgC.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YhAq ev a ->
YhAf a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTa input ctxt initial k site caller r args
(QgC.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
pose proof Outside as(off&Which&Eq);subst a;set(a:=(ev+n2w off)%w)in*.
refine(YhAo isW1 caller r args _ ls rt ev off Code Name Entry Active
Record Which eq_refl Above _ _ _).
- exact(Y8O isW1 wreq1 spT _ statT scratchStart(QgC.bodyof r)en[] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(c2_chk r Batch)
(c2_HG r scratchStart en Batch(proj1 Map)Room)(okH2 _ _)(sok2 _)(Ydzg r Batch)).
- exact(Ydzi r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YSC isW1(QgC.bodyof r)en(rootS r)
signature_helper_lh b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)signature_helpers_checked_lh r Batch)At Called Summary)as Checked.
unfold signature_helper_lh in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+pose proof(YB8 caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(Ydzj r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(YhAs s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits(path_mapped _ _ _ _ Map AtSite)).
+apply bool_decide_spec in Div;subst f.
apply YhAr;apply(YFi s _ actual bd als art a Cs Enter).
split.
*intros de dv u dst v AtWrite Address Value.
destruct(Yjn de)as[offset|]eqn:Place.
-- assert(Safe:excludes_site byte_store_lh division_callers_lh bd=true).
{ exact(Yeq _ _ division_without_bytes_lh _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaT _ _ division_without_bytes_lh bd(set_locals als(dec_clock s))
_ _ Cs Safe AtWrite)as Impossible.
cbn[byte_store_lh]in Impossible;rewrite Place in Impossible;discriminate.
-- apply YXF.
pose proof(Ye03 r scratchStart en Batch(proj1 Map)scratch_word_lh
(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter
AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
*intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store_lh division_callers_lh bd=true).
{ exact(Yeq _ _ division_without_bytes_lh _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaT _ _ division_without_bytes_lh bd(set_locals als(dec_clock s))
_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+apply bool_decide_spec in Hash;subst f;apply YhAr;intros o t Run Flow.
destruct(YcF s t(strlit "keccak256")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
assert(Own:holds(YiB a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(YiB a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(YfGN input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run
(YiB a(memory s a))Fits Own).
Qed.
End Qbsl.

Module Qbsm.
Import QLR.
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
Import Q79 QgC QvP Qxu QiA QDH QbB5 Qos QCc QFV QGI QHn Qm6 Qvq Qap QG QJ Qao Qaf QN QT Qaa QQ QmZ SiteEm.

Import Qbsi Qbsh Qbse Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import Q96 QbBD QbBE QbBF QbBG.
Local Definition pairing_helper_lh f:=Yyu f||
bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked_lh:
forallb(fun r=>YRs isWB
(QgC.bodyof r)nSB pairing_helper_lh)closed5=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch5_portable_lh r:In r closed5 ->YoO r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[nSB].
Local Opaque Yi.

Local Lemma entered_equivalent_operands_lh {F}(s:state 64 F)f args body ls rt rewrite_arg:
QJ.entry_call s f args body ls rt ->
(forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->
QJ.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs&Args&Lookup&Tick)Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in*.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as<-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.

Import QbBH.
Theorem YhAx input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed5 ->YN site r args ->
QJ.entry_call caller r args(QgC.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YhAq ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall p s actual body als art,reached(QgC.bodyof r)en p s ->
YN p(strlit "fq12_inv")actual ->YfI9 s actual body als art a) ->
YhAf a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable_lh r Batch)as Name.
assert(Mark:YLI site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YfH1 input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry)as(Map&Heap&Statics).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Room:forall p s,reached(QgC.bodyof r)en p s ->okG scratchStart statB s)
by(intros p s At;exact(proj2(Statics p s At))).
pose proof Outside as(off&Which&Eq);subst a;set(a:=(ev+n2w off)%w)in*.
refine(YhAo isWB caller r args _ ls rt ev off Code Name Entry Active
Record Which eq_refl Above _ _ _).
- exact(actA_store isWB wreqB nalts(fun g=>memb g nSB)statB scratchStart
(QgC.bodyof r)en[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap
(YfGF r Batch)Room(okH5 _ _)(sok5 _)(YfGG)).
- exact(YfGH r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isWB _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YSC isWB(QgC.bodyof r)en nSB
pairing_helper_lh b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)pairing_helpers_checked_lh r Batch)At Called Summary)as Checked.
unfold pairing_helper_lh in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+pose proof(YB8 caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YfGI r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->
bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary(strlit "bn254_init")ltac:(cbn[map In];auto)),
(Ordinary(strlit "fq12_inv")ltac:(cbn[map In];auto)),
(Ordinary(strlit "sha256")ltac:(cbn[map In];auto)),
(Ordinary(strlit "ripemd160")ltac:(cbn[map In];auto))in Need.
exact(YhAs s f _ bd als art ev a rs Cs Standard
(entered_equivalent_operands_lh s _ _ _ _ _ _ Enter Same)Current
Record Above Outside Need Fits(path_mapped _ _ _ _ Map AtSite)).
+apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply Yn;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
apply YhAr;intros flow out Run _.
exact(f_equal(fun m=>m a)(YfH2 input ctxt initial k site caller p s
actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+apply bool_decide_spec in Invert;subst f.
destruct(YfGI r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s(strlit "fq12_inv")actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as<-.
apply YhAr;refine(Inverse p s[dst;src]bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP Yi(strlit "fq12_inv")=
Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(Ydh s(strlit "fq12_inv")[dst;src]bd als art
_ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)
as(addr&_&Address&_).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End Qbsm.

Module Qbsn.
Import QLR.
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
Import QA8 QFd QgC QvP QiA QEc LinRel QCc QFV QGI QHn Qm6 Qvq Qap QDt QdW Qe8 QqB QH4 Qwz QAO QJ Qao Qaf QN QT QG QQ QmZ SiteEm Qos QU QqO.

Import Qbsi Qbsh Qbse Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import QxC QbBD QbBE QbBF QbBG QbBH.
Local Definition modular_helpers_lh f:=YeSw f||
memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked_lh:
YRs isWR(QgC.bodyof mR)rS modular_helpers_lh=true.
Proof. vm_compute;reflexivity. Qed.

Local Example modular_portable_lh:YoO mR=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_word_lh:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Example memcpy_decl_lh:
FLOOKUP Yi(strlit "memcpy")=
Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl_lh:
FLOOKUP Yi(strlit "memzero")=
Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl_lh:
FLOOKUP Yi(strlit "buffer_read")=
Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet_lh:YeH(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl_lh:
FLOOKUP Yi(strlit "bn_divmnu")=
Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],
(Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[rS].
Local Opaque Yi.

Local Lemma evaluated_nth_lh {A B}(f:A->option B)xs ys i x y:
extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as<-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as<-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.

Local Lemma relative_argument_room_lh {F}(s:state 64 F)args vs i j dx ex dst len:
extra.OPT_MMAP(eval s)args=Some vs ->
nth_error args i=Some dx ->nth_error args j=Some ex ->
eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->
YSa scratchStart(i,(0%Z,[(j,1%Z)]))vs ->
w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(evaluated_nth_lh _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(evaluated_nth_lh _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv&PV&Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YeSa vs j 1%Z[]len AtL),YeSZ in PV.
cbn[option_map]in PV;injection PV as<-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.

Local Lemma mapped_argument_length_lh {A B}(f:A->option B)xs ys:
extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as<-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as<-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.

Local Lemma entered_values_length_lh {F}(s:state 64 F)f params(vs:list(panSem.v 64))body ls rt rt0:
code s=Yi ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->
(exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->
length vs=length params.
Proof.
intros Code Lookup(program&Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_&Shape);apply bool_decide_spec in Shape.
symmetry;exact(YOK _ _ Shape).
Qed.

Local Lemma entered_arguments_length_lh {F}(s:state 64 F)f args body ls rt params rt0:
code s=Yi ->QJ.entry_call s f args body ls rt ->
(exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->
length args=length params.
Proof.
intros Code(vs&Args&Lookup&Tick)Decl.
rewrite(mapped_argument_length_lh _ _ _ Args).
exact(entered_values_length_lh s f params vs body ls rt rt0 Code Lookup Decl).
Qed.

Local Lemma modular_copy_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "memcpy")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YSa scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->
scratchStart<=w2n a ->Yn6 a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl_lh))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(Ydh s(strlit "memcpy")[dst;src;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl_lh eq_refl eq_refl)
as(base& -> &EvalD&Base).
destruct(Ydh s(strlit "memcpy")[dst;src;size]_ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl_lh eq_refl eq_refl)
as(len&_&EvalL&Count).
pose proof(relative_argument_room_lh s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YFi s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(YbeK(set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof scratch_word_lh;lia)ltac:(lia)).
Qed.

Local Lemma modular_zero_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "memzero")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YSa scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->
scratchStart<=w2n a ->Yn6 a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl_lh))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(Ydh s(strlit "memzero")[dst;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl_lh eq_refl eq_refl)
as(base& -> &EvalD&Base).
destruct(Ydh s(strlit "memzero")[dst;size]_ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter memzero_decl_lh eq_refl eq_refl)
as(len&_&EvalL&Length).
pose proof(relative_argument_room_lh s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YFi s _ _ _ ls rt a Code Enter).
refine(YcNt(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof scratch_word_lh;lia.
- lia.
Qed.

Local Lemma modular_buffer_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YSa scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->
scratchStart<=w2n a ->Yn6 a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl_lh))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];
cbn[length]in Count;try lia.
destruct(Ydh s(strlit "buffer_read")[buf;len;start;size;out]body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter buffer_decl_lh eq_refl eq_refl)
as(dst& -> &EvalD&Dst).
destruct(Ydh s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter buffer_decl_lh eq_refl eq_refl)
as(n&_&EvalL&Size).
destruct(Ydh s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl_lh eq_refl eq_refl)
as(total&_&_&Length).
destruct(Ydh s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter buffer_decl_lh eq_refl eq_refl)
as(off&_&_&Offset).
pose proof(relative_argument_room_lh s _ vs 4%nat 3%nat out size dst n
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(YcF s t(strlit "buffer_read")_ _ ls rt r
Code buffer_quiet_lh Enter Run Flow)as(ret& ->).
pose proof scratch_word_lh as Narrow.
destruct(YbVG(set_locals ls(dec_clock s))t dst n total off ret
Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_&Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.

Import QbBI.
Theorem YhAy input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YN site mR args ->
QJ.entry_call caller mR args(QgC.bodyof mR)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YhAq ev a ->
@YfIC HostMemory.HostMemory a ->
YhAf a caller(QgC.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTa input ctxt initial k site caller mR args _ ls rt
Decls Visit modular_portable_lh Here Entry)as(Map&Statics&_&_&Alloc).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word_lh;lia).
pose proof Outside as(off&Which&Eq);subst a;set(a:=(ev+n2w off)%w)in*.
refine(YhAo isWR caller mR args _ ls rt ev off Code modular_portable_lh Entry Active
Record Which eq_refl Above _ _ _).
- exact(actR_store isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR scratchStart
(QgC.bodyof mR)en[] [] ([],[])Code Hd(N.le_refl _)Alloc(proj1 b7_ok)
(b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(YeSW)
retsR_sound rrelR_sound).
- exact(YeSX scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ en Code _ _ AtSite)as Cs.
pose proof(YSC isWR(QgC.bodyof mR)en rS
modular_helpers_lh b be p s f actual Code modular_helpers_checked_lh At Called Summary)as Checked.
pose proof Enter as(vs&Operands&Lookup&Tick).
destruct(YeSY scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s f actual vs At Called Operands)as(Relative&Relations).
unfold modular_helpers_lh in Checked;apply orb_true_iff in Checked as[Heap|Other].
+apply YhAr;intros r out Run _;exact(YeSz s out f actual bd als art r Cs Heap Enter Run a).
+apply Yri in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
*pose proof(YB8 caller mR args _ ls rt ev Code modular_portable_lh Entry Active
_ _ AtSite)as Current.
exact(YhAs s(strlit "charge_gas")actual bd als art ev a[]Cs
eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)(path_mapped _ _ _ _ Map AtSite)).
*apply YhAr;exact(modular_buffer_frame_lh s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
*apply YhAr;exact(modular_copy_frame_lh s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
*apply YhAr;exact(modular_zero_frame_lh s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
*apply YhAr;apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(entered_values_length_lh s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl_lh))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];
cbn[length map]in Arity;try lia.
destruct(YeSb scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s actual q r u m v n un vn At Called Operands)
as(mw&nw& -> & -> &Order&Pos&Limit&Q&R&Un&Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End Qbsn.

Module Qbso.
Import Qns QLR.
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
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos Qce Qah Qap QG QJ Qao Qaf QN QT Qaa QiA Qci QaO QaU QmZ SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import QR2 QbBD QbBE QbBF QbBG QbBH QbBI Qbse Qbsi Qbsj Qbsk Qbsl Qbsm Qbsn.
Import QgI Qos QaO Qvq Qbw QAv Qbg QcD Qag QmZ SiteEm Qbq QaU QJ Qaf QN QT Qci Qao.

Local Opaque evaluate.

Local Example dispatch_routes_portable:
forallb(fun p=>forallb YoO(callees p))
(invariant_sites Ylh Yg8)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YhAz {F}(en t:state 64 F)r(a:word 64):
code en=Yi ->
(forall site s f args body ls rt,
In site(invariant_sites Ylh Yg8) ->
reached Yg8 en site s ->YN site f args ->
YoO f=true ->QJ.entry_call s f args body ls rt ->
YhAf a s body ls) ->
evaluate(Yg8,en)=(r,t) ->Yaf r ->
YBp t a<=YBp en a.
Proof.
intros Code Calls Run Flow.
set(P:=fun s:state 64 F=>YBp s a<=YBp en a).
assert(Same:forall s t,Yy t=Yy s ->P s ->P t).
{ intros s u Eq;pose proof(f_equal fst Eq)as Mem.
change(memory u=memory s)in Mem;unfold P,YBp;rewrite Mem;exact(fun OwnS=>OwnS). }
assert(Keep:YdW Yg8 en P Yg8).
{ refine(YbPq Yg8 en P Same Ylh YbPv
Yg8 complete_precompile_funding_plan _ _).
- intros p _ Pure s o u At Prior Eval _.
exact(Same s u(Ydk _(@Yg5 F)p Pure s u o
(YP _ _ Code _ _ At)Eval)Prior).
- intros site f args Member _ Here s body ls rt o u At Prior Entry Eval Out.
assert(Portable:YoO f=true).
{ pose proof(proj1(forallb_forall _ _)dispatch_routes_portable site Member)as Listed.
apply(proj1(forallb_forall _ _)Listed).
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
cbn[callees];left;reflexivity. }
refine(N.le_trans _ _ _ _ Prior).
exact(Calls site s f args body ls rt Member At Here Portable Entry o u Eval Out). }
exact(Keep en r t(reached_root _ _) (N.le_refl _)Run
ltac:(destruct r;[exact Flow|contradiction])).
Qed.
Local Definition dispatch_cases_lh:=closed++closed2++closed3++[b2R]++
closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked_lh:
forallb(fun f=>memb f dispatch_cases_lh)YeQh=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma portable_cases_lh f:YoO f=true ->
In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold YoO;rewrite existsb_exists;intros(g&In&Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(Yri _ _(proj1(forallb_forall _ _)portable_cases_checked_lh f In))as Cases.
unfold dispatch_cases_lh in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.

Local Example dispatch_keeps_ev_lh:YmA(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma declared_code_lh input ctxt initial k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
code(set_clock k initial)=Yi.
Proof. intro D;change(code initial=Yi);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque Yi.

Theorem YhB0 input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YN site(strlit "run_precompile")args ->
QJ.entry_call caller(strlit "run_precompile")args Yg8 ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YhAq ev a ->
let en:=set_locals ls(dec_clock caller)in

evaluate(Yg8,en)=(r,t) ->Yaf r ->
YBp t a<=YBp caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Run Flow.
pose proof(declared_code_lh input ctxt initial k Decls)as C0.
pose proof(YP _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)Yg8 en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(Yz8 _ _(proj1 active_writer_table)_ _ _ _ _ _ Code Entry dispatch_keeps_ev_lh)
as Preserve.
pose proof(YhAz en t r a Code)as Frame.
refine(Frame _ Run Flow).
intros p s f actual bd als art _ At Called Name Enter.
assert(Actual:reached QG.entry_call(set_clock k initial)p s).
{ exact(Yn _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yak _ _(proj1 active_writer_table)Yg8 en
p s Code Preserve At));exact Active. }
pose proof(YP Yg8 en Code p s At)as Cs.
pose proof(Qci.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases_lh f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(YhAt input ctxt initial k p s f actual als art ev a
Decls Actual B1 Called Enter Current Record Above Outside).
- exact(YhAw input ctxt initial k p s f actual als art ev a
Decls Actual B2 Called Enter Current Record Above Outside).
- exact(YhAv input ctxt initial k p s f actual als art ev a
Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(YhAu input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside).
- refine(YhAx input ctxt initial k p s f actual als art ev a
Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call(set_clock k initial)q u).
{ eapply Yn;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(YfHt input ctxt initial k q u inverse_args inv ils irt a Decls
InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(YhAy input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside(Y1m _ Above)).
Qed.
End Qbso.

Module Qbsp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbso Qbe3 QbfN QbfM Qbse QY QT Qah Qci Qjt QZ Qap QjU QaF Qaj QaU QQ QbT Qab Qai QgI QbAx QdG Q48 Qaf Qao QJ Qac QX7 Qaa QN QG Qba Qgn QkT.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Import lemmas.

Local Opaque evaluate Yi guestAst.
Theorem YhB1 input ctxt s0 k p z outcome child floor a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->
YF p child ->YH child ->YgM p child floor ->
scratchStart<=w2n floor ->w2n floor<w2n child ->scratchStart<=w2n a ->
(w2n a<=w2n floor \/w2n child<=w2n a) ->
evaluate(prologue,p) = (outcome,z) ->Yaf outcome ->lower<=clock z ->
(forall site x args b ls rt r y,reached prologue p site x ->
YN site(strlit "move_ether")args ->
QJ.entry_call x(strlit "move_ether")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x)) = (r,y) ->Yaf r ->lower<=clock y ->
forall w, (w=a \/w2n floor<w2n w) ->memory y w=memory x w) ->
(forall site x args b ls rt r y,reached prologue p site x ->
YN site(strlit "run_precompile")args ->
QJ.entry_call x(strlit "run_precompile")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x)) = (r,y) ->Yaf r ->lower<=clock y ->
YBp y a<=YBp x a) ->
YBp z a<=YBp p a.
Proof.
intros D start Root Active Record Fresh Low Before Scr High Run Flow Clock Move Precompile.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(AtEmitter:forall site x args,reached prologue p site x ->
YN site(strlit "emit_transfer_log")args ->YgM x child floor).
{ intros site x args At Call.
apply(Ytv p x child floor Record Fresh).
intros w Later.
refine(YWB input ctxt s0 k p x site w lower D Root _ _ At
(ex_intro _ args Call)).
- rewrite Run;exact Clock.
- intros. eapply Move;try eassumption;now right. }
apply(YfG7 p z(fun t=>YBp t a<=YBp p a)lower outcome(YP _ _ Code _ _ Root)Run Flow Clock).
- intros u t E Prior;unfold YBp;rewrite(f_equal fst E:memory t=memory u);exact Prior.
- reflexivity.
- intros site f args x b ls rt r y Writer Call At Entry Eval Good Time Prior.
refine(N.le_trans _ _ _ _ Prior).
destruct(Y3g f Writer)as[->|[->| ->]].
+apply YhAd;exact(Move site x args b ls rt r y At Call Entry Eval Good Time a(or_introl eq_refl)).
+exact(Precompile site x args b ls rt r y At Call Entry Eval Good Time).
+apply YhAd;exact(Yggt input ctxt s0 k p site x args b ls rt child floor a D Code Root
Active Record Low Scr High AtEmitter At Call Entry r y Eval Good).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhB2 input ctxt s0 k lower(s t:S)child cr msg out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
YD QG.entry_call(set_clock k s0)lower ->
YC QG.entry_call(set_clock k s0)lower ->
lower<=clock t ->
reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_start)s ->
YF s child ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj s child 112=panSem.Word msg ->Yyq s child cr msg ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return out),t) ->
forall en z r,reached(Yh guestFn_frame_start)s prologue en ->
Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yaf r ->
spendable z child<=spendable en child.
Proof.
intros D U Pairs Time R Ev Fr Lo Gap Ptr Q Run en z r Rp Frame Body Flow.
assert(M:mapped s).
{ refine(path_mapped _ _ _ _ _ R).
exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)). }
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(B:forall i,i=64 \/i=192 ->Ybi z child i<=Ybi en child i).
{ intros i Which.
set(a:=(child+n2w i)%w).
assert(Band:w2n child<=w2n a)by(unfold a;rewrite Yq by lia;lia).
pose proof(Ya6 _ _ _ _ _ _ _ _ Rp Run Body)as T.
assert(Site:=Yn _ _ _ _ _ _ R Rp).
assert(Ce:code en=Yi)by exact(YP _ _(proj1 M)_ _ Rp).
assert(Even:YF en child)by(change(YF(Yl en)child);now rewrite Frame).
assert(Floor:w2n(cr+n2w 103)%w=w2n cr+103)by(rewrite Yq by lia;reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(YhB1 input ctxt s0 k en z r child(cr+n2w 103)%w a lower D
Site Even Fr _ ltac:(lia)ltac:(lia)Above(or_intror Band)Body Flow ltac:(lia)_ _).
- change(YgM(Yl en)child(cr+n2w 103)%w);rewrite Frame;exact(proj2(proj2 Q)).
- intros site x args b ls rt o y At Call Entry Eval Good _ w Later.
exact(YZM input ctxt s0 k lower s en cr child msg D U Pairs R
ltac:(rewrite Run;exact Time)Ev Fr Ptr Lo Q Rp Frame w
ltac:(destruct Later as[->|H];lia)site x args b ls rt At Call Entry o y Eval Good).
- intros site y args b ls rt o v AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord child)).
{ rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=Yi)by exact(YP _ _ Ce _ _ AtY).
assert(Target:b=Yg8)by(rewrite(Qci.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(YhB0 input ctxt s0 k site y args ls rt child a o v D
(Qaa.Yn _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above(ex_intro _ i(conj Which eq_refl))Eval Good). }
exact(N.add_le_mono _ _ _ _(B 64(or_introl eq_refl))(B 192(or_intror eq_refl))).
Qed.
End Qbsp.

Module Qbsq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbr6 Qbe3 Qbsp QbfN QbfM QY QT Qah Qci QeZ Qd3 Qf4 Qce Qjt QZ QbF Qap QaF QqQ QbI QaU QQ QbT Qns Qab Qai QgI Qpo QdG Qaf QJ Qac Qaa QN QG Qba Qgn QkT QbAB QlL Qxi Qgy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YhB3 input ctxt s0 k lower s t ev rec ret msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->
Ybh s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
Yj s ev 112=panSem.Word msg ->Yyq s ev rec msg ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev/\
(forall a,w2n rec<=w2n a ->(w2n a<=w2n rec+103 \/w2n ev<=w2n a) ->Yg5Z ev a ->YeC ev rec a ->memory t a=memory s a).
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Ptr Mode U Pairs Time Run.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YS2 _ _ _(proj1 Ms)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yn _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }

assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yaf rr/\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "ev")=Some(ValWord ev) /\
spendable before ev<=spendable z ev/\
forall a,YeC ev rec a ->memory before a=memory z a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- exists(Some(panSem.Return v));destruct(Bind _ B)as(Ez&Cz).
split;[exact B|split;[exact Logic.I|]].
unfold spendable,Ybi,Yj;rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact Cz|split;[exact Ez|split;[reflexivity|intros;reflexivity]]].
- destruct(Yhs handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhL z(strlit "evm_empty")).
refine(Ytf _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).

destruct(YnI st u ev rec err rv[strlit "ev"]eq_refl Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YKF st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
exists(Some(panSem.Exception(strlit "EvmErr")v)).
split;[exact B|split;[reflexivity|]].
rewrite(f_equal globals Res:globals before=globals u).
split;[exact Cu|split;[rewrite(Keys _(or_introl eq_refl));exact V|split]].
+change(spendable(Yl before)ev<=spendable(Yl z)ev).
rewrite Res,<-Hst;exact(Yh7X st u ev rec err rv Mst Fr Gap V R Em Loc Hand).
+intros a Away;rewrite(f_equal memory Res:memory before=memory u),(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr&B&Flow&Rb&Eb&Debit&Kb).
destruct(YJD _ _ _ _ Rb Tail)as(G&W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Keep:forall a,a<>(rec+n2w 32)%w ->memory t a=memory before a).
{ intros a Safe;rewrite(f_equal memory End:memory t=memory last);destruct W as[Eq|(_&H)];[rewrite Eq;reflexivity|exact(H _ Safe)]. }
assert(P:Yj en ev 112=panSem.Word msg)by(unfold Yj;rewrite Mem;exact Ptr).
assert(Ee:YF en ev)by(unfold YF;now rewrite Glo).
unfold YF;rewrite Gt;split;[exact Eb|split;[exact Rb|split]].
- pose proof(YhB2 input ctxt s0 k lower s t ev rec msg ret D U Pairs Time Rs Act Fr Rlow Gap Ptr Mode Run en z rr Site Entry B Flow)as Z.
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
transitivity(spendable before ev).
+unfold spendable,Ybi,Yj;rewrite !Keep;[reflexivity| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
+transitivity(spendable z ev);[exact Debit|].
change(spendable z ev<=spendable(Yl s)ev);rewrite<-Entry;exact Z.
- intros a Low Band Out Away;rewrite(Keep a(proj2 Away)),(Kb a Away),<-Mem.
pose proof(Ya6 _ _ _ _ _ _ _ _ Site Run B)as T.
assert(Floor:w2n(rec+n2w 103)%w=w2n rec+103)by(rewrite Yq by(pose proof(w2n_lt ev);lia);reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(paid_prologue_band input ctxt s0 k en z rr ev(rec+n2w 103)%w a lower D
Ren Ee Fr _ ltac:(lia)ltac:(lia)Above ltac:(lia)B Flow ltac:(lia)_ _).
+change(YgM(Yl en)ev(rec+n2w 103)%w);rewrite Entry;exact(proj2(proj2 Mode)).
+intros site x args b ls rt o y At Call Enter Eval Good _ w Later.
exact(YZM input ctxt s0 k lower s en rec ev msg D U Pairs Rs
ltac:(rewrite Run;exact Time)Act Fr Ptr Rlow Mode Site Entry w
ltac:(destruct Later as[->|H];lia)site x args b ls rt At Call Enter o y Eval Good).
+intros site y args b ls rt o v AtY Call Enter Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)AtY));exact Ee. }
assert(Cy:code y=Yi)by exact(YP _ _ C _ _ AtY).
assert(Target:b=Yg8)by(rewrite(Qci.entry_body y _ _ _ _ _ Cy Enter);reflexivity).
subst b.
exact(Yg69 input ctxt s0 k site y args ls rt ev a o v D
(Qaa.Yn _ _ _ _ _ _ Ren AtY)Call Enter Ay Fr Above Out(Y1m a Above)Eval Good).
Qed.
End Qbsq.

Module Qbsr.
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
Import Qhh QPp QbfK QbfM Qef QCe QY QT Qbh Qu4 QJ QN Qkl Qad Qbp Qbi Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YhB4(s en:S)m:
Y8 s ->reached Ybn s(Yh guestFn_start_child)en ->
transfer_arguments s en m ->globals en=globals s|+ (strlit "scratch_ptr",ValWord m) ->
(forall a,w2n a<scratchStart ->memory en a=memory s a) ->
YzY s ->Ygjq en m.
Proof.
intros(hp&fp&sp& (Hp&_) &_&Limit&_&_&_&Al&_)At Args G Old Rows.
apply NNPP;intro Miss.
refine(Ygjr s en en m hp _ _(fun i I=>eq_refl)Args Miss Rows).
- constructor.
+exact Hp.
+unfold Yo;rewrite G,FLOOKUP_UPDATE;exact Hp.
+exact Al.
+exact(conj(N.le_refl _)Limit).
+rewrite G,FLOOKUP_UPDATE;reflexivity.
+rewrite G,FLOOKUP_UPDATE;reflexivity.
+exact(YbD _ _ _ _ At).
+exact(reached_byte_order _ _ _ _ At).
+intros;apply Old;lia.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma YhB5(s en:S)m hp:
table_heap_frame s en hp hp ->
FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
Yj en m 16=Yj s m 16 ->Yj en m 32=Yj s m 32 ->
Ygjq s m ->Ygjq en m.
Proof.
intros Frame J L16 L32(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&sender&recipient&
(R&Ix&Fld&Links) &Log&From&To&A&B).
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split;[exact(Yr0 s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)|].
assert(Lift:forall key,Ycv bs tx anchor fence first s key ->Ycv bs tx anchor fence first en key).
{ intros key[K|K];[now left|right].
refine(Yb9 s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yxt s en bs tx anchor fence first hp hp Frame X Y)). }
rewrite J,L16,L32;exact(conj Log(conj From(conj To(conj(Lift sender A) (Lift recipient B))))).
Qed.
End Qbsr.
