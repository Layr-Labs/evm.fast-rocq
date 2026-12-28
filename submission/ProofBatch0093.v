From Candidate Require Import ProofBatch0063 ProofBatch0086 ProofBatch0092 ProofBatch0009 ProofBatch0066 ProofBatch0067 ProofBatch0058 ProofBatch0016 ProofBatch0004 ProofBatch0090 ProofBatch0054 ProofBatch0077 ProofBatch0036 ProofBatch0000 ProofBatch0007 ProofBatch0005 ProofBatch0041 ProofBatch0026 ProofBatch0027 ProofBatch0019 ProofBatch0006 ProofBatch0057 ProofBatch0003 ProofBatch0022 ProofBatch0023 ProofBatch0083 ProofBatch0014 ProofBatch0015 ProofBatch0084 ProofBatch0035 ProofBatch0045 ProofBatch0042 ProofBatch0043 ProofBatch0055 ProofBatch0080 ProofBatch0047 ProofBatch0012 ProofBatch0013 ProofBatch0062 ProofBatch0001 ProofBatch0056 ProofBatch0011 ProofBatch0082 ProofBatch0091 ProofBatch0081 ProofBatch0073 ProofBatch0018 ProofBatch0071 ProofBatch0046 ProofBatch0089 ProofBatch0030 ProofBatch0069 ProofBatch0051 ProofBatch0079 ProofBatch0074 ProofBatch0070 ProofBatch0064 ProofBatch0059 ProofBatch0037 ProofBatch0033 ProofBatch0044 ProofBatch0025 ProofBatch0034 ProofBatch0008 ProofBatch0021 ProofBatch0052 ProofBatch0049 ProofBatch0024 ProofBatch0072 ProofBatch0065 ProofBatch0076 ProofBatch0053 ProofBatch0039 ProofBatch0060 ProofBatch0038 ProofBatch0048 ProofBatch0028 ProofBatch0010 ProofBatch0029 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0061 ProofBatch0075 ProofBatch0085 ProofBatch0068 ProofBatch0020 ProofBatch0078.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Stdlib.Logic Require FunctionalExtensionality.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.

Module QaLl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qpf QLx QEj QLW QaHY QVS QY Qgw Qjf Qb8 Qga QaK QZ Qap QagO QaE Qqr QaV QQ Qbp QbGk QcO Qag QbA QN Q8x Qkf Qbh QgS QUY.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque YyO.

Import SourceSemantics.
Import ListNotations.


Lemma Ylbr {F}(s z:state 64 F)ev rec(b:word 8)r:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Ybh s ev 16<Ytd(w2w b) ->
evaluate(dispatcher,YaY s(w2w b))=(r,z) ->Yaf r ->Ydo s z ev rec.
Proof.
intros M Fr Gap(St & Bank & Record)Short Step Flow;set(en:=YaY s(w2w b))in *.
set(P:=fun x:state 64 F=>(YOH s x ev rec /\YdV s x ev rec) /\YtW x ev rec).
assert(Data:forall x y,Yx y=Yx x ->P x ->P y).
{ intros x y Eq((Live & Watch) & B);split;[split;[exact(Yaps s x y ev rec Eq Live)|]|exact(Yal6 x y ev rec Eq B)].
intros a A;rewrite(f_equal fst Eq:memory y=memory x);exact(Watch a A). }
assert(Initial:P en)by(exact(conj(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl))Bank)).
assert(Body:P z).
{ refine(Yby6 ev rec P(fun x H=>proj1(proj1(proj1 H)))Data _ en z(w2w b)r Short eq_refl M Fr Initial Step Flow).
intros site x f args cost Price Mx Fx Here p ls rt o last(Live & B)Entry Call Good;split.
- exact(Ygug s x ev rec site f args cost Price Mx Fx Gap Here p ls rt o last Live Entry Call Good).
- exact(Yguf x ev rec f args cost p ls rt o last Price Mx Fx(proj1(proj1(proj1 Live)))Entry Call Good B). }
destruct Body as(((Live & _) & Watch) & B);split;[split;[exact Live|split;[exact B|]]|exact Watch].
destruct Record as(e & c & E & C & Fe & Low & G & Old).
unfold YD in E;rewrite(proj1 St)in E;injection E as <-;rewrite(proj1(proj2 St))in C;injection C as <-.
exists ev,rec;split;[exact(proj1 Live)|split;[exact(proj1(proj2 Live))|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(W:forall i,i<64 ->i<>32 ->Yj z rec i=Yj s rec i).
{ intros i Bound Diff;apply Watch;split;[left;exists i;auto|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt ev);lia);lia]. }
unfold Y8;change(theWord(memory z(rec+n2w 48)%w))with(theWord(Yj z rec 48));
change(theWord(memory z(rec+n2w 56)%w))with(theWord(Yj z rec 56));rewrite !W by lia;exact Old.
Qed.

Lemma Yby5 {F}(s t:state 64 F)ev rec(op:word 8):
(YtJ s op \/Ytl s op) ->eval s Yan=Some(ValWord(w2w op)) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
evaluate(Yz,s)=(None,t) ->
Ydo s t ev rec /\Ydp t ev /\spendable t ev<=spendable s ev.
Proof.
intros Case Fetch M Fr Gap(Stack & L)Call.
pose proof(proj1 Stack)as St.
split.
{ destruct Case as[E|(e & Active & Short)].
- exact(YaqZ s t ev rec op E Fetch M Fr Gap Stack Call).
- unfold YD in Active;rewrite(proj1 St)in Active;injection Active as <-.
exact(YatK s t ev rec op M Fr Gap Stack Short Fetch Call). }
assert(Action:forall z r,evaluate(dispatcher,YaY s(w2w op))=(r,z) ->Yaf r ->Yhd s z ev rec).
{ intros z r Step Flow.
assert(Sz:Yaw z ev rec).
{ destruct Case as[E|(e & Active & Short)].
- exact(Yei s z ev rec(f_equal(@Yx _) (YclI s z op r E M Step Flow))Stack).
- unfold YD in Active;rewrite(proj1 St)in Active;injection Active as <-.
exact(proj1(Ylbr s z ev rec op r M Fr Gap Stack Short Step Flow)). }
set(en:=YaY s(w2w op))in *.
set(Q:=fun x:state 64 F=>YOH s x ev rec /\globals x=globals s /\
forall a,YKO ev a ->memory x a=memory s a).
assert(Act:Q z).
{ pose proof Step as Run;pose proof Flow as Good.
destruct Case as[Early|(e & Active & Short)].
{ pose proof(YclI s z op r Early M Run Good)as Eq.
assert(G:globals z=globals s)by exact(f_equal(@globals 64 F)Eq).
assert(W:memory z=memory s)by exact(f_equal(@memory 64 F)Eq).
split;[apply(Yaps s s z ev rec(f_equal(@Yx F)Eq));exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))|].
split;[exact G|intros a _;now rewrite W]. }
unfold YD in Active;rewrite(proj1 St)in Active;injection Active as <-.
refine(Yby6 ev rec Q(fun x H=>proj1(proj1 H))_ _ en z(w2w op)r Short eq_refl M Fr
(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(conj eq_refl(fun _ _=>eq_refl)))Run Good).
- intros x y E(C & G & W);split;[exact(Yaps s x y ev rec E C)|].
split;[exact(eq_trans(f_equal snd E)G)|intros a A;rewrite(f_equal fst E:memory y=memory x);exact(W a A)].
- intros site x f args cost Price Mx Frame Here p ls rt res y(C & G & W)Entry Body End;split.
+ exact(YbKQ s site x ev rec f args cost Price Mx Frame Here p ls rt res y C Entry Body End).
+ destruct(YZU x ev f args cost p ls rt res y Price Mx Fr(proj1(proj1 C))Entry Body End)as(K & Keep).
split;[now rewrite K|intros a A;rewrite Keep by exact A;exact(W a A)]. }
destruct Act as(_ & _ & W).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Keep:forall i,32<=i<=192 ->Yj z ev i=Yj s ev i).
{ intros i I;apply W;split.
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(conj Sz(Yrs s z ev L(Keep 32 ltac:(lia))))|].
rewrite(YLH s z ev(Keep 64 ltac:(lia))(Keep 192 ltac:(lia)));lia. }
destruct(metered_dispatch s t ev rec _ Fetch M Fr Gap Action Call)as((_ & Al) & Pay);exact(conj Al Pay).
Qed.
End QaLl.

Module QpE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaE5 QoW Qk6 QhR QaHx Qho QVS QaLl QdA Qgw Qb8 Qga QaK Qdi Qa1 Qbj Qca Qak QaE Qc6 QbE Qa5 QQ QaQ QbS Qcy Qbp Qab QaH QcO Qor QJ Qac Qag Qaa QSU QN Qkf QG Qay QgS Qaw.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque YyO.

Import SourceSemantics.
Import ListNotations.

Definition YbHo {F}(s t:state 64 F)j:=
YbM s t j \/ (~YbM s t j /\exists pc(b:word 8),
eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) /\
~YtJ s b /\ ~Ytl s b /\
(List.In(w2n b)Yfi)).

Lemma YlbI {F}(start s t:state 64 F)base credit j pc(b:word 8):
mapped start ->reached QG.entry_call start Ycc s ->
Yal Yap s=true ->evaluate(YU,dec_clock s)=(None,t) ->
YbL start s ->Y7 s ->YBO s base credit ->credit<=30000002 ->
source_work YI YU(dec_clock s)=Some j ->~YbM(dec_clock s)t j ->
eval(dec_clock s)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock s))pc)Yan=Some(ValWord(w2w b)) ->
(YtJ(dec_clock s)b \/Ytl(dec_clock s)b) ->YAz t base /\YDJ s t credit.
Proof.
intros M At On Run(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _)Arena Meter Limit Work NC Pc Fetch Rule.
destruct(YeF s On)as(w & G & Pos & Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YU(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(YlC _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct(Ynt(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:Ydp s ev).
{ destruct Meter as(_ & e & r & A & _ & L & _);unfold YD in E,A;rewrite E in A;injection A as <-;exact L. }
set(en:=Ybj(Ya2(dec_clock s))pc)in *.
destruct(Yby5 en u ev rec b Rule Fetch Ms Fr Gap(conj Live Aligned)Call)as((Next & Keep) & Len & Pay).
destruct(proj1(Yei u t ev rec(f_equal(@Yx _)End)Next))as(Et & Rt & _).
assert(Obs:YdV s t ev rec).
{ intros a A;rewrite(f_equal(@memory 64 _)End:memory t=memory u);exact(Keep a A). }
split.
- refine(Ya0w s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(Yrs u t ev Len);now rewrite(f_equal(@memory 64 _)End:memory t=memory u).
- intros _ _ _ _ _.
destruct(YHh(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(YbuW s t ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)_(proj1 Meter)).
change(spendable(Yl t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.

Definition Yhsn {F}(start head:state 64 F)cut:Prop:=
forall x y,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
cut<clock y ->YbL start x ->Y7 x ->
forall base credit,YBO x base credit ->credit<=30000002 ->
forall j,source_work YI YU(dec_clock x)=Some j ->
YbHo(dec_clock x)y j ->YAz y base /\YDJ x y credit.


Theorem YdfF input ctxt s0 k head cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut<clock x ->Yagv x) ->
Yhsn start head cut ->YaIc start head cut.
Proof.
intros D start M Root Block Steps.
apply(YkwU input ctxt s0 k head cut D M Root Block).
intros x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
destruct(classical_dec(YbM(dec_clock x)y j))as[Done|NC];[exact(Other(or_introl Done))|].
destruct Pending as[Done|(pc & b & Pc & Fetch & Byte)];[contradiction|].
destruct(classical_dec(YtJ(dec_clock x)b \/Ytl(dec_clock x)b))as[Short|Long].
- pose proof(Yn _ _ _ _ _ _ Root(Ycf head x Prefix))as At.
exact(YlbI start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch Short).
- apply Other;right;split;[exact NC|];exists pc,b;split;[exact Pc|split;[exact Fetch|]].
exact(conj(fun E=>Long(or_introl E))(conj(fun S=>Long(or_intror S))Byte)).
Qed.
End QpE.

Module QqP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaE5 QoW Qqx Qj2 QhR QaHx QFj QpE QdA Qas QY Qke Qgw Qjf Qb8 Qan Qga QaK Qdi Qa1 Qbj Qca Qak Qcc QaE Qm4 Qc6 QbE Qa5 QQ QbZ QaQ QbS Qcy Qbp Qab Qai QaH Qor QJ Qac Qag Qaa QSU QN QG Qay QgS Qaw.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque YyO.

Import SourceSemantics.
Import ListNotations.


Import QbQ.
Lemma YaeW {F}(start s t:state 64 F)base credit j pc(b:word 8):
mapped start ->reached QG.entry_call start Ycc s ->
Yal Yap s=true ->evaluate(YU,dec_clock s)=(None,t) ->
YbL start s ->Y7 s ->YBO s base credit ->credit<=30000002 ->
source_work YI YU(dec_clock s)=Some j ->~YbM(dec_clock s)t j ->
eval(dec_clock s)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock s))pc)Yan=Some(ValWord(w2w b)) ->
(forall en u root stack ev rec tail,
reached QG.entry_call start Yz en ->reached YU(dec_clock s)Yz en ->Yab s ev ->Yl en=Yl s ->
clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->YaK s ev rec tail ->
Yaw s ev rec ->Ydp s ev ->
eval en Yan=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) ->
Ydo en u ev rec /\Ydp u ev /\spendable u ev<=spendable en ev) ->YAz t base /\YDJ s t credit.
Proof.
intros M At On Run(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _)Arena Meter Limit Work NC Pc Fetch Rule.
destruct(YeF s On)as(w & G & Pos & Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YU(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(YlC _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct(Ynt(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:Ydp s ev).
{ destruct Meter as(_ & e & r & A & _ & L & _);unfold YD in E,A;rewrite E in A;injection A as <-;exact L. }
set(en:=Ybj(Ya2(dec_clock s))pc)in *.
pose proof(YlC _ _(dec_clock s)t j pc(proj1 Ms)(reached_root _ _)Run Work NC Pc)as LocalSite.
pose proof(Ya4 _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
destruct(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest(conj E(conj R Spill))Live Aligned Fetch Call)as((Next & Keep) & Len & Pay).
destruct(proj1(Yei u t ev rec(f_equal(@Yx _)End)Next))as(Et & Rt & _).
assert(Obs:YdV s t ev rec).
{ intros a A;rewrite(f_equal(@memory 64 _)End:memory t=memory u);exact(Keep a A). }
split.
- refine(Ya0w s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(Yrs u t ev Len);now rewrite(f_equal(@memory 64 _)End:memory t=memory u).
- intros _ _ _ _ _.
destruct(YHh(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(YbuW s t ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)_(proj1 Meter)).
change(spendable(Yl t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.


Definition Yc8F(s t:state 64 HostMemory.HostMemory)j bs tx:=
YbHo s t j /\
(~YbM s t j ->forall pc,eval s(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(n2w 71)) ->
~selfbalance_ready s bs tx).

Definition Yg3O(start head:state 64 HostMemory.HostMemory)cut bs tx:Prop:=
forall x y,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
cut<clock y ->YbL start x ->Y7 x ->
forall base credit,YBO x base credit ->credit<=30000002 ->
forall j,source_work YI YU(dec_clock x)=Some j ->
Yc8F(dec_clock x)y j bs tx ->YAz y base /\YDJ x y credit.



Theorem Yk5Y input ctxt s0 k head lower cut bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=cut ->YAb start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
Yg3O start head cut bs tx ->Yhsn start head cut.
Proof.
intros D start M Root Sponge U P Le Earlier Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
destruct(classical_dec(YbM(dec_clock x)y j))as[Done|NC].
- apply Other;split;[exact Pending|contradiction].
- destruct(classical_dec(Yc8F(dec_clock x)y j bs tx))as[Rest|Hit];[exact(Other Rest)|].
destruct Pending as[Done|(NCl & pc & b & Pc & Fetch & NE & NS & W)];[contradiction|].
assert(Ready:selfbalance_ready(dec_clock x)bs tx).
{ destruct(classical_dec(selfbalance_ready(dec_clock x)bs tx))as[R|No];[exact R|].
exfalso;apply Hit;split;[right;split;[exact NC|];exists pc,b;auto 8|intros;exact No]. }
assert(F71:eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(n2w 71))).
{ destruct(classical_dec(eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(n2w 71))))as[R|No];[exact R|].
exfalso;apply Hit;split;[right;split;[exact NC|];exists pc,b;auto 8|].
intros _ p E;rewrite Pc in E;injection E as <-;contradiction. }
pose proof(Yn _ _ _ _ _ _ Root(Ycf head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeF x On)as(w & G & Pos & Tick).
destruct(Earlier x Prefix On ltac:(lia))as(((Full & C) & _) & _ & Ix & _).
refine(YaeW start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller _ _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(Yi0 x en x root stack ev rec tail l bs tx msg fence first Nest Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
assert(Id:Some(ValWord(w2w b:word 64))=Some(ValWord(n2w 71)))by exact(eq_trans(eq_sym Fetch)F71);pose proof(eq_trans Fe Id)as Fee.
assert(Rdy:selfbalance_ready en bs tx).
{ intros a A;assert(Ax:YD x a)by(change(YD(Yl x)a);rewrite <-Frame;exact A).
destruct(Ready a Ax)as(cm & target & Lim & Ptr & Tgt & Key).
exists cm,target;split;[exact Lim|].
assert(Mem:memory en=memory x)by exact(f_equal(@memory 64 _)Frame).
unfold Yj;rewrite Mem;split;[exact Ptr|split;[exact Tgt|]].
destruct Key as[K|[K|K]];[now left|right;now left|right;right;intros h a0 E;apply(K h a0);now rewrite E,Frame]. }
exact(Ye51 input ctxt s0 k en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D M Caller Nest Rdy(conj Xa(conj Ca(fun _ _=>eq_refl)))
(Yjw(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame(conj(proj1 Live)Ix))
Sponge U P Fee Call ltac:(lia)ltac:(change(Ydp(Yl en)ev);rewrite Frame;exact Aligned)).
Qed.
End QqP.

Module QJt.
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
Import Qnr QaB QjY Qas QY QT QU QE7 QcK QZ Qap QaE QQ QbS Qbp Qbq Qac QbA Qbs QxQ QnA QN Qar QcZ Qhz Qad Qcd Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.

Import alignment.

Lemma warm_address_above {F}(s t:state 64 F)ev r hp addr ret:
YG ev ->mapped s ->YD s ev ->Yj s ev 168=Word(Yv r) ->
YaM s hp r ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run.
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
intros a Hi.
rewrite(f_equal(@memory 64 _)EndFrame:memory t=memory mid),(f_equal(@memory 64 _)Inner:memory mid=memory fin).
exact(YJ9 en fin hp r addr(n2w 1)rv(proj1(Yhs s en hp r eq_refl eq_refl eq_refl Row))
Hp Lim Men eq_refl eq_refl eq_refl SetCall a Hi).
Qed.

Lemma Yd4u {F}(s t:state 64 F)ev r hp addr c ret:
YG ev ->mapped s ->YD s ev ->Yj s ev 168=Word(Yv r) ->
YaM s hp r ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->
evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run a Hi.
change(evaluate(Seq(If YId YXa panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaB(If YId YXa panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
rewrite(f_equal(@memory 64 _)EndFrame:memory t=memory u).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YId eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(YcW s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
rewrite(f_equal(@memory 64 _)Inner:memory u=memory fin).
exact(warm_address_above en fin ev r hp addr rv Fr M Ev S168(Yhs s en hp r eq_refl eq_refl eq_refl Row)
Hp Lim eq_refl WCall a Hi).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;reflexivity.
Qed.

Lemma YebM {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c:
mapped s ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "c")c ->evaluate(YxC,s)=(None,t) ->
forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M(N & Ix & LF & LH)Addr C E.
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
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
intros cell HiCell;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z).
exact(Yd4u en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168
(Yhs s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body cell HiCell).
Qed.
End QJt.

Module Q5E.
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
Import Qi7 Qwh QjY Qas QT QU Qke Qa4g Qape Qan Qaj Qhk Qp1 QrT QQ QbZ Qa6 QbS Qbp Qab Qai QJ QeR QfY Qaa QaQ0 QaG QN QkW QG Qaz Qam Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.

Import alignment.



Theorem YiGI input ctxt s0 k ex ef v lower o root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first ex ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YfC ex tx(YE bs) ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall addr,w2n ev<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge N Ix RM C Idx Order Addr High Fit Run addr Above.
destruct(YaJ _ _ _ N)as((_ & Gap & _) & _).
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
pose proof(Yi0 ex en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as Ien.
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
End Q5E.

Module QUJ.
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
Import Qi7 Qd6 QjY Q2a Qxu QLx QJt Qas QeL QY QT QU Qke Qm7 Qan Qga QZ Qcw Qaj Qm4 Qhk QaV Qbr Qp1 Qeg QQ QbZ QbS Qbp Qer Qab Qai QJ QeR QfY Qag Qaa QN QkW QG Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.

Import alignment.


Import QYm Q5E QVG QrT Qwh Qaz Qa6.

Example size_meter_checks:Yd9(effect_function Ytc 3)size_tail=true /\
Yd9(effect_function Ytc 2)YBq=true.
Proof. vm_compute;split;reflexivity. Qed.

Example account_tail_meter_checks:Yd9(effect_function Ytc 3)YCA=true /\
Yd9(effect_function Ytc 3)QjY.hash_tail=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YcrW(ext:bool)input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxC(if ext then panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T else panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
Yd9(effect_function Ytc 3)T=true ->
Yd9(effect_function YcE 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->
Yd9(effect_function Ytc 2)chg=true ->(ext=true ->Yah bs tx) ->
reached QG.entry_call start fb h ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ydp h ev ->Yhd h t ev rec.
Proof.
intros D start Shape Ct Cc Ka Kc Fee Order Root Bh Sponge U P Run Good Low Al.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Mh:Yhd h h ev rec)by exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _)).
destruct(YaiL _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done & (K & _) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (K1 & _) & _ & _ & R1 & F1)].
{ exact(Yph h h t ev rec Mh(proj1(proj1(proj1(proj2 Done))))K). }
apply(Ymo h l1 t ev rec(f_equal(@Yx _)F1)).
pose proof(Yph h h u1 ev rec Mh(proj1(proj1(proj1(proj2 B1))))K1)as G1.
destruct(YaFw _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (K2 & _) & _ & A2 & _ & R2 & F2).
apply(Ymo h l2 l1 ev rec(f_equal(@Yx _)F2)).
pose proof(Yph h u1 u2 ev rec G1(proj1(proj1(proj1(proj2 B2))))K2)as G2.
destruct(YauC _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Done & (K & _) & _)|(u3 & l3 & c & S3 & M3 & B3 & (K3 & _) & _ & Loc3 & R3 & F3)].
{ exact(Yph h u2 l2 ev rec G2(proj1(proj1(proj1(proj2 Done))))K). }
apply(Ymo h l3 l2 ev rec(f_equal(@Yx _)F3)).
pose proof(Yph h u2 u3 ev rec G2(proj1(proj1(proj1(proj2 B3))))K3)as G3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(YFp h u3 l3 ev rec G3(YCg chg u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1 G3)E Lf)). }
pose proof(YFp h u3 u4 ev rec G3(YCg chg u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1 G3)E Logic.I))as G4.
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Yqa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in *;rewrite(YeV _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(YSX u4 l3 o M4 E5 Good). }
destruct(Ycf2 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5).
pose proof(YebM u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof Fr as(Floor & Top & _);change scratchEnd with 2965299200 in Top.
assert(Slot:forall i,i=32 \/i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(G5:Yhd h u5 ev rec).
{ apply(Yph h u4 u5 ev rec G4(proj1(proj1 I5))).
intros i I;apply Warm;rewrite Slot by exact I;change(w2n Yy)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
destruct ext.
- specialize(Order eq_refl).
pose proof(YdiK u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(YE bs)M4
(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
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
apply(Ymo h last l3 ev rec(f_equal(@Yx _)Ft)).
pose proof(Yi0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yak7 input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.Yn _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(YiI u5 en _ _ eq_refl Cache5)(YdD u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:Yhd h z ev rec).
{ apply(Yph h en z ev rec(Ymo h u5 en ev rec eq_refl G5) (proj1(proj1 Iz))).
intros i I;unfold Yj.
exact(YiGI input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.Yn _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(YiI u5 en _ _ eq_refl Cache5)(YdD u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body _ ltac:(rewrite Slot by exact I;lia)). }
pose proof(Ymo h z u6 ev rec eq_refl Z)as G6.
exact(YFp h u6 last ev rec G6(YCg T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(proj1 G6)Tail Lf)).
- destruct(YhH _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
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
apply(Ymo h last l3 ev rec(f_equal(@Yx _)Ft)).
pose proof(Yi0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:YdQ en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(YfL en bs tx _(YdD u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:Yhd h z ev rec).
{ apply(Yph h en z ev rec(Ymo h u5 en ev rec eq_refl G5) (proj1(proj1 Iz))).
intros i I;unfold Yj.
exact(Y1a input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen ltac:(rewrite Slot by exact I;lia)ltac:(rewrite Slot by exact I;lia)U P Body ltac:(lia)). }
pose proof(Ymo h z u6 ev rec eq_refl Z)as G6.
exact(YFp h u6 last ev rec G6(YCg T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(proj1 G6)Tail Lf)).
Qed.
End QUJ.

Module QVb.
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
Import QuN QjY QUJ QLx QVS QFj Qas QT QgZ Qjf Qan Qga QaK QaV Qsg QQ QbZ QbS Qbp Qab Qai QJ Qaa QN QG QgS Que.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.



Import QVG QuH.

Import Q2Q BBCopy QbQ Qet QaQ.
Inductive account_operation:=ReadHash|ReadBalance|ReadSize|ReadCopy.
Definition YP0(op:account_operation):word 64:=
n2w(match op with ReadHash=>63|ReadBalance=>49|ReadSize=>59|ReadCopy=>60 end).
Definition YcGo(op:account_operation):=
match op with ReadHash=>guestFn_op_extcodehash|ReadBalance=>guestFn_op_balance|ReadSize=>guestFn_op_extcodesize|ReadCopy=>guestFn_op_extcodecopy end.
Definition Ya1I(op:account_operation):=
strlit(match op with ReadHash=>"op_extcodehash"|ReadBalance=>"op_balance"|ReadSize=>"op_extcodesize"|ReadCopy=>"op_extcodecopy" end).

Theorem Ydgd(op:account_operation)input ctxt s0 k sys s t lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->YdU s ->Yab s ev ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
eval s Yan=Some(ValWord(YP0 op)) ->
evaluate(Yz,s)=(None,t) ->lower<=clock t ->Ydp s ev ->
Ydo s t ev rec /\Ydp t ev /\spendable t ev<=spendable s ev.
Proof.
intros D start main M Sys RunAt GlobalTime Ready Buf Live Sponge U P Fetch Run Low Al.
pose proof(Yn _ _ _ _ _ _ Sys RunAt)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Live)as N.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Route:exists cost,YfR(YP0 op)dispatcher=Some(cost,Some(YkV(Ya1I op))))by(destruct op;vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(Ya1I op)=Some([],(Yh(YcGo op),One)))by(destruct op;vm_compute;reflexivity).
pose proof(YTs _ _ s t _ _ _ Route Fn(reached_root _ _)Fetch Ms Run)as Hit.
set(h:=set_locals FEMPTY(dec_clock(YaY s(YP0 op))))in *.
pose proof(Yn _ _ _ _ _ _ Root Hit)as Site.
assert(Action:forall z r,evaluate(dispatcher,YaY s(YP0 op))=(r,z) ->Yaf r ->
Ydo s z ev rec /\Yhd s z ev rec).
{ intros z r Step Good.
refine(Yx6(YaY s(YP0 op))z _ _ _
(fun x=>Ydo s x ev rec /\Yhd s x ev rec)r Route
(YwS _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq(B & C);exact(conj(YqN s x y ev rec Eq B)(Ymo s x y ev rec Eq C)).
- intros y o Body Flow.
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Hit Run Body)).
destruct(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live)as(Nh & (Xh & Ch & _) & Lh & IH).
assert(J:Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj Nh(conj(conj Xh(conj Ch(fun _ _=>eq_refl)))(conj Lh IH))).
pose proof(proj1(proj1 IH))as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Root Bs Ts BT ltac:(lia))as Order.
destruct op.
+ destruct(YcPX input ctxt s0 k h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Site J Sponge U P Body Flow Time)as(X & _ & Obs).
split;[exact(conj(proj1 X)Obs)|].
exact(YcrW false input ctxt s0 k _ YjM QjY.hash_tail h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tail_meter_checks)
eq_refl eq_refl eq_refl eq_refl ltac:(discriminate)Site J Sponge U P Body Flow Time Al).
+ destruct(YcIe input ctxt s0 k h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Site J Sponge U P Body Flow Time)as(X & _ & Obs).
split;[exact(conj(proj1 X)Obs)|].
exact(YcrW false input ctxt s0 k _ YjM YCA h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tail_meter_checks)
eq_refl eq_refl eq_refl eq_refl ltac:(discriminate)Site J Sponge U P Body Flow Time Al).
+ destruct(YcPY input ctxt s0 k h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Order Site J Sponge U P Body Flow Time)as(X & _ & Obs).
split;[exact(conj(proj1 X)Obs)|].
destruct size_checks as(_ & Cc & Ka & Kc).
exact(YcrW true input ctxt s0 k _ YBq size_tail h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_meter_checks)Cc Ka Kc(proj2 size_meter_checks) (fun _=>Order)Site J Sponge U P Body Flow Time Al).
+ assert(Rh:YdU h)by exact Ready.
destruct(Yesd input ctxt s0 k sys h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Rh(Yej s h ev eq_refl Buf)Sys(Yn _ _ _ _ _ _ RunAt Hit)U P GlobalTime Sponge Order J Body Flow)
as((aa & ak & _ & (X & _ & Obs) & _) & _ & G).
exact(conj(conj(proj1 X)Obs)(G Al)).
}
split;[exact(Y3o s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj1(Action z r E G))Run)|].
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj2(Action z r E G))Run)as((_ & L) & B).
exact(conj L B).
Qed.
End QVb.

Module Qvh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj2 QiD QVb QoW Qqx QhR QqP QdA Qas Qke Qan Qga QaK Qdi Qa1 Qbj Qca Qak QaE Qm4 Qc6 QbE Qa5 QQ QaQ Qcy Qbp Qai QaH QJ Qac Qaa QN QG Qay Qaw.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque YyO.

Import SourceSemantics.
Import ListNotations.



Import Qag QT Qet.
Definition Ydgi(s t:state 64 HostMemory.HostMemory)j bs tx:=
Yc8F s t j bs tx /\
(~YbM s t j ->forall pc,eval s(Ya7(strlit "ev")0)=Some pc ->
forall op,eval(Ybj(Ya2 s)pc)Yan<>Some(ValWord(YP0 op))).

Definition YbTt:list N:=[71;84;85;93;160;161;162;163;164;240;241;242;244;245;250;255].

Lemma account_remaining s t j bs tx pc(b:word 8):
Ydgi s t j bs tx ->~YbM s t j ->
eval s(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) ->
List.In(w2n b)YbTt /\ (w2n b=71 ->~selfbalance_ready s bs tx).
Proof.
intros((Cases & Self) & Exclude)NC Pc Fetch.
destruct Cases as[Done|(_ & p & v & E & F & _ & _ & W)];[contradiction|].
rewrite Pc in E;injection E as <-.
rewrite Fetch in F;injection F as Eq.
assert(Id:w2n b=w2n v).
{ pose proof(w2n_lt b);pose proof(w2n_lt v).
change(dimword 8)with 256 in *;change(dimword 64)with 18446744073709551616 in Eq.
now rewrite !N.mod_small in Eq by lia. }
rewrite <-Id in W;unfold w2w in Fetch;split.
- destruct W as[H|[H|[H|[H|H]]]].
+ exfalso;apply(Exclude NC pc Pc ReadBalance);now rewrite <-H in Fetch.
+ exfalso;apply(Exclude NC pc Pc ReadSize);now rewrite <-H in Fetch.
+ exfalso;apply(Exclude NC pc Pc ReadCopy);now rewrite <-H in Fetch.
+ exfalso;apply(Exclude NC pc Pc ReadHash);now rewrite <-H in Fetch.
+ exact H.
- intros Code;apply(Self NC pc Pc);now rewrite Code in Fetch.
Qed.

Definition Yfma(start head:state 64 HostMemory.HostMemory)cut bs tx:Prop:=
forall x y,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
cut<clock y ->YbL start x ->Y7 x ->
forall base credit,YBO x base credit ->credit<=30000002 ->
forall j,source_work YI YU(dec_clock x)=Some j ->
Ydgi(dec_clock x)y j bs tx ->YAz y base /\YDJ x y credit.



Theorem YhuR input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=cut ->YAb start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
Yfma start head cut bs tx ->Yg3O start head cut bs tx.
Proof.
intros D start main M Sys Path GlobalTime Sponge U P Le Earlier Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
destruct(classical_dec(YbM(dec_clock x)y j))as[Done|NC].
- apply Other;split;[exact Pending|contradiction].
- pose proof(proj1 Pending)as[Done|(_ & pc & b & Pc & Fetch & NE & NS & W)];[contradiction|].
destruct(classical_dec(exists op,eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(YP0 op))))as[(op & Hit)|No].
2:{ apply Other;split;[exact Pending|].
intros _ p E h H;rewrite Pc in E;injection E as <-;exact(No(ex_intro _ h H)). }
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Prefix))as Loop.
pose proof(Yn _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeF x On)as(w & G & Pos & Tick).
destruct(Earlier x Prefix On ltac:(lia))as(((Full & C) & _) & _ & Ix & Warm & _).
refine(YaeW start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(Yi0 x en x root stack ev rec tail l bs tx msg fence first Nest Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
destruct(Yqp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Frame Warm)
as(child & r & aa & ak & Fr & Lo & Gap & Stack & L).
pose proof(proj1(proj1 Xa))as(E & R & _).
pose proof Stack as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(Yjw(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame(conj(proj1 Live)Ix))as IH.
assert(Iter:reached main sys YU(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
pose proof(proj1(YpZ x en(ex_intro _ base(ex_intro _ credit(conj Meter Cap)))Frame))as Ready.
exact(Ydgd op input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak
D M Sys(Yn _ _ _ _ _ _ Iter LocalSite)GlobalTime Ready(Yej x en ev(f_equal(@Yx _)Frame)Buf) (conj Nest(conj(conj Xa(conj Ca(fun _ _=>eq_refl)))(conj(conj Stack L)(proj2 IH))))
Sponge U P(eq_trans Fe(eq_trans(eq_sym Fetch)Hit))Call ltac:(lia)ltac:(change(Ydp(Yl en)ev);rewrite Frame;exact Aligned)).
Qed.
End Qvh.

Module Qvi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj2 QiD QVb QoW Qqx QhR QqP QdA Qas Qke Qan Qga QaK Qdi Qa1 Qbj Qca Qak QaE Qm4 Qc6 QbE Qa5 QQ QaQ Qcy Qbp Qai QaH QJ Qac Qaa QN QG Qay Qaw.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque YyO.

Import SourceSemantics.
Import ListNotations.



Import Qab Qag QT.
Import Qatc Qvh QcK BBCopy QeJ Qet Qaw QpE QbQ QcO Qkf.

Definition YbTw:list N:=[71;84;85;93;240;241;242;244;245;250;255].

Lemma YcrJ n:List.In n YbTt ->~160<=n<=164 ->List.In n YbTw.
Proof.
intros I Ex.
assert(Test:forallb(fun x=>((160<=?x)&&(x<=?164))||existsb(N.eqb x)YbTw)YbTt=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Test n I)as Check.
apply orb_true_iff in Check as[H|H].
- apply andb_true_iff in H as(L & U);apply N.leb_le in L,U;contradiction Ex;auto.
- apply existsb_exists in H as(x & In & E);apply N.eqb_eq in E;now subst x.
Qed.

Definition log_pending(s t:state 64 HostMemory.HostMemory)j bs tx:=
YbM s t j \/ (~YbM s t j /\exists pc(b:word 8),
eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) /\
~YtJ s b /\ ~Ytl s b /\
List.In(w2n b)YbTw /\(w2n b=71 ->~selfbalance_ready s bs tx)).

Definition Ygk8(start head:state 64 HostMemory.HostMemory)cut bs tx:Prop:=
forall x y,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
cut<clock y ->YbL start x ->Y7 x ->
forall base credit,YBO x base credit ->credit<=30000002 ->
forall j,source_work YI YU(dec_clock x)=Some j ->
log_pending(dec_clock x)y j bs tx ->YAz y base /\YDJ x y credit.



Theorem Yjxr start head cut bs pl rows n bo arr tx log buf address msg fence first lo:
mapped start ->reached QG.entry_call start driver head ->
YAb start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
Ygk8 start head cut bs tx ->Yfma start head cut bs tx.
Proof.
intros M Root Earlier Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Pending))as[Done|(NC & pc & b & Pc & Fetch & NE & NS & W)];[exact(Other(or_introl Done))|].
destruct(classical_dec(160<=w2n b<=164))as[Log|No].
2:{ destruct(account_remaining _ _ _ _ _ pc b Pending NC Pc Fetch)as(In & Self).
apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj(YcrJ _ In No)Self)))))]. }
pose proof(Yn _ _ _ _ _ _ Root(Ycf head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeF x On)as(w & G & Pos & Tick).
destruct(Earlier x Prefix On ltac:(lia))as(((Full & _) & _) & _).
refine(YaeW start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller _ Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
pose proof(f_equal(@Yx _)Frame)as Eq.
pose proof(Yhz x en root stack ev rec tail l Nest Eq(f_equal(@memaddrs 64 _)Frame)Xs)as Xen.
pose proof(Yej x en ev Eq Buf)as Ben.
assert(Aen:Y7 en)by(change(Y7(Yl en));rewrite Frame;exact Arena).
pose proof(proj1(YpZ x en(ex_intro _ base(ex_intro _ credit(conj Meter Cap)))Frame))as Ready.
destruct(Yub en ev Ben Aen(Ready ev(proj1(proj1(proj1 Xen)))))as(H32 & H64 & Limit & _).
exact(YarU start en u root stack ev rec tail l(w2n b)_ _ M Caller Log Fe(path_mapped _ _ _ _ M Caller)
Nest Xen Ben Aen(Ybo _ _ _)H64 Limit ltac:(change(Ydp(Yl en)ev);rewrite Frame;exact Aligned)Call).
Qed.
End Qvi.

Module Qa9E.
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
Import QuN Qj2 QLx QVS Qa8p Qas QI4 QT Qke QgZ Qjf Qan Qga QaK Qm4 QaV8 Qhk QaV Qsg Qp1 QQ QbZ QbS Qbp Qab Qai QaH QCW QJ QiU Qaa QN QkW QG Qay QgS Que Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.



Import QaGx QFB Qy3 QEK FirstDirectRows QEj Qap QaG Qby Qaz QaD Qa6.

Example tstore_route:exists cost,YfR(n2w 93)dispatcher=Some(cost,Some(YkV(strlit "op_tstore"))).
Proof. vm_compute;eexists;reflexivity. Qed.

Theorem Ycc3 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first kb:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->
Ydo s t ev rec /\Ydp t ev /\spendable t ev<=spendable s ev.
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
Ydo s z ev rec /\Yhd s z ev rec).
{ intros z r Step Good.
refine(Yx6(YaY s(n2w 93))z _ _ _
(fun x=>Ydo s x ev rec /\Yhd s x ev rec)r tstore_route
(YwS _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq(B & C);exact(conj(YqN s x y ev rec Eq B)(Ymo s x y ev rec Eq C)).
- intros y o Body Flow.
exact(YlDJ h y bs pl rows n bo arr tx log builder msg fence first ev rec kb o
Ms Ready(proj1(proj1(proj1 Live)))Fr Gap Kb Fit Before After J Cap Sk Order Live Body Flow). }
split;[exact(Y3o s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj1(Action z r E G))Run)|].
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj2(Action z r E G))Run)as((_ & L) & B).
exact(conj L B).
Qed.
End Qa9E.

Module QcGz.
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
Import QEj Qa9E QT Qah QR6 Qjf QQH QaDp QaBA Qga QaK Qap Qawa QuH QaD QacC QQ Qbp Qab Qai Qaf Qc1 QJ Qaa Q6C QaG QN QG QgS.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.





Theorem YeA0 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->
Ydo s t ev rec /\Ydp t ev /\spendable t ev<=spendable s ev.
Proof.
intros D start main M Base Sys Path Time U P Journal After Fr Gap Live R Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
destruct(YheZ input ctxt s0 k sys lower bs tx D Sys Time U P Bs0 Order)
as(log0 & bo0 & Before & _ & _ & Globals).
destruct(Globals _ _(reached_root _ _))as(J0 & _);rewrite Journal in J0;injection J0 as <-.
destruct(Globals _ _ Path)as(J & Cap & Sk & _).
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & _ & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YJf input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
exact(Ycc3 s t ev rec bs pl rows n bo arr tx log builder msg fence first kb
(path_mapped _ _ _ _ M Site)Fr Gap Live R Key ltac:(change sourceBase with 2701131776 in Low;lia)
Hi Before After J Cap Sk Order Fetch Run).
Qed.
End QcGz.

Module Qve.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QoW Qqx Qvi Qj2 QhR QEj QqP QcGz QdA Qas QT QaK Qdi Qa1 Qbj Qca Qak Qm4 Qc6 QaD QbE Qa5 QQ QaQ QbS Qcy Qbp Qai QaH QcO QJ Qac Qaa QN Qkf QG Qay Qaw.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque YyO.

Import SourceSemantics.
Import ListNotations.






Definition YcHf:list N:=[71;84;85;240;241;242;244;245;250;255].
Lemma YffQ n:List.In n YbTw ->n<>93 ->List.In n YcHf.
Proof.
intros I Ex.
assert(Test:forallb(fun x=>(93=?x)||existsb(N.eqb x)YcHf)YbTw=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Test n I)as Check.
apply orb_true_iff in Check as[H|H].
- apply N.eqb_eq in H;congruence.
- apply existsb_exists in H as(x & In & E);apply N.eqb_eq in E;now subst x.
Qed.

Definition Ydds(s t:state 64 HostMemory.HostMemory)j bs tx:=
YbM s t j \/ (~YbM s t j /\exists pc(b:word 8),
eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) /\
~YtJ s b /\ ~Ytl s b /\
List.In(w2n b)YcHf /\(w2n b=71 ->~selfbalance_ready s bs tx)).

Definition YhkD(start head:state 64 HostMemory.HostMemory)cut bs tx:Prop:=
forall x y,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
cut<clock y ->YbL start x ->Y7 x ->
forall base credit,YBO x base credit ->credit<=30000002 ->
forall j,source_work YI YU(dec_clock x)=Some j ->
Ydds(dec_clock x)y j bs tx ->YAz y base /\YDJ x y credit.



Theorem YlDI input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+YH<=w2n tx ->
YAb start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
YhkD start head cut bs tx ->Ygk8 start head cut bs tx.
Proof.
intros D start main M Base Sys Path TimeSys U P Journal After Earlier Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In & Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=93))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj(YffQ _ In No)Self)))))]. }
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Prefix))as Loop.
pose proof(Yn _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeF x On)as(w & G & Pos & Tick).
destruct(Earlier x Prefix On ltac:(lia))as(_ & _ & Ix & _).
refine(YaeW start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Yjw(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame(conj(proj1 Live)Ix))as IH.
assert(Iter:reached main sys YU(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
assert(Low:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:E;cbn[snd]in TimeSys;exact(N.le_trans _ _ _ TimeSys(evaluate_clock _ _ _ _ E)). }
assert(A:YhM en ev rec).
{ change(YhM(Yl en)ev rec);rewrite Frame;exact(conj Live Aligned). }
unfold w2w in Fe;rewrite Code in Fe.
exact(YeA0 input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first lower
D M Base Sys(Yn _ _ _ _ _ _ Iter LocalSite)Low U P Journal After Fr Gap A(proj1(proj1(proj2 IH)))Fe Call).
Qed.
End Qve.

Module Quy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD QoW Qqx Qj2 QhR QEj QqP QaKE Qto Qve QdA Qas QT QaK Qdi Qa1 Qbj Qca Qak QaE Qc6 QbE Qa5 QQ QaQ Qcy Qbp Qai QaH QcO QJ Qac Qaa QN Qkf QG Qay Qaw.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque YyO.

Import SourceSemantics.
Import ListNotations.

Definition Ydhu:list N:=[71;85;240;241;242;244;245;250;255].
Lemma sload_partition n:List.In n YcHf ->n<>84 ->List.In n Ydhu.
Proof.
intros I Ex.
assert(Test:forallb(fun x=>(84=?x)||existsb(N.eqb x)Ydhu)YcHf=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Test n I)as Check.
apply orb_true_iff in Check as[H|H].
- apply N.eqb_eq in H;congruence.
- apply existsb_exists in H as(x & In & E);apply N.eqb_eq in E;now subst x.
Qed.

Definition Yca9(s t:state 64 HostMemory.HostMemory)j bs tx:=
YbM s t j \/ (~YbM s t j /\exists pc(b:word 8),
eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) /\
~YtJ s b /\ ~Ytl s b /\
List.In(w2n b)Ydhu /\(w2n b=71 ->~selfbalance_ready s bs tx)).

Definition Yg76(start head:state 64 HostMemory.HostMemory)cut bs tx:Prop:=
forall x y,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
cut<clock y ->YbL start x ->Y7 x ->
forall base credit,YBO x base credit ->credit<=30000002 ->
forall j,source_work YI YU(dec_clock x)=Some j ->
Yca9(dec_clock x)y j bs tx ->YAz y base /\YDJ x y credit.

 
Definition Yc9W(start head:state 64 HostMemory.HostMemory)cut bs pl rows n bo arr tx log buf msg fence first:=
forall x y en u,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
cut<clock y ->reached YU(dec_clock x)Yz en ->
eval en Yan=Some(ValWord(n2w 84)) ->
evaluate(Yz,en)=(None,u) ->clock y<=clock u ->
YMI start(Yl x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.

Theorem Yleb input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YAb start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
Yc9W start head cut bs pl rows n bo arr tx log buf msg fence first ->Yg76 start head cut bs tx ->YhkD start head cut bs tx.
Proof.
intros D start main M Base Sys Path TimeSys U P Earlier Cache Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work)as Other.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In & Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=84))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj(sload_partition _ In No)Self)))))]. }
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Prefix))as Loop.
pose proof(Yn _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeF x On)as(w & G & Pos & Tick).
destruct(Earlier x Prefix On ltac:(lia))as(_ & _ & Ix & Warm & _).
refine(YaeW start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(Yqp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Frame Warm)
as(child & r & aa & ak & Fr & Lo & Gap & Stack & L).
assert(A:YhM en ev rec).
{ change(YhM(Yl en)ev rec);rewrite Frame;exact(conj Live Aligned). }
pose proof(proj1(proj1 A))as(E & R & _).
pose proof Stack as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
assert(Iter:reached main sys YU(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
unfold w2w in Fe;rewrite Code in Fe.
refine(YaWd input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak lower
D M Base Sys(Yn _ _ _ _ _ _ Iter LocalSite)Fr Gap A L TimeSys U P
_ Fe Call).
rewrite Frame;exact(Cache x y en u Prefix On Run Next Time LocalSite Fe Call TimeU).
Qed.
End Quy.

Module Qos.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.

Import panLang.
Import QXe Qbgf QY QZ QaL QlC Qaq Qar QcX.
Open Scope N_scope.

 
Lemma Yrp {F}(s t:state 64 F)ws bs lo hi tab:
Ya2E s ws bs lo hi ->
memory s(ws+n2w 32)%w=panSem.Word tab ->
w2n ws+40<=w2n tab ->
(forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n tab ->memory t a=memory s a) ->
Ya2E t ws bs lo hi.
Proof.
intros(q & bound & kinds & live & child & Slot & Gap & Before & Graph)H Span Keep.
rewrite Slot in H;injection H as <-.
pose proof Graph as(Root & Fit & (Blocks & Tags & Values) & Sep & In & End).
assert(W:forall a,Yeuf ws lo hi kinds live a ->memory t a=memory s a).
{ intros a C;pose proof(YiOP s ws bs lo hi bound kinds live child a Graph C);apply Keep;lia. }
exists q,bound,kinds,live,child.
split;[rewrite Keep;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt bs);lia);lia|].
split;[exact Gap|split;[exact Before|]].
split;[rewrite W;[exact Root|now left]|split;[exact Fit|split;[|exact(conj Sep(conj In End))]]].
split;[exact Blocks|split].
- apply(holds_local _(memory s) (memory t));[intros a C;apply W;right;left;exact C|exact Tags].
- apply(holds_local _(memory s) (memory t));[intros a C;apply W;right;right;exact C|exact Values].
Qed.

Lemma YfyB {F}(s t:state 64 F)ws bs lo hi hp item:
Ya2E s ws bs lo hi ->YbR s hp ws item ->
(forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->memory t a<>memory s a ->
exists b len,YV item b len /\YA b len a) ->
Ya2E t ws bs lo hi.
Proof.
intros Forest(_ & (_ & Slot) & _ & Span & Ready)Writes.
unfold Yj in Slot.
pose proof Forest as(tab & bound & kinds & live & child & T & Gap & _).
rewrite Slot in T;injection T as <-.
apply(Yrp s t ws bs lo hi _ Forest Slot Span).
intros a L U;apply NNPP;intro Bad.
destruct(Writes a L ltac:(lia)Bad)as(b & len & Seg & C).
pose proof(Ytb s hp item Ready b len Seg).
unfold YA in C;lia.
Qed.
End Qos.

Module Qa24.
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
Import QaB Qa4i QT QU QaM Qat QXN QJ Qac Qasv Qbs QN Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Local Abbreviation hit := (If(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0)))(panLang.Return(panLang.Load(Comb[One;One;One;One])(RField 1(Var Local(strlit "v")))))Skip:prog 64).
Local Abbreviation lookup := (Call(Some(Some(Local,strlit "v"),None))(strlit "stor_lookup")
[panLang.Load One(Op Add[Var Global(strlit "bs");Const(n2w 32)]);Var Local(strlit "addr");Var Local(strlit "key")]:prog 64).
Local Abbreviation miss := (Seq record_call Yck).

Local Abbreviation original:=(Yh guestFn_get_storage_original).
Local Abbreviation created_hit:=(If(Cmp NotEqual(Var Local(strlit "created"))(Const(n2w 0)))
(panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0);Const(n2w 0)]))Skip:prog 64).
Definition YjWq:=match original with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.

Lemma Yldp {F} root(start s t:state 64 F)tail val:
reached root start(Seq created_hit tail)s ->evaluate(Seq created_hit tail,s)=(Some(panSem.Return val),t) ->
Yl t=Yl s \/ (reached root start tail s /\evaluate(tail,s)=(Some(panSem.Return val),t)).
Proof.
intros P Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s(Cmp NotEqual(Var Local(strlit "created"))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval s _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;now left.
- right;split;[eapply reached_child;[exact P|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]|exact Tail].
Qed.

Theorem YYe {F} root(start s t:state 64 F)addr val:
reached root start original s ->code s=Yi ->Ya s(strlit "addr")addr ->
evaluate(original,s)=(Some(panSem.Return val),t) ->
Yl t=Yl s \/exists en fin before last rv,
reached root start(Yh guestFn_record_pre_state_read)en /\Yl en=Yl s /\Ya en(strlit "addr")addr /\
evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
Yl before=Yl fin /\Ya before(strlit "addr")addr /\
reached root start Yck before /\evaluate(Yck,before)=(Some(panSem.Return val),last) /\Yl t=Yl last.
Proof.
intros At C Key Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & p & ls & rt & v & mid & last & A & L & Get & Tail & ->).
destruct(YAU _ _ _ _ _ _ _ _ _ _ At Run)as(vs1 & b1 & ls1 & rt1 & v1 & mid1 & last1 & A1 & L1 & ReachEntry & Get1 & Post & Tail1).
rewrite A in A1;injection A1 as <-;rewrite L in L1;injection L1 as <- <- <-;rewrite Get in Get1;injection Get1 as <- <-.
rewrite C in L.
pose proof(ProofBatch0063.Qasv.Yate(strlit "htab_has")eq_refl vs p ls rt L
(set_locals ls(dec_clock s))mid(Some(panSem.Return v))C Get)as First.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
destruct(Yldp root start after last YjWq val Post Tail)as[Same|(Visit0 & More)].
{ left;exact(eq_trans Same First). }
assert(C0:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
destruct(Ya8 _ _ _ _ _ _ _ _ More)as(va & pa & la & ra & value & ma & final & Aa & La & Read & Rest & ->).
destruct(YAU _ _ _ _ _ _ _ _ _ _ Visit0 More)as(vb & pb & lb & rb & vb1 & mb & final1 & Ab & Lb & _ & Read1 & Visit1 & Rest1).
rewrite Aa in Ab;injection Ab as <-;rewrite La in Lb;injection Lb as <- <- <-;rewrite Read in Read1;injection Read1 as <- <-.
assert(D:FLOOKUP Yi(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(Yh guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C0 D La)as ->.
lazymatch type of Rest with evaluate(_,?st)=_=>set(step:=st)in * end.
assert(K2:Ya step(strlit "addr")addr)by(unfold step,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Frame2:Yl step=Yl s)by exact(eq_trans(YbQX(set_locals la(dec_clock after))ma value C0 Read)First).
destruct(Ye8I root start step final miss val Visit1 Rest)as[Same|(SeqVisit & Miss)].
{ left;exact(eq_trans Same Frame2). }
assert(Ca:code step=Yi)by(change(code ma=Yi);rewrite(evaluate_code_invariant _ _ _ _ Read);exact C0).
destruct(YaB record_call _ _ _ _ eq_refl Miss)as(before & Mark & End).
assert(Visit:reached root start Yck before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(YcW step before None _ _ Mark)as(pc & l & sh & rv & fin & (vs' & Args & Lookup & Tick) & Body & Exit & Loc).
assert(Enter:QJ.entry_call step(strlit "record_pre_state_read") [Var Local(strlit "addr")]pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K2 in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,final,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame2|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold Ya;rewrite Loc;exact K2|auto]]]]].
Qed.
End Qa24.

Module QcGA.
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
Import Q9R Qtj QaLN Qas QbN8 QaOF QNA Qan Qp7 QZ QaD QN Qaq QfG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yfbd {F}(head s:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L hp:
let builder:=BuilderKeyBuffer buf in
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L ->
Yo s hp ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->
forall b len,YaEx s bs pl rows n bo arr tx log builder msg fence first L b len ->
88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\(forall a,YA b len a ->w2n pl<=w2n a).
Proof.
intros builder Gs Rs H Sponge PL BL After O BA b len I.
pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(h & old & fresh & warm & P & Al & Limit & BT & TF & FM & MF & FH & _).
unfold Yo in P;rewrite H in P;injection P as <-.
assert(Pl88:88<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;lia).
assert(J:24<=YH)by(vm_compute;discriminate).
assert(Bo:w2n bo+72<=w2n hp).
{ pose proof(Yds3 s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1(proj1 Gs))H(bo+n2w 64)%w ltac:(unfold YgB;cbn[List.In];tauto))as B.
rewrite Yq in B by(pose proof(w2n_lt arr);lia);lia. }
destruct I as[[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & Live & Sg)]]]]|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
try solve[unfold YA;repeat split;intros;lia].
destruct Live as(q & os & fs & ws & Data).
destruct(Ycrx s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H
ltac:(left;exists q,os,fs,ws,L;exact Data)Sg)as(Lb & Sz & Hi).
split;[exact Lb|split;[exact Sz|split;[exact Hi|]]].
intros a C.
assert(Fp:Yazn s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ do 4 right;exists r,b,len;split;[left;exists q,os,fs,ws,L;exact Data|auto]. }
pose proof(Yb9y s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia)Fp)as B;lia.
Qed.
End QcGA.

Module QcGB.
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
Import QjB Q8u QaLN QzN Qqa QdL Qaq Qar Qaz Qad Qae QcX.
Open Scope N_scope.

 
Definition YcCH {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L kb b len:=
YaEx s bs pl rows n bo arr tx log builder msg fence first L b len \/
(b=YE bs /\len=64) \/ (b=kb /\len=32).

Lemma YgU5 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L kb ws item:
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence L item ->
Yat(YcCH s bs pl rows n bo arr tx log builder msg fence first L kb)item.
Proof.
intros C G b len c k[I|[(-> & ->)|(-> & ->)]]Seg.
- exact(Y9i s bs pl rows n bo arr tx log builder msg fence first L ws item kb C G b len c k I Seg).
- destruct(proj1(proj2 C)c k(or_intror Seg));[right|left];assumption.
- destruct(proj1(proj2(proj2 C))c k(or_intror Seg));[right|left];assumption.
Qed.

Theorem YkL2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first L kb ws item hp:
let X:=YcCH s bs pl rows n bo arr tx log builder msg fence first L kb in
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YtL s bs pl rows n bo arr tx log builder msg fence first L ->
Yo s hp ->(forall stop,Yo t stop ->aligned 3 stop) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(exists stop next,Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\
YbR t stop ws next /\Yat X next /\
forall b len a,YaEx s bs pl rows n bo arr tx log builder msg fence first L b len ->
YA b len a ->memory t a=memory s a) ->
exists next,YbB t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence L next.
Proof.
intros X((h & _ & _ & _ & Low & _) & Key & Kb & hq & old & fresh & warm & Lay & Sep)
Ext H Al Bs Ts D B(stop & next & P & Span & Ready & Away & Keep).
pose proof(Yc7 s hp hq H(proj1 Lay))as E;subst hq.
assert(Own:forall r,List.In r(L++(old++fresh)++warm) ->forall b len,YV r b len ->YaEx s bs pl rows n bo arr tx log builder msg fence first L b len).
{ intros r I b len Sg;left;do 4 right;exists r;split;[exists hp,old,fresh,warm;exact(conj Lay(conj Ext I))|exact Sg]. }
exists next;split.
- split;[exists stop;exact(conj P(conj(Al stop P)(conj(proj2 Span)(conj Low Ready))))|].
split.
+ intros b len[Ws|Sg];[apply Key;now left|].
destruct(Away _ _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))Sg);[right|left];assumption.
+ split.
* intros b len[Ws|Sg];[apply Kb;now left|].
destruct(Away _ _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))Sg);[right|left];assumption.
* exists stop,old,fresh,warm;split.
-- apply(Yqk s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay P(Al stop P)Span Bs Ts D B).
intros a[C|[C|[C|(r & b & len & I & Sg & C)]]].
++ apply(Keep bs 80 a);[left;left;auto|exact C].
++ apply(Keep tx 72 a);[left;right;left;auto|exact C].
++ apply(Keep msg 176 a);[left;right;right;left;auto|exact C].
++ exact(Keep b len a(Own r(in_or_app _ _ _(or_intror I))b len Sg)C).
-- intros r I c k b len[Ws|Sg]Rw;[apply(Sep r I c k b len);[now left|exact Rw]|].
destruct(Away b len c k(or_introl(Own r(in_or_app _ _ _(or_intror I))b len Rw))Sg);[right|left];assumption.
- intros b len c k Part Sg;apply(Away b len c k);[|exact Sg].
destruct Part as[A|[A|[A|[A|[A|[A|[A|(r & I & Rw)]]]]]]];try solve[left;unfold YaEx;tauto].
left;exact(Own r(in_or_app _ _ _(or_introl I))b len Rw).
Qed.
End QcGB.

Module QbOC.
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
Import QT QmM QJ Qac Qaff QN Qa3 Qanc QbaI QbaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation empty_hit:=(If(Cmp NotEqual(Var Local(strlit "eq"))(Const(n2w 0)))
(panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0);Const(n2w 0)]))Skip:prog 64).


Lemma Yldl {F} root(start s t:state 64 F)tail val:
reached root start(Seq empty_hit tail)s ->evaluate(Seq empty_hit tail,s)=(Some(panSem.Return val),t) ->
Yl t=Yl s \/ (reached root start tail s /\evaluate(tail,s)=(Some(panSem.Return val),t)).
Proof.
intros P Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s(Cmp NotEqual(Var Local(strlit "eq"))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval s _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;now left.
- right;split;[eapply reached_child;[exact P|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]|exact Tail].
Qed.


Definition YSM:=match Yxk with
| DecCall _ _ _ _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _ q)))=>q
| _=>Skip end.
Local Abbreviation trie_call:=(DecCall(strlit "node")One(strlit "ws_storage_trie")[Var Local(strlit "root")]YSM).

Theorem YcEj {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(Yxk,s)=(Some(panSem.Return ret),t) ->
exists x z v,reached Yxk s Yaez x /\Yl x=Yl s /\
evaluate(Yaez,x)=(Some(panSem.Return v),z) /\
(Yl t=Yl z \/exists e y u last out,
reached Yxk s Yvb e /\Yl e=Yl z /\
evaluate(Yvb,e)=(Some(panSem.Return out),y) /\
reached Yxk s YSM u /\Yl u=Yl y /\
evaluate(YSM,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last).
Proof.
intros C Run.
destruct(Y8W _ _ _ _ _ s t ret Run)as(b & ls & rt & v & z & last & En & Get & Edge & Tail & ->).
assert(Decl:exists ps sh,FLOOKUP Yi(strlit "ws_storage_root_of")=Some(ps,(Yaez,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct Decl as(ps & sh & D).
pose proof En as(vs & _ & L & _);unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exists(set_locals ls(dec_clock s)),z,v;split;[eapply reached_child;[apply reached_root|eapply bound_run;exact En]|].
split;[reflexivity|split;[exact Get|]].
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in * end.
assert(Cm:code m=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
destruct(Y8W _ _ _ _ _ m last ret Tail)as(b2 & ls2 & rt2 & ev & mid & fin & En2 & Eq & Edge2 & Tail2 & ->).
assert(Dec:exists ps sh,FLOOKUP Yi(strlit "memeq")=Some(ps,(Yh guestFn_memeq,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct Dec as(ps2 & sh2 & D2).
pose proof En2 as(vs2 & _ & L2 & _);unfold lookup_code in L2;rewrite Cm,D2 in L2;destruct(_ && _)%bool in L2;[injection L2 as <- _ _|discriminate L2].
pose proof(YZc(set_locals ls2(dec_clock m))mid _ Cm Eq)as Frame.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(Path:reached Yxk s(Seq empty_hit trie_call)u).
{ eapply reached_child;[eapply reached_child;[apply reached_root|exact(YwQ _ _ _ _ Edge)]|exact(YwQ _ _ _ _ Edge2)]. }
destruct(Yldl _ _ u fin trie_call ret Path Tail2)as[Same|(At & More)].
- left;exact(eq_trans Same Frame).
- right.
destruct(Y8W _ _ _ _ _ u fin ret More)as(b3 & ls3 & rt3 & out & y & done_ & En3 & Read & Edge3 & End & ->).
assert(Cu:code u=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Eq);exact Cm).
pose proof En3 as(vs3 & _ & L3 & _);unfold lookup_code in L3;rewrite Cu,cache_decl in L3;destruct(_ && _)%bool in L3;[injection L3 as <- _ _|discriminate L3].
lazymatch type of End with evaluate(_,?st)=_=>exists(set_locals ls3(dec_clock u)),y,st,done_,out end.
split;[eapply reached_child;[exact At|eapply bound_run;exact En3]|].
split;[exact Frame|split;[exact Read|split;[exact(reached_child _ _ _ _ _ _ At(YwQ _ _ _ _ Edge3))|]]].
exact(conj eq_refl(conj End eq_refl)).
Qed.
End QbOC.

Module Qds1.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qxk QJ6 QaC Qdw QaQs Qav Qfk Qa0 QbY Qan Qae Qad QJ Qaf Qat QaB QaY QaJ QQ QN QT Qah Qmd QcrR QaM Qjb Qam Qbd Qc0 QU.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Definition Yf1b:=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)](Seq YI0 Skip).
Definition YcGu:=DecCall(strlit "mark")One(strlit "heap_mark")[]Yf1b.
Local Definition Yhux:=Eval vm_compute in grow_preparation 12[strlit "keccak256"].
Local Definition YflZ f:=existsb(fun k=>bool_decide(f=k))Yhux.
Local Example hash_keeps_heap_checked:
forallb(Qah.entry_ok(strlit "heap_ptr")YflZ)(functions guestAst)=true /\
keeps_key(strlit "heap_ptr")YflZ YI0=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example account_hash_decl:
FLOOKUP Yi(strlit "keccak256")=
Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yt1,One)).
Proof. vm_compute;reflexivity. Qed.

Local Lemma Yhuy {F}(s t:state 64 F):
code s=Yi ->evaluate(YI0,s)=(None,t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr").
Proof.
intros C E.
exact(Yao _ _(proj1 hash_keeps_heap_checked) (YI0,s)C
(proj2 hash_keeps_heap_checked)_ _ E).
Qed.

Theorem YhuK {F}(s t:state 64 F)hp:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
YbY s Yc3 Yc2 YF ->
evaluate(YcGu,s)=(None,t) ->
Yo t(Yaa hp(n2w 32)) /\w2n hp+32<=w2n(Yaa hp(n2w 32))<=w2n Yy /\
forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Heap Limit Scratch Run.
destruct(Yhj _ _ _ _ _ s t Run)
as(args & body & ls & shape & val & mid & last & Args & Look & Mark & Tail & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)YM5 Look)as ->.
assert(MarkValue:eval(set_locals ls(dec_clock s))(Var Global(strlit "heap_ptr"))=Some(ValWord hp))
by exact Heap.
destruct(Yly _ _ _ _ _ MarkValue Mark)as(-> & ->).
lazymatch type of Tail with evaluate(_,?u)=_=>set(alloc_entry:=u)in * end.
unfold Yf1b in Tail.
destruct(Yhj _ _ _ _ _ _ _ Tail)
as(vs & alloc & locals_alloc & rt & dst & allocated & after_hash & Actual & Lookup & Alloc & HashThenSkip & ->).
destruct(Ya3 _ _ _ _ HashThenSkip)as(hashed & Hash & SkipRun).
rewrite evaluate_eqn in SkipRun;injection SkipRun as <-.
change(Some[ValWord(n2w 32)]=Some vs)in Actual;injection Actual as <-.
unfold lookup_code in Lookup;change(code alloc_entry)with(code s)in Lookup.
rewrite(proj1 M),Yet in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Alloc with evaluate(_,?u)=_=>set(allocator:=u)in * end.
destruct(YdK allocator allocated(n2w 32)dst(proj1 M)eq_refl Alloc)
as(base & Base & Room & Top & -> & Mem & G).
change(Yo s base)in Base;unfold Yo in Heap,Base;rewrite Heap in Base;injection Base as <-.
lazymatch type of Hash with evaluate(_,?u)=_=>set(hash_entry:=u)in * end.
assert(Ch:code hash_entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M)).
assert(Out:Ya hash_entry(strlit "h")hp)by apply YaS.
assert(Sh:YbY hash_entry Yc3 Yc2 YF).
{ unfold YbY in *;change(globals hash_entry)with(globals allocated).
rewrite G,!FLOOKUP_UPDATE;exact Scratch. }
destruct(YbI _ _ _ _ _ Hash Logic.I)
as(values & digest & formals & result_shape & ret & fin & HArgs & HLook & Call & _ & ->).
pose proof HLook as EntryLook.
pose proof(Yai _ _ _ _ _ _ _ _ _ Ch account_hash_decl HLook)as ->.
assert(Entry:QJ.entry_call hash_entry(strlit "keccak256")(YeW3(strlit "addr")20)Yt1 formals result_shape).
{ exists values;split;[exact HArgs|split;[exact EntryLook|exact(YkY _ _ _ _ Hash)]]. }
pose proof(Yhuy hash_entry _ Ch Hash)as KeepsHeap.
split.
- change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w 32)))).
change(FLOOKUP(globals fin)(strlit "heap_ptr")=FLOOKUP(globals allocated)(strlit "heap_ptr"))in KeepsHeap.
rewrite KeepsHeap,G,FLOOKUP_UPDATE;reflexivity.
- split;[exact(conj(Room Limit)Top)|].
intros a Above Below.
change(memory fin a=memory s a).
assert(Len:20<2^64)by(change(20<18446744073709551616);lia).
assert(Fits:w2n hp+32<=w2n Yy).
{ specialize(Room Limit);change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Room;lia. }
pose proof(Yc39 hash_entry fin(strlit "addr")20 hp a formals result_shape ret
Ch Len Out Below Fits Above Sh Entry Call)as Kept.
change(memory fin a=memory allocated a)in Kept.
exact(eq_trans Kept(f_equal(fun m=>m a)Mem)).
Qed.

Local Definition Yhu3:=
Eval vm_compute in grow_preparation 12[strlit "heap_mark";strlit "alloc";strlit "keccak256"].
Local Definition Yfmi f:=existsb(fun k=>bool_decide(f=k))Yhu3.

Local Example prefix_key_checks k:
k=strlit "ws" \/k=strlit "mpt_nib_scratch" ->
forallb(Qah.entry_ok k Yfmi)(functions guestAst)=true /\
keeps_key k Yfmi YcGu=true.
Proof. intros[->| ->];vm_compute;split;reflexivity. Qed.

Theorem Yfmh {F}(s t:state 64 F)k:
k=strlit "ws" \/k=strlit "mpt_nib_scratch" ->
code s=Yi ->evaluate(YcGu,s)=(None,t) ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros K C Run;destruct(prefix_key_checks k K)as(Closed & Rule).
exact(Yao k _ Closed(YcGu,s)C Rule _ _ Run).
Qed.
End Qds1.

Module QaRU.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.

Import panLang.
Import panSem panProps.
Import QaGS QwB Qnk Qou Qtq Qm2 QU QaL.

Open Scope N_scope.

Local Lemma YfUW {F}(s:state 64 F)node off w:
Ya s(strlit "node")node ->
eval s(Yaud off)=Some(ValWord w) ->
memory s(node+n2w off)%w=panSem.Word w.
Proof.
intros N Read.
destruct(YarT _ _ _ Read)as(addr & Value & _ & Word).
unfold Yddn in Value;cbn[eval extra.OPT_MMAP]in Value;rewrite N in Value.
change(Some(ValWord(node+(n2w off+n2w 0))%w)=Some(ValWord addr))in Value.
rewrite(proj1 WORD_ADD_0)in Value;injection Value as <-;exact Word.
Qed.

Lemma Yhkq {F}(s:state 64 F)kinds live node tag:
holds(Yli kinds live)(memory s) ->live node ->
Ya s(strlit "node")node ->
eval s(Yaud 0)=Some(ValWord tag) ->
tag=YnA(kinds node).
Proof.
intros Graph Live N Read.
pose proof(YfUW s node 0 tag N Read)as Value.
rewrite(proj1 WORD_ADD_0)in Value.
destruct(Graph node Live)as(Tag & _);rewrite Value in Tag;exact Tag.
Qed.

Lemma YlDf {F}(s:state 64 F)kinds live node child:
holds(Yli kinds live)(memory s) ->live node ->kinds node=extension_block ->
Ya s(strlit "node")node ->
eval s(Yaud 48)=Some(ValWord child) ->
Ygq live child.
Proof.
intros Graph Live Kind N Read.
pose proof(YfUW s node 48 child N Read)as Value.
destruct(Graph node Live)as(_ & Edges);rewrite Kind in Edges.
cbn[YGP]in Edges;rewrite Value in Edges;exact Edges.
Qed.

Definition YffI:exp 64:=Op asm.Add[Var Local(strlit "nibs");Var Local(strlit "pos")].
Definition YcEk:exp 64:=LoadByte YffI.
Definition YffH:exp 64:=
Op asm.Add[Var Local(strlit "node");Const(n2w 32);
Panop Mul[YcEk;Const(n2w 8)]].
Definition Yhkn:exp 64:=panLang.Load One YffH.

Lemma YlDc {F}(s:state 64 F)node digit:
Ya s(strlit "node")node ->
eval s YcEk=Some(ValWord digit) ->
eval s YffH=Some(ValWord(Qtq.slot_address node(w2n digit))).
Proof.
intros N Byte.
unfold YffH;remember YcEk as YO3 in *;cbn[eval extra.OPT_MMAP];rewrite N,Byte.
change(Some(ValWord(node+(n2w 32+(digit*n2w 8+n2w 0)))%w)=
Some(ValWord(Qtq.slot_address node(w2n digit)))).
unfold Qtq.slot_address.
rewrite(proj1 WORD_ADD_0),<-(n2w_w2n digit)at 1.
rewrite word_mul_n2w,word_add_n2w;reflexivity.
Qed.

Lemma YlDd {F}(s:state 64 F)kinds live node digit child:
holds(Yli kinds live)(memory s) ->live node ->kinds node=branch_block ->
Ya s(strlit "node")node ->
eval s YcEk=Some(ValWord digit) ->w2n digit<16 ->
eval s Yhkn=Some(ValWord child) ->
Ygq live child.
Proof.
intros Graph Live Kind N Byte Bound Read.
destruct(YarT _ _ _ Read)as(addr & A & _ & Cell).
rewrite(YlDc s node digit N Byte)in A;injection A as <-.
destruct(Graph node Live)as(_ & Edges);rewrite Kind in Edges.
specialize(Edges(w2n digit)Bound);unfold YmR in Edges;rewrite Cell in Edges;exact Edges.
Qed.

Import QTn Qxy.
Lemma YlDe {F}(s:state 64 F)nibs pos len:
Ya s(strlit "nibs")nibs ->Ya s(strlit "pos")pos ->
Yx4 s nibs len ->w2n pos<len ->
exists digit,eval s YcEk=Some(ValWord digit) /\w2n digit<16.
Proof.
intros N P Prefix In.
destruct(Ybzd s(nibs+pos)%w ltac:(rewrite <-(n2w_w2n pos);exact(Prefix(w2n pos)In)))
as(i & Bound & Read).
assert(A:eval s YffI=Some(ValWord(nibs+pos)%w)).
{ unfold YffI;cbn[eval extra.OPT_MMAP];rewrite N,P.
change(Some(ValWord(nibs+(pos+n2w 0))%w)=Some(ValWord(nibs+pos)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
exists(n2w i);split.
- unfold YcEk;cbn[eval];rewrite A;exact Read.
- rewrite w2n_n2w,N.mod_small;[exact Bound|change(dimword 64)with 18446744073709551616;lia].
Qed.
End QaRU.

Module QaSA.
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
Import QaGS QaRU QwB Qnk QaL Qxy Qbd QU QT QN QaY QaC QpH Q1f QaNg QcJ QbN Qac QmM QaP QZ.

Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YbRY:prog 64:=
match Ya01 with Dec _ _ _(Seq lp _)=>lp|_=>panLang.Skip end.
Definition YbRX:prog 64:=
match YbRY with While _ p=>p|_=>panLang.Skip end.
Definition YbRZ:exp 64:=
Cmp NotEqual(Var Local(strlit "node")) (Const(n2w 0)).
Example trie_walk_loop_checked:YbRY=While YbRZ YbRX.
Proof. reflexivity. Qed.

Definition Ya1i {F}(s:state 64 F)live nibs len:Prop:=
exists node pos,Ya s(strlit "node")node /\Ygq live node /\
Ya s(strlit "pos")pos /\w2n pos<=w2n len /\
Ya s(strlit "nibs")nibs /\Ya s(strlit "nlen")len.

Local Lemma YdIa {F}(s t:state 64 F)g pat:
ends_path pat=true ->evaluate(If g pat panLang.Skip,s)=(None,t) ->
eval s g=Some(ValWord(n2w 0)) /\t=s.
Proof.
intros End Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:Eval;try discriminate Run.
destruct(negb _)eqn:Take.
- exfalso;exact(Y5r pat End s t Run).
- apply Bool.negb_false_iff in Take;apply bool_decide_spec in Take;subst w.
rewrite evaluate_eqn in Run;injection Run as <-;auto.
Qed.

Local Lemma YcPE {F}(s:state 64 F)nm v lit op:
Ya s nm v ->
eval s(Cmp op(Var Local nm)(Const lit))=
Some(ValWord(if word_cmp op v lit then n2w 1 else n2w 0)).
Proof. intro Word;cbn[eval];rewrite Word;reflexivity. Qed.

Local Lemma Yhnb {F}(s t:state 64 F)e:
evaluate(Assign Local(strlit "node")e,s)=(None,t) ->
exists v,eval s e=Some v /\t=set_var(strlit "node")v s.
Proof. intro E;destruct(YcU _ _ _ _ E)as(v & A & ->);exists v;auto. Qed.

Local Lemma Yf8A {F} g yes no(s:state 64 F):
eval s g=Some(ValWord(n2w 1)) ->evaluate(If g yes no,s)=evaluate(yes,s).
Proof. intro G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;try rewrite fix_clock_evaluate;reflexivity. Qed.

Local Example walk_memeq_declaration:
FLOOKUP Yi(strlit "memeq")=
Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],
(Yh guestFn_memeq,One)).
Proof. vm_compute;reflexivity. Qed.

Local Lemma YiHp {F}(s t:state 64 F)arguments tail:
code s=Yi ->
evaluate(DecCall(strlit "eq2")One(strlit "memeq")arguments tail,s)=(None,t) ->
exists entry value last,
code entry=Yi /\Yl entry=Yl s /\
locals entry=locals s |+ (strlit "eq2",value) /\
evaluate(tail,entry)=(None,last) /\t=YcP s last(strlit "eq2").
Proof.
intros Code Run.
destruct(Yhj _ _ _ _ _ _ _ Run)
as(args & body & ls & shape & value & compared & last & _ & Lookup & Compare & Tail & ->).
unfold lookup_code in Lookup;rewrite Code,walk_memeq_declaration in Lookup.
destruct(_ && _)%bool;[injection Lookup as <- <- <-|discriminate Lookup].
set(entry:=set_var(strlit "eq2")value(set_locals(locals s)compared))in *.
lazymatch type of Compare with evaluate(_,?input)=_=>
pose proof(YZc input compared _ Code Compare)as Frame end.
exists entry,value,last;repeat split;try reflexivity.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Compare)Code).
- exact Frame.
- exact Tail.
Qed.

Definition Yhko:prog 64:=
match YbRX with Dec _ _ _(Seq _(Seq _(If _ _ p)))=>p
| _=>panLang.Skip end.

Theorem YjPj {F}(s t:state 64 F)kinds live node nibs pos len:
holds(Yli kinds live)(memory s) ->live node ->kinds node=branch_block ->
Ya s(strlit "node")node ->Ya s(strlit "pos")pos ->w2n pos<=w2n len ->
Ya s(strlit "nibs")nibs ->Ya s(strlit "nlen")len ->
Yx4 s nibs(w2n len) ->
evaluate(Yhko,s)=(None,t) ->Ya1i t live nibs len.
Proof.
intros Graph Live Kind N P Range Nibs Len Key Run.
destruct(Ya3 _ _ _ _ Run)as(u & AtEnd & Body).
lazymatch type of AtEnd with evaluate(If ?g ?pat _,_)=_=>
destruct(YdIa s u g pat eq_refl AtEnd)as(Guard & ->)end.
assert(Within:w2n pos<w2n len).
{ cbn[eval]in Guard;rewrite P,Len in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(pos=len))eqn:Equal;[discriminate Guard|].
destruct(N.eq_dec(w2n pos)(w2n len))as[Eq|Ne];[|lia].
assert(W:pos=len)by(rewrite <-(n2w_w2n pos),<-(n2w_w2n len),Eq;reflexivity).
pose proof(proj2(bool_decide_spec _)W)as Yes;congruence. }
destruct(Ya3 _ _ _ _ Body)as(u & AssignChild & Increment).
change(evaluate(Assign Local(strlit "node")Yhkn,s)=(None,u))in AssignChild.
destruct(Yhnb _ _ _ AssignChild)as(v & Read & ->).
destruct(Yhm _ _ _ Read)as(child & ->).
destruct(YlDe s nibs pos(w2n len)Nibs P Key Within)as(digit & D & B).
pose proof(YlDd s kinds live node digit child Graph Live Kind N D B Read)as Child.
destruct(YcU _ _ _ _ Increment)as(v & R & ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in R;rewrite FLOOKUP_UPDATE,P in R.
change(Some(ValWord(pos+(n2w 1+n2w 0))%w)=Some v)in R.
rewrite(proj1 WORD_ADD_0)in R;injection R as <-.
exists child,(pos+n2w 1)%w;repeat split;try assumption;
try(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity).
rewrite Yq;pose proof(w2n_lt len);lia.
Qed.

Definition YffJ:prog 64:=
match YbRX with Dec _ _ _(Seq _(Seq _(If _ p _)))=>p
| _=>panLang.Skip end.

Local Lemma YfhD {F}(s t:state 64 F)live nibs len key:
key<>strlit "node" ->key<>strlit "pos" ->key<>strlit "nibs" ->key<>strlit "nlen" ->
Ya1i t live nibs len ->Ya1i(YcP s t key)live nibs len.
Proof.
intros Dn Dp Db Dl(node & pos & Hn & L & Hp & R & Hb & Hl).
exists node,pos;repeat split;try assumption;apply YcI;assumption.
Qed.

Theorem YjPk {F}(s t:state 64 F)kinds live node nibs pos len:
code s=Yi ->
holds(Yli kinds live)(memory s) ->live node ->kinds node=extension_block ->
Ya s(strlit "node")node ->Ya s(strlit "pos")pos ->w2n pos<=w2n len ->
Ya s(strlit "nibs")nibs ->Ya s(strlit "nlen")len ->
evaluate(YffJ,s)=(None,t) ->Ya1i t live nibs len.
Proof.
intros Code Graph Live Kind N P Range Nibs Len Run.
destruct(YdH _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
destruct(Yhm _ _ _ Read)as(sl & ->).
set(entry:=set_var(strlit "sl")(ValWord sl)s)in *.
destruct(Ya3 _ _ _ _ Tail)as(at_call & Guard & Compare).
lazymatch type of Guard with evaluate(If ?g ?pat _,_)=_=>
destruct(YdIa entry at_call g pat eq_refl Guard)as(Test & ->)end.
assert(S:Ya entry(strlit "sl")sl)by apply YaS.
assert(P0:Ya entry(strlit "pos")pos)by(apply Yav;[discriminate|exact P]).
assert(L0:Ya entry(strlit "nlen")len)by(apply Yav;[discriminate|exact Len]).
assert(Within:w2n sl<=w2n len-w2n pos).
{ cbn[eval extra.OPT_MMAP]in Test;rewrite S,P0,L0 in Test.
assert(Diff:w2n(len-pos)%w=w2n len-w2n pos)
by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact Range]).
change(Some(ValWord(if((len-pos)<+sl)%w then(n2w 1:word 64)else n2w 0))=Some(ValWord(n2w 0)))in Test.
rewrite word_lo_w2n in Test;destruct(w2n(len-pos)%w<?w2n sl)eqn:Bound in Test;[discriminate Test|].
apply N.ltb_ge in Bound;rewrite Diff in Bound;exact Bound. }
destruct(YiHp entry u _ _ Code Compare)
as(checked & cmp & final & _ & Frame & Loc & Rest & ->).
destruct(Ya3 _ _ _ _ Rest)as(next & Check & Updates).
lazymatch type of Check with evaluate(If ?g ?pat _,_)=_=>
destruct(YdIa checked next g pat eq_refl Check)as(_ & ->)end.
assert(Old:forall k w,k<>strlit "eq2" ->Ya entry k w ->Ya checked k w).
{ intros k w Diff W;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Sc:Ya checked(strlit "sl")sl)by(apply Old;[discriminate|exact S]).
assert(Pc:Ya checked(strlit "pos")pos)by(apply Old;[discriminate|exact P0]).
assert(Nc:Ya checked(strlit "node")node)
by(apply Old;[discriminate|apply Yav;[discriminate|exact N]]).
assert(Bc:Ya checked(strlit "nibs")nibs)
by(apply Old;[discriminate|apply Yav;[discriminate|exact Nibs]]).
assert(Lc:Ya checked(strlit "nlen")len)by(apply Old;[discriminate|exact L0]).
destruct(Ya3 _ _ _ _ Updates)as(moved & Advance & MoveNode).
destruct(YcU _ _ _ _ Advance)as(v & New & ->).
cbn[eval extra.OPT_MMAP]in New;rewrite Pc,Sc in New.
change(Some(ValWord(pos+(sl+n2w 0))%w)=Some v)in New.
rewrite(proj1 WORD_ADD_0)in New;injection New as <-.
destruct(Yhnb _ _ _ MoveNode)as(v & Next & ->).
destruct(Yhm _ _ _ Next)as(child & ->).
set(middle:=set_var(strlit "pos")(ValWord(pos+sl)%w)checked)in *.
assert(NodeMiddle:Ya middle(strlit "node")node)by(apply Yav;[discriminate|exact Nc]).
assert(GraphMiddle:holds(Yli kinds live)(memory middle)).
{ change(holds(Yli kinds live)(memory(Yl checked))).
rewrite Frame;exact Graph. }
pose proof(YlDf middle kinds live node child GraphMiddle Live Kind NodeMiddle Next)as Child.
set(inner_done:=set_var(strlit "node")(ValWord child)middle).
refine(YfhD s(YcP entry inner_done(strlit "eq2"))live nibs len(strlit "sl")
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)_).
refine(YfhD entry inner_done live nibs len(strlit "eq2")
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)_).
unfold inner_done.
exists child,(pos+sl)%w.
split;[apply YaS|split;[exact Child|]].
split;[apply Yav;[discriminate|apply YaS]|].
split.
- unfold word_add;rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt len);lia.
- split.
+ apply Yav;[discriminate|apply Yav;[discriminate|exact Bc]].
+ apply Yav;[discriminate|apply Yav;[discriminate|exact Lc]].
Qed.

Lemma Yhkp {F}(s:state 64 F)node:
Ya s(strlit "node")node ->
eval s YbRZ=Some(ValWord(if bool_decide(node=n2w 0)then n2w 0 else n2w 1)).
Proof.
intro N;unfold YbRZ;rewrite(YcPE _ _ _ _ _ N).
cbn[word_cmp];destruct(bool_decide _);reflexivity.
Qed.

Theorem YgsT {F}(s t:state 64 F)kinds live nibs len w:
code s=Yi ->
holds(Yli kinds live)(memory s) ->Yx4 s nibs(w2n len) ->
Ya1i s live nibs len ->
eval s YbRZ=Some(ValWord w) ->w<>n2w 0 ->
evaluate(YbRX,s)=(None,t) ->Ya1i t live nibs len.
Proof.
intros Code Graph Key(node & pos & N & Live & P & Range & Nibs & Len)Guard Active Run.
assert(Nonzero:node<>n2w 0).
{ intro Z;subst node;rewrite(Yhkp _ _ N)in Guard.
injection Guard as <-;contradiction. }
destruct Live as[Bad|Live];[contradiction|].
destruct(YdH _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
destruct(Yhm _ _ _ Read)as(tag & ->).
pose proof(Yhkq s kinds live node tag Graph Live N Read)as Tag.
set(checked:=set_var(strlit "k")(ValWord tag)s)in *.
destruct(Ya3 _ _ _ _ Tail)as(Ydii & GuardHash & Choose).
assert(CodeK:code checked=Yi)by exact Code.
pose proof(YMq _ _ checked Ydii CodeK GuardHash)as ->.
assert(K:Ya checked(strlit "k")tag)by apply YaS.
assert(NotHash:tag<>n2w 0).
{ intro Zero;rewrite Zero in K.
lazymatch type of GuardHash with evaluate(If ?g ?ok ?bad,checked)=_ =>
assert(Yes:eval checked g=Some(ValWord(n2w 1)))by
(rewrite(YcPE _ _ _ _ _ K);reflexivity);
rewrite(Yf8A g ok bad checked Yes)in GuardHash end.
exact(Y8e _ _ _ _ CodeK GuardHash I). }
destruct(Ya3 _ _ _ _ Choose)as(at_child & GuardLeaf & Move).
lazymatch type of GuardLeaf with evaluate(If ?g ?pat _,_)=_ =>
destruct(YdIa checked at_child g pat eq_refl GuardLeaf)as(Miss & ->)end.
assert(NotLeaf:tag<>n2w 1).
{ intro OneTag;rewrite OneTag in K.
change(eval checked(Cmp Equal(Var Local(strlit "k"))(Const(n2w 1)))=Some(ValWord(n2w 0)))in Miss.
rewrite(YcPE _ _ _ _ _ K)in Miss;discriminate Miss. }
assert(Nc:Ya checked(strlit "node")node)by(apply Yav;[discriminate|exact N]).
assert(Pc:Ya checked(strlit "pos")pos)by(apply Yav;[discriminate|exact P]).
assert(Bc:Ya checked(strlit "nibs")nibs)by(apply Yav;[discriminate|exact Nibs]).
assert(Lc:Ya checked(strlit "nlen")len)by(apply Yav;[discriminate|exact Len]).
refine(YfhD s u live nibs len(strlit "k")
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)_).
destruct(kinds node)eqn:Kind.
- exfalso;apply NotHash;exact Tag.
- exfalso;apply NotLeaf;exact Tag.
- change(tag=n2w 2)in Tag;subst tag.
lazymatch type of Move with evaluate(If ?g ?yes ?no,checked)=_ =>
assert(Yes:eval checked g=Some(ValWord(n2w 1)))by
(rewrite(YcPE _ _ _ _ _ K);reflexivity);
rewrite(Yf8A g yes no checked Yes)in Move end.
exact(YjPk checked u kinds live node nibs pos len
CodeK Graph Live Kind Nc Pc Range Bc Lc Move).
- change(tag=n2w 3)in Tag;subst tag.
lazymatch type of Move with evaluate(If ?g ?yes ?no,checked)=_ =>
assert(No:eval checked g=Some(ValWord(n2w 0)))by
(rewrite(YcPE _ _ _ _ _ K);reflexivity);
rewrite(YTj g yes no checked No)in Move end.
exact(YjPj checked u kinds live node nibs pos len
Graph Live Kind Nc Pc Range Bc Lc Key Move).
Qed.
End QaSA.

Module Qds2.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaGS Qa0T Qcgx QwB QaL Qbw Qax Qaf QJ QU QT QN.

Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yd4p(p:prog 64):bool:=
match p with Store _ _|Store32 _ _|StoreByte _ _=>true|_=>false end.
Definition Yd4m f:=existsb(fun k=>bool_decide(f=k))(map strlit["memeq";"mpt_fail";"trap_with"]).
Local Example walk_has_no_writes:
forallb(YaE Yd4p Yd4m)(functions guestAst)=true /\
excludes_site Yd4p Yd4m Ya01=true /\
YoO Ya01=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YlDh {F}(s t:state 64 F)p:
code s=Yi ->reached Ya01 s p t ->forall a,memory t a=memory s a.
Proof.
intros C E a;destruct walk_has_no_writes as(Closed & Stores & Checked).
apply(Yks3 Ya01 s a p t C Checked);[|exact E].
split.
- intros e value u dst v At.
pose proof(YaT Yd4p Yd4m Closed _ _ _ _ C Stores At)as No.
discriminate No.
- intros e value u dst At.
pose proof(YaT Yd4p Yd4m Closed _ _ _ _ C Stores At)as No.
destruct e;discriminate No.
Qed.
End Qds2.

Module Qds3.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaGS QaSA QaRU QwB Qnk QaL QT QN QU QaX Qat Qac Qbd Qa0T QmM QaNg Qcgx QpH Qq9 QcJ.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Lemma YeoK {F}(s t:state 64 F)e ret:
evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->eval s e=Some ret.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s e)as[v|];[|discriminate];destruct(_<=?_);intros;congruence.
Qed.

Local Lemma YgVy {F}(s t:state 64 F)p q ret:
evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->
evaluate(p,s)=(Some(panSem.Return ret),t) \/
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(p,s))as[[out|]u]eqn:E.
- intros[= <- <-];left;reflexivity.
- intro R;right;exists u;auto.
Qed.

Local Lemma Yd2O {F}(s t:state 64 F)present ptr len:
present<>n2w 0 ->
evaluate(panLang.Return Yddm,s)=(Some(panSem.Return(YW1 present ptr len)),t) ->
False.
Proof.
intros Hit Run;pose proof(YeoK _ _ _ _ Run)as Eq.
apply Hit;injection Eq;intros;congruence.
Qed.

Definition YlDg:prog 64:=
match YbRX with Dec _ _ _(Seq _(Seq(If _ p _)_))=>p
| _=>panLang.Skip end.

Theorem YkRP {F}(s t:state 64 F)kinds live node lo hi present ptr len:
code s=Yi ->holds(YKm lo hi kinds live)(memory s) ->
live node ->kinds node=leaf_block ->Ya s(strlit "node")node ->
evaluate(YlDg,s)=(Some(panSem.Return(YW1 present ptr len)),t) ->
present<>n2w 0 ->
present=n2w 1 /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros C Values Live Kind N Run Hit.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(rl & last & _ & Tail & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YgVy _ _ _ _ _ Tail)as[Compare|(empty_site & _ & Miss)].
2:{ exfalso;exact(Yd2O _ _ _ _ _ Hit Miss). }
apply YaoU in Compare.
destruct(Ya8 _ _ _ _ _ _ _ _ Compare)
as(args & body & ls & shape & eq & checked & final & _ & L & M & End & ->).
apply YaoU in End.
assert(Decl:FLOOKUP Yi(strlit "memeq")=
Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],
(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite C,Decl in L.
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
lazymatch type of M with evaluate(_,?input)=_ =>
pose proof(YZc input checked _ C M)as Frame end.
lazymatch type of End with evaluate(_,?st)=_=>set(result_at:=st)in * end.
assert(Nd:Ya result_at(strlit "node")node)
by(unfold result_at,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
assert(Kept:holds(YKm lo hi kinds live)(memory result_at)).
{ change(holds(YKm lo hi kinds live)(memory(Yl checked))).
rewrite Frame;exact Values. }
exact(YkO1 result_at lo hi kinds live node present ptr len Kept Live Kind Nd
(YeoK _ _ _ _ End)).
Qed.

Theorem YkRO {F}(s t:state 64 F)kinds live node lo hi present ptr len:
holds(YKm lo hi kinds live)(memory s) ->
live node ->kinds node=branch_block ->Ya s(strlit "node")node ->
evaluate(Yhko,s)=(Some(panSem.Return(YW1 present ptr len)),t) ->
present<>n2w 0 ->
present=n2w 1 /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros Values Live Kind N Run Hit.
apply Y12 in Run;[|reflexivity];destruct Run as[Value|Update].
2:{ exfalso.
lazymatch type of Update with evaluate(?p,_)=_ =>
destruct(YdPf p s t _ eq_refl Update)as(e & at_return & Impossible & _ & _)
end.
exact Impossible. }
destruct(returned_decl _ _ _ _ _ _ _ Value)as(v & final & Read & Tail & ->).
destruct(Yhm _ _ _ Read)as(vl & ->).
set(entry:=set_var(strlit "vl")(ValWord vl)s)in *.
assert(V:Ya entry(strlit "vl")vl)by apply YaS.
assert(NotZero:vl<>n2w 0).
{ intro Z;subst vl.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval]in Tail;rewrite V in Tail.
change(evaluate(panLang.Return Yddm,entry)=
(Some(panSem.Return(YW1 present ptr len)),final))in Tail.
exact(Yd2O _ _ _ _ _ Hit Tail). }
apply Y12 in Tail;[|reflexivity];destruct Tail as[Empty|Return].
{ exfalso;exact(Yd2O _ _ _ _ _ Hit Empty). }
assert(Nd:Ya entry(strlit "node")node)by(apply Yav;[discriminate|exact N]).
assert(Length:eval entry(Yaud 168)=eval entry(Var Local(strlit "vl"))).
{ change(eval entry(Yaud 168)=Some(ValWord vl)).
rewrite <-Read;unfold Yaud,Yddn;cbn[eval Galette.HOL.src.list.src.list.extra.OPT_MMAP];rewrite Nd,N;reflexivity. }
pose proof(YeoK _ _ _ _ Return)as Result.
destruct(Ydt6 entry(Yaud 160)(Var Local(strlit "vl"))present ptr len Result)
as(_ & _ & ActualLength).
cbn[eval]in ActualLength;rewrite V in ActualLength;injection ActualLength as Eq.
apply(YkO0 entry lo hi kinds live node present ptr len Values Live Kind Nd Length);
[congruence|exact Result].
Qed.

Local Lemma YgVt {F}(s t:state 64 F)g pat tail value:
eval s g=Some(ValWord(n2w 0)) ->
evaluate(Seq(If g pat panLang.Skip)tail,s)=(Some(panSem.Return value),t) ->
evaluate(tail,s)=(Some(panSem.Return value),t).
Proof.
intros G Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(YTj g pat panLang.Skip s G),(evaluate_eqn panLang.Skip)in Run;exact Run.
Qed.

Local Lemma YkNb {F}(s t:state 64 F)g pat tail value:
eval s g=Some(ValWord(n2w 1)) ->ends_path pat=true ->
evaluate(Seq(If g pat panLang.Skip)tail,s)=(Some(panSem.Return value),t) ->
evaluate(pat,s)=(Some(panSem.Return value),t).
Proof.
intros G End Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite G in Run.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(evaluate(pat,s))as[[ret|]u]eqn:E.
- injection Run as <- <-;reflexivity.
- exfalso;exact(Y5r pat End s u E).
Qed.

Local Lemma YiHY {F}(s t:state 64 F)present ptr len:
present<>n2w 0 ->
evaluate(YffJ,s)=(Some(panSem.Return(YW1 present ptr len)),t) ->
False.
Proof.
intros Hit Run;destruct(YdPf YffJ s t _ eq_refl Run)
as(e & entry & At & _ & Read).
change(List.In e[Yddm;Yddm])in At.
destruct At as[<-|[<-|[]]];apply Hit;injection Read;intros;congruence.
Qed.

Local Lemma YhVU {F}(s:state 64 F)live nibs len w:
Ya1i s live nibs len ->
eval s YbRZ=Some(ValWord w) ->w<>n2w 0 ->
exists node,Ya s(strlit "node")node /\live node.
Proof.
intros(node & pos & Nd & Live & _)G On.
exists node;split;[exact Nd|].
destruct Live as[->|Ok];[|exact Ok].
rewrite(Yhkp _ _ Nd)in G;injection G as <-;contradiction.
Qed.

Theorem YkRQ {F}(s t:state 64 F)kinds live nibs nlen lo hi present ptr len w:
code s=Yi ->holds(Yli kinds live)(memory s) ->
holds(YKm lo hi kinds live)(memory s) ->
Ya1i s live nibs nlen ->
eval s YbRZ=Some(ValWord w) ->w<>n2w 0 ->
evaluate(YbRX,s)=(Some(panSem.Return(YW1 present ptr len)),t) ->
present<>n2w 0 ->present=n2w 1 /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros C Graph Values Cur On Nonzero Run Hit.
destruct(YhVU s live nibs nlen w Cur On Nonzero)as(node & N & Live).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & final & Read & Rest & ->).
destruct(Yhm _ _ _ Read)as(tag & ->).
pose proof(Yhkq s kinds live node tag Graph Live N Read)as Tag.
set(checked:=set_var(strlit "k")(ValWord tag)s)in *.
assert(K:Ya checked(strlit "k")tag)by apply YaS.
assert(Nd:Ya checked(strlit "node")node)by(apply Yav;[discriminate|exact N]).
assert(Ck:code checked=Yi)by exact C.
destruct(kinds node)eqn:Kind.
- change(tag=n2w 0)in Tag;subst tag.
lazymatch type of Rest with evaluate(Seq(If ?g ?pat _) ?q,_)=_ =>
assert(Yes:eval checked g=Some(ValWord(n2w 1)))by(cbn[eval];rewrite K;reflexivity);
rewrite(evaluate_eqn(Seq _ _))in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate in Rest;
rewrite(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body]in Rest;rewrite Yes in Rest;
destruct(evaluate(pat,checked))as[[r|]u]eqn:Fail
end.
+ injection Rest as FailedCode _;subst r;exfalso;exact(Y8e _ _ _ _ Ck Fail I).
+ exfalso;exact(Y8e _ _ _ _ Ck Fail I).
- apply after_mpt_guard in Rest;[|exact Ck].
change(tag=n2w 1)in Tag;subst tag.
lazymatch type of Rest with evaluate(Seq(If ?g ?pat _) ?q,_)=_ =>
assert(Yes:eval checked g=Some(ValWord(n2w 1)))by(cbn[eval];rewrite K;reflexivity);
pose proof(YkNb checked final g pat q _ Yes eq_refl Rest)as Leaf
end.
exact(YkRP checked final kinds live node lo hi present ptr len
Ck Values Live Kind Nd Leaf Hit).
- apply after_mpt_guard in Rest;[|exact Ck].
change(tag=n2w 2)in Tag;subst tag.
lazymatch type of Rest with evaluate(Seq(If ?g ?pat _) ?q,_)=_ =>
assert(No:eval checked g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite K;reflexivity);
pose proof(YgVt checked final g pat q _ No Rest)as Choose
end.
rewrite(evaluate_eqn(If _ _ _))in Choose;cbn[evaluate_body eval]in Choose;rewrite K in Choose.
exfalso;exact(YiHY _ _ _ _ _ Hit Choose).
- apply after_mpt_guard in Rest;[|exact Ck].
change(tag=n2w 3)in Tag;subst tag.
lazymatch type of Rest with evaluate(Seq(If ?g ?pat _) ?q,_)=_ =>
assert(No:eval checked g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite K;reflexivity);
pose proof(YgVt checked final g pat q _ No Rest)as Choose
end.
rewrite(evaluate_eqn(If _ _ _))in Choose;cbn[evaluate_body eval]in Choose;rewrite K in Choose.
exact(YkRO checked final kinds live node lo hi present ptr len Values Live Kind Nd Choose Hit).
Qed.

Import FunctionalExtensionality.
Import Qds2 Qxy QTn Qjd QJ Qaf Qib QzC.

Local Lemma YlI5 {F} p(s:state 64 F)q t:
reached p s q t ->memaddrs t=memaddrs s /\be t=be s.
Proof.
intro At;induction At as[|a u b v _[D B]Step];[split;reflexivity|].
rewrite <-D,<-B;destruct Step;try solve[split;reflexivity];
match goal with Run:evaluate(_,?before)=(_,?after)|-_ =>
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _);exact(conj Dom End)
end.
Qed.

Local Lemma YlDi {F}(s t:state 64 F)p:
code s=Yi ->reached Ya01 s p t ->
memory t=memory s /\memaddrs t=memaddrs s /\be t=be s.
Proof.
intros C At;split;[|exact(YlI5 _ _ _ _ At)].
apply functional_extensionality;intro a;exact(YlDh s t p C At a).
Qed.

Local Lemma YjsB {F} p : records_lexical_returns p=true ->
forall(at_entry t:state 64 F),evaluate(p,at_entry)<>(Some Continue,t).
Proof.
induction p;cbn[records_lexical_returns];intros Checked at_entry t Run;try discriminate Checked.
all:try solve[exact(YcFt _ _ _ _ Run)].
all:try solve[destruct o as[[[dst|][hook|]]|];try discriminate Checked;
exact(Yfgv None _ _ _ _ Run)].
all:rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
- discriminate Run.
- destruct(eval at_entry e);[|discriminate Run];destruct(bool_decide _);[|discriminate Run].
destruct(evaluate(p,_))as[ret u]eqn:E;injection Run as Code _;rewrite Code in E.
exact(IHp Checked _ _ E).
- destruct(eval at_entry e);[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- destruct(eval at_entry e)as[[[w]| |]|],(eval at_entry e0)as[value|];try discriminate Run.
destruct(mem_stores _ _ _ _);discriminate Run.
- apply Bool.andb_true_iff in Checked as[A B];destruct(evaluate(p1,at_entry))as[[ret|]u]eqn:E.
+ injection Run as Code _;rewrite Code in E;exact(IHp1 A _ _ E).
+ exact(IHp2 B _ _ Run).
- apply Bool.andb_true_iff in Checked as[A B];destruct(eval at_entry e)as[[[w]| |]|];try discriminate Run.
destruct(negb _);[exact(IHp1 A _ _ Run)|exact(IHp2 B _ _ Run)].
- destruct(Galette.HOL.src.list.src.list.extra.OPT_MMAP _ _)in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]in Run;[|discriminate Run].
destruct(clock at_entry=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,_))as[[ret|]u];[destruct ret|];try discriminate Run.
destruct(_ && _)%bool;[|discriminate Run].
destruct(evaluate(p,_))as[result final]eqn:E;injection Run as Code _;rewrite Code in E.
exact(IHp Checked _ _ E).
- destruct(eval at_entry e);[destruct(_<=?_)|];discriminate Run.
Qed.

Theorem YkRR {F}(start s t:state 64 F)kinds live nibs nlen lo hi present ptr len:
code start=Yi ->holds(Yli kinds live)(memory start) ->
holds(YKm lo hi kinds live)(memory start) ->
Yx4 start nibs(w2n nlen) ->
reached Ya01 start YbRY s ->Ya1i s live nibs nlen ->
evaluate(YbRY,s)=(Some(panSem.Return(YW1 present ptr len)),t) ->
present<>n2w 0 ->present=n2w 1 /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros C Graph Values Key;revert s.
intro s;remember(clock s)as fuel eqn:Fuel;revert s Fuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s Fuel At Cur Run Hit.
rewrite trie_walk_loop_checked in Run.
rewrite(evaluate_eqn(While _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s YbRZ)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Active;[|discriminate Run].
assert(Nonzero:w<>n2w 0).
{ intro Z;apply Bool.negb_true_iff in Active;rewrite Z in Active;discriminate Active. }
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(NodeTest:eval(dec_clock s)YbRZ=Some(ValWord w))by exact G.
assert(CurStep:Ya1i(dec_clock s)live nibs nlen)by exact Cur.
assert(Cstep:code(dec_clock s)=Yi)by exact(YN _ _ C _ _ At).
destruct(YlDi start s YbRY C At)as(Mem & Domain & Endian).
assert(GraphStep:holds(Yli kinds live)(memory(dec_clock s))).
{ change(holds(Yli kinds live)(memory s));rewrite Mem;exact Graph. }
destruct(evaluate(YbRX,dec_clock s))as[[ret|]u]eqn:Step.
- destruct ret;try discriminate Run.
+ exfalso;exact(YjsB YbRX eq_refl(dec_clock s)u Step).
+ injection Run as GotValue _;rewrite GotValue in Step.
assert(ValStep:holds(YKm lo hi kinds live)(memory(dec_clock s))).
{ change(holds(YKm lo hi kinds live)(memory s));rewrite Mem;exact Values. }
exact(YkRQ(dec_clock s)u kinds live nibs nlen lo hi present ptr len w
Cstep GraphStep ValStep CurStep NodeTest Nonzero Step Hit).
- assert(KeyStep:Yx4(dec_clock s)nibs(w2n nlen)).
{ change(Yx4 s nibs(w2n nlen));unfold Yx4,Yals,Yg7 in *.
rewrite Mem,Domain,Endian;exact Key. }
pose proof(YgsT(dec_clock s)u kinds live nibs nlen w Cstep GraphStep KeyStep
CurStep NodeTest Nonzero Step)as Next.
assert(NextAt:reached Ya01 start YbRY u).
{ rewrite trie_walk_loop_checked in *.
exact(reached_child _ _ _ _ _ _ At
(while_next_run _ _ s w None u G Nonzero Tick Step(or_introl eq_refl))). }
assert(Smaller:clock u<fuel).
{ pose proof(panSem.evaluate_clock _ _ _ _ Step)as Up.
change(clock u<=clock s-1)in Up;lia. }
apply(IH(clock u)Smaller u eq_refl NextAt Next);[rewrite trie_walk_loop_checked;exact Run|exact Hit].
Qed.

Theorem YkPc {F}(s t:state 64 F)kinds live root nibs nlen lo hi present ptr len:
code s=Yi ->holds(Yli kinds live)(memory s) ->
holds(YKm lo hi kinds live)(memory s) ->
Ygq live root ->Ya s(strlit "node")root ->
Ya s(strlit "nibs")nibs ->Ya s(strlit "nlen")nlen ->
Yx4 s nibs(w2n nlen) ->
evaluate(Ya01,s)=(Some(panSem.Return(YW1 present ptr len)),t) ->
present<>n2w 0 ->present=n2w 1 /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros C Graph Values Root Node Nibs Len Key Run Hit.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & final & [= <-] & Tail & ->).
set(entry:=set_var(strlit "pos")(ValWord(n2w 0))s)in *.
destruct(YgVy _ _ _ _ _ Tail)as[Loop|(empty_site & _ & Miss)].
2:{ exfalso;exact(Yd2O _ _ _ _ _ Hit Miss). }
assert(At:reached Ya01 s YbRY entry).
{ assert(Start:reached Ya01 s(Seq YbRY(panLang.Return Yddm))entry).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _)_).
apply dec_run;reflexivity. }
exact(reached_child _ _ _ _ _ _ Start(seq_left_run _ _ _)). }
assert(Cur:Ya1i entry live nibs nlen).
{ exists root,(n2w 0);split;[apply Yav;[discriminate|exact Node]|split;[exact Root|]].
split;[apply YaS|split;[change(0<=w2n nlen);lia|]].
split;[apply Yav;[discriminate|exact Nibs]|apply Yav;[discriminate|exact Len]]. }
exact(YkRR s entry final kinds live nibs nlen lo hi present ptr len
C Graph Values Key At Cur Loop Hit).
Qed.
End Qds3.

Module Qbzx.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaGS Qds3 QwB Qnk QaL QT QN QU QaB Qav Q9g QaxM Qbc Qxy Qa0T.

Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YfjZ kinds live a:Prop:=
cells(Yli kinds live)a \/cells(YKm 0 0 kinds live)a.

Local Example lookup_key_encoder:
FLOOKUP Yi(strlit "key_to_nibbles")=
Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],
(Yh guestFn_key_to_nibbles,One)).
Proof. vm_compute;reflexivity. Qed.

Local Example lookup_trie_walk:
FLOOKUP Yi(strlit "trie_walk")=
Some([(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)],
(Ya01,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Theorem YkPd {F}(s t:state 64 F)kinds live root key scratch lo hi present ptr len:
code s=Yi ->holds(Yli kinds live)(memory s) ->
holds(YKm lo hi kinds live)(memory s) ->
Ygq live root ->Ya s(strlit "root")root ->Ya s(strlit "key_hash32")key ->
FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord scratch) ->
w2n scratch+64<=dimword 64 ->
(forall a,YfjZ kinds live a -> w2n a+8<=w2n scratch \/w2n scratch+64<=w2n a) ->
evaluate(Yh guestFn_trie_lookup,s)=(Some(panSem.Return(YW1 present ptr len)),t) ->
present<>n2w 0 ->present=n2w 1 /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros C Graph Values Live Root Key Buf Fits SeparatedRanges Run Hit.
lazymatch type of Run with evaluate(?p,_)=_ =>
let ast:=eval cbv[Yh guestFn_trie_lookup panLang.body]in p in
lazymatch ast with Seq ?head ?tail =>
destruct(YaB head tail s t _ eq_refl Run)as(encoded & Encode & Walk)
end
end.
destruct(YbI _ _ _ _ _ Encode I)
as(args & body & ls & shape & val & u & Args & Lookup & Read & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key,Buf in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite C,lookup_key_encoder in Lookup.
destruct(_ && _)%bool;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(encoder:=st)in * end.
assert(Room:w2n(n2w 32:word 64)+4<dimword 64)by(vm_compute;reflexivity).
change(w2n scratch+2*w2n(n2w 32:word 64)<=dimword 64)in Fits.
pose proof(YgfA encoder u scratch(n2w 32)val eq_refl eq_refl Room Fits Read)as Nibbles.
destruct(YbuY encoder u scratch(n2w 32)val eq_refl eq_refl Room Fits Read)
as(Globals & Keep).
change(YdA encoder u(w2n scratch)64)in Keep.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)C).
destruct(YgWh _ _ _ _ _ Walk)
as(vs & body & refs & form & final & RArgs & RLook & RRun).
cbn[eval extra.OPT_MMAP set_locals locals globals]in RArgs;rewrite Globals in RArgs.
change(FLOOKUP(globals encoder)(strlit "mpt_nib_scratch")=Some(ValWord scratch))in Buf.
rewrite Root,Buf in RArgs;injection RArgs as <-.
unfold lookup_code in RLook;cbn[set_locals code]in RLook.
rewrite Cu,lookup_trie_walk in RLook;destruct(_ && _)%bool;[injection RLook as <- <- <-|discriminate RLook].
assert(Gu:holds(Yli kinds live)(memory u)).
{ eapply holds_local;[|exact Graph];intros a A;apply Keep,SeparatedRanges;left;exact A. }
assert(Vu:holds(YKm lo hi kinds live)(memory u)).
{ eapply holds_local;[|exact Values];intros a A;apply Keep,SeparatedRanges;right;exact A. }
lazymatch type of RRun with evaluate(_,?st)=_=>set(entry:=st)in * end.
exact(YkPc entry final kinds live root scratch(n2w 64)lo hi present ptr len
Cu Gu Vu Live eq_refl eq_refl eq_refl Nibbles RRun Hit).
Qed.
End Qbzx.

Module QaFE.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qww Qs1 Qah QJ QT QN.

Local Opaque evaluate.
Local Transparent Yi.
Local Example decoder_digest_closure:
forallb(fun k=>forallb(Qah.entry_ok k Y23) (functions guestAst))
YyV=true.
Proof. vm_compute;reflexivity. Qed.

Example decoder_digest_full:Y23(strlit "rlp_decode_fully")=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_digest_slices:Y23(strlit "rlp_list_to_slices")=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_digest_item:Y23(strlit "rlp_item")=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yi.
Definition YdUh {F}(s t:state 64 F):Prop:=
forall key,List.In key YyV ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.

Lemma YemU {F}(s t:state 64 F)f(args:list(v 64))p ls sh r:
Y23 f=true ->
lookup_code Yi f args=Some(p,(ls,sh)) ->
code s=Yi ->
evaluate(p,s)=(r,t) ->YdUh s t.
Proof.
intros Allowed Look C Run key In.
pose proof((proj1(forallb_forall _ _))decoder_digest_closure key In)as Closed.
assert(Callee:forall table,table=Yi ->lookup_code table f args=Some(p,(ls,sh)) ->
keeps_key key Y23 p=true).
{ intros table Table Entry;unfold lookup_code in Entry.
destruct(FLOOKUP table f)as[[xs[b rt]]|]eqn:Found;[|discriminate].
destruct(_&&_)%bool in Entry;[injection Entry as <- _ _|discriminate].
rewrite Table in Found.
exact(YbJG key Y23 f xs b rt Closed Found Allowed). }
exact(Yao key Y23 Closed(p,s)C(Callee Yi eq_refl Look)r t Run).
Qed.
End QaFE.

Module Qds4.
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
Import QaCw Qauh QboV QbI7 Quu Q9L QhD QsL QDr QpH Qww QaK0 Qaw Qae QQ QN QT QaX Qat QU QaC Qav QSS QaP QaFE.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Lemma after_mpt_guard {F} g args tail(s t:state 64 F)out:
code s=Yi ->
evaluate(Seq(If g(Call(Some(None,None))(strlit "mpt_fail")args)Skip)tail,s)=
(Some(panSem.Return out),t) ->
eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(Some(panSem.Return out),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|tag fs]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn Skip)in E;exact(conj eq_refl E).
- destruct(evaluate(Call _ _ _,s))as[[r|]last]eqn:Bad.
+ injection E as -> _;exfalso;exact(Y8e _ _ _ _ C Bad Logic.I).
+ exfalso;exact(Y8e _ _ _ _ C Bad Logic.I).
Qed.

Definition YemK:prog 64:=
match account_tail with
| Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _ fields)))=>fields
| _=>Skip
end.
Local Example slices_entry:
FLOOKUP Yi(strlit "rlp_list_to_slices")=
Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.

Theorem YimF {F}(s t:state 64 F)hp fp sp ptr rem dst lo hi out:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "p")ptr ->Ya s(strlit "n")rem ->Ya s(strlit "acct_out")dst ->
lo<=w2n ptr ->w2n ptr+w2n rem<=hi ->hi<=w2n hp ->
evaluate(decoder_body,s)=(Some(panSem.Return out),t) ->
exists(en last:state 64 F)next,
mapped en /\YaL en next fp sp /\YbK next fp sp /\
w2n hp+64<=w2n next /\
Ya en(strlit "arr")hp /\Ya en(strlit "acct_out")dst /\
YuW en hp 4 lo hi /\YdUh s en /\
evaluate(YemK,en)=(Some(panSem.Return out),last) /\memory t=memory last.
Proof.
intros Map Arena Ord P N D Low Fit Bound Run.
unfold decoder_body,Yh in Run;cbn[guestFn_decode_account_from_leaf body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it & v & _ & It & ->).
destruct(returned_decl _ _ _ _ _ _ _ It)as(err & z & _ & Err & ->).
lazymatch type of Err with evaluate(_,?x)=_=>set(start:=x)in * end.
destruct(Yd9m 20(strlit "it")(strlit "rlp_decode_fully")
[Var Local(strlit "p");Var Local(strlit "n")]account_tail start z out(proj1 Map)Err)
as(args & pc & ls & sh & value & parsed & Args & Look & Parse & Tail).
change(extra.OPT_MMAP(eval start)[Var Local(strlit "p");Var Local(strlit "n")]=Some args)in Args.
unfold start in Args;cbn[eval extra.OPT_MMAP set_var set_locals locals]in Args;
rewrite !FLOOKUP_UPDATE,P,N in Args;injection Args as <-.
set(parsed_entry:=set_locals ls(dec_clock start))in Parse.
pose proof(YemU parsed_entry parsed(strlit "rlp_decode_fully")_ _ _ _ _
decoder_digest_full Look(proj1 Map)Parse)as FixedAtParse.
assert(Was:QsL.framed s parsed_entry hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
pose proof(YaOc _ _ _ _ Look s parsed_entry parsed hp fp sp value Was Parse)as(Mp & _ & Hp & _).
destruct(YcRD ptr rem value(YcSc ptr rem pc ls sh(dec_clock start)parsed value Map Look Parse)
ltac:(pose proof(w2n_lt hp);lia))as(tag & data & size & -> & Lower & End).
set(before:=set_var(strlit "it")(panSem.RStruct[ValWord tag;ValWord data;ValWord size;ValWord rem])
(set_locals(locals start)parsed))in Tail.
destruct(after_mpt_guard _ _ _ before z out(proj1 Mp)Tail)as(_ & ToSlices).
destruct(Ya8 _ _ _ _ _ _ _ _ ToSlices)
as(vs & b & l & rt & rv & sliced & q & A & Lookup & Slice & Next & ->).
cbn[extra.OPT_MMAP eval before set_var set_locals locals]in A;rewrite !FLOOKUP_UPDATE in A.
change(Some[ValWord data;ValWord size]=Some vs)in A;injection A as <-.
change(code before)with(code parsed)in Lookup;rewrite(proj1 Mp)in Lookup.
assert(LookupSlice:lookup_code Yi(strlit "rlp_list_to_slices")[ValWord data;ValWord size]=
Some(Yh guestFn_rlp_list_to_slices,
(FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord size),Comb[One;One]))).
{ unfold lookup_code;rewrite slices_entry.
match goal with |- (if ?test then _ else _)=_ =>
assert(Check:test=true)
by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);
rewrite Check;reflexivity end. }
rewrite LookupSlice in Lookup;injection Lookup as <- <- <-.
lazymatch type of Slice with evaluate(_,?x)=_=>set(entry:=x)in * end.
pose proof(YemU entry sliced(strlit "rlp_list_to_slices")_ _ _ _ _
decoder_digest_slices LookupSlice(proj1 Mp)Slice)as FixedAtSlice.
assert(Ptr:Ya entry(strlit "p")data).
{ change(FLOOKUP(FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord size))(strlit "p")=Some(ValWord data)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Len:Ya entry(strlit "len")size).
{ change(FLOOKUP(FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord size))(strlit "len")=Some(ValWord size)).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(Yczp entry sliced hp fp sp data size rv Mp Hp Ord Ptr Len ltac:(lia)Slice)
as(count & -> & Descs).
destruct(YazW entry sliced hp fp sp _ Mp Hp Ord Slice)
as(other & Eq & _ & Frame).
injection Eq as <-.
set(after:=set_var(strlit "sl")(panSem.RStruct[ValWord hp;ValWord count])(set_locals(locals before)sliced))
in Next.
pose proof(YP _ _ _ _ Slice Mp)as(Mc & Md).
destruct(after_mpt_guard _ _ _ after q out Mc Next)as(Four & Local).
cbn[eval after set_var set_locals locals]in Four;rewrite FLOOKUP_UPDATE in Four.
change(Some(ValWord(if negb(bool_decide(count=n2w 4))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in Four.
destruct(bool_decide(count=n2w 4))eqn:Count;[apply bool_decide_spec in Count;subst count|discriminate Four].
destruct Frame as(Span & Ptr' & Ord' & _ & _).
destruct(returned_decl _ _ _ _ _ _ _ Local)as(arr & finish & V & Fields & ->).
cbn[eval after set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord hp)=Some arr)in V;injection V as <-.
lazymatch type of Fields with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(A:Ya en(strlit "arr")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Dst:Ya en(strlit "acct_out")dst)
by(unfold en,after,before,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
exists en,finish,(Yaa hp(n2w(4*16)));split;[exact(conj Mc Md)|split;
[exact Ptr'|split;[exact Ord'|split;[exact Span|split;[exact A|split;[exact Dst|split;[|split;[|exact(conj Fields eq_refl)]]]]]]]].
- intros j In;destruct(Descs j In)as(p & n & Cell & At & Nz & Fits).
exists p,n;split;[exact Cell|split;[lia|split;[exact Nz|lia]]].
- intros key In.
exact(eq_trans(FixedAtSlice key In)(FixedAtParse key In)).
Qed.
End Qds4.

Module Qds5.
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
Import Qds4 QbI7 Quu QsL Qav QSS QU QQ QaP QZ Qat QN QT Qaw Qww QaFE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation arr_key:=(strlit "arr").
Local Abbreviation out_key:=(strlit "acct_out").

Definition YcGs(name:mlstring)i tail:prog 64:=
DecCall name(Comb[One;One;One;One])(strlit "rlp_item")(Yb1N arr_key i)tail.
Definition Yd9G:prog 64:=
match YemK with DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _ p))=>p
| _=>Skip end.
Definition YceY:prog 64:=
match Yd9G with DecCall _ _ _ _ p=>p|_=>Skip end.
Local Example account_code_hash_field:
Yd9G=YcGs(strlit "f3")3 YceY.
Proof. reflexivity. Qed.
Local Example account_first_fields:
YemK=YcGs(strlit "f0")0
(YcGs(strlit "f1")1(YcGs(strlit "f2")2 Yd9G)).
Proof. reflexivity. Qed.

Local Lemma YirX {F}(s t:state 64 F)arr count lo hi fence:
YabU s t fence ->w2n arr+16*count<=fence ->fence<dimword 64 ->
YuW s arr count lo hi ->YuW t arr count lo hi.
Proof.
intros(_ & _ & Keep)Bound Room Rows j J;destruct(Rows j J)as(p & n & Cells & Fit).
exists p,n;split;[|exact Fit];unfold descriptor in *.
rewrite !Keep;[exact Cells| |].
- rewrite(proj2(Yzr arr j 8)),Yq by lia;lia.
- rewrite(proj1(Yzr arr j 8)),Yq by lia;lia.
Qed.

Local Lemma YdST {F}(s t:state 64 F)name index tail hp fp sp arr dst lo hi out:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s arr_key arr ->Ya s out_key dst ->
name<>arr_key ->name<>out_key ->index<4 ->
w2n arr+64<=w2n hp ->hi<dimword 64 ->YuW s arr 4 lo hi ->
evaluate(YcGs name index tail,s)=(Some(panSem.Return out),t) ->
exists(entry last:state 64 F)tag ptr size total,
Ya entry arr_key arr /\Ya entry out_key dst /\mapped entry /\
YaL entry hp fp sp /\YuW entry arr 4 lo hi /\
FLOOKUP(locals entry)name=Some(panSem.RStruct[ValWord tag;ValWord ptr;ValWord size;ValWord total]) /\
lo<=w2n ptr /\w2n ptr+w2n size<=hi /\YdUh s entry /\
(forall key,key<>name ->FLOOKUP(locals entry)key=FLOOKUP(locals s)key) /\
evaluate(tail,entry)=(Some(panSem.Return out),last) /\memory t=memory last.
Proof.
intros Map Arena Ord A D AN DN Index Span Ceiling Rows Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & sh & v & mid & last & Args & Look & Exec & Next & ->).
destruct(Yc6p s mid arr_key arr index 4 lo hi vs b ls sh v
Map A Rows Index Ceiling Args Look Exec)as(tag & ptr & size & total & Result & Min & Max).
rewrite(proj1 Map)in Look.
set(en:=set_locals ls(dec_clock s))in Exec.
pose proof(YemU en mid(strlit "rlp_item")_ _ _ _ _
decoder_digest_item Look(proj1 Map)Exec)as Fixed.
assert(Pre:QsL.framed s en hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
pose proof(YXO _ _ _ _ Look s en mid hp fp sp v Pre Exec)as(M & _ & P & Below & _).
set(entry:=set_var name v(set_locals(locals s)mid))in *.
assert(Ar:Ya entry arr_key arr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=arr_key));congruence).
assert(Dst:Ya entry out_key dst)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=out_key));congruence).
assert(Value:FLOOKUP(locals entry)name=Some(panSem.RStruct[ValWord tag;ValWord ptr;ValWord size;ValWord total]))
by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Result;destruct(decide(name=name));[reflexivity|contradiction]).
assert(Keep:YuW entry arr 4 lo hi).
{ apply(YirX s entry arr 4 lo hi(w2n fp));[exact Below| |apply w2n_lt|exact Rows].
destruct Ord as(_ & Up & Low & _);lia. }
exists entry,last,tag,ptr,size,total;split;[exact Ar|split;[exact Dst|split;[exact M|split;[exact P|
split;[exact Keep|split;[exact Value|split;[exact Min|split;[exact Max|split;[exact Fixed|split;[|exact(conj Next eq_refl)]]]]]]]]]].
intros key Other;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=key));congruence.
Qed.

Theorem YkNv {F}(s t:state 64 F)hp fp sp ptr rem dst lo hi out:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "p")ptr ->Ya s(strlit "n")rem ->Ya s out_key dst ->
lo<=w2n ptr ->w2n ptr+w2n rem<=hi ->hi<=w2n hp ->
evaluate(decoder_body,s)=(Some(panSem.Return out),t) ->
exists(entry fin:state 64 F)tag root size total ct code_ptr code_size code_total,
mapped entry /\Ya entry out_key dst /\
FLOOKUP(locals entry)(strlit "f2")=Some(panSem.RStruct[ValWord tag;ValWord root;ValWord size;ValWord total]) /\
FLOOKUP(locals entry)(strlit "f3")=Some(panSem.RStruct[ValWord ct;ValWord code_ptr;ValWord code_size;ValWord code_total]) /\
lo<=w2n root /\w2n root+w2n size<=hi /\YdUh s entry /\
evaluate(YceY,entry)=(Some(panSem.Return out),fin) /\memory t=memory fin.
Proof.
intros M Arena Order P N D Low Fit Bound Run.
destruct(YimF s t hp fp sp ptr rem dst lo hi out M Arena Order P N D Low Fit Bound Run)
as(en & last & next & Me & Pe & Oe & Span & Arr & Dst & Rows & Fixed & Body & End).
assert(Ceiling:hi<dimword 64)by(pose proof(w2n_lt hp);lia).
rewrite account_first_fields in Body.
destruct(YdST en last(strlit "f0")0 _ next fp sp hp dst lo hi out
Me Pe Oe Arr Dst ltac:(discriminate)ltac:(discriminate)ltac:(lia)Span Ceiling Rows Body)
as(u & z & _ & _ & _ & _ & Au & Du & Mu & Pu & Ru & _ & _ & _ & Fixed0 & _ & V & E).
destruct(YdST u z(strlit "f1")1 _ next fp sp hp dst lo hi out
Mu Pu Oe Au Du ltac:(discriminate)ltac:(discriminate)ltac:(lia)Span Ceiling Ru V)
as(x & y & _ & _ & _ & _ & Ax & Dx & Mx & Px & Rx & _ & _ & _ & Fixed1 & _ & W & J).
destruct(YdST x y(strlit "f2")2 _ next fp sp hp dst lo hi out
Mx Px Oe Ax Dx ltac:(discriminate)ltac:(discriminate)ltac:(lia)Span Ceiling Rx W)
as(k & p & tag & root & size & total & Ak & Dk & Mk & Pk & Rk & Field & Min & Max & Fixed2 & _ & Continue & Km).
rewrite account_code_hash_field in Continue.
destruct(YdST k p(strlit "f3")3 _ next fp sp hp dst lo hi out
Mk Pk Oe Ak Dk ltac:(discriminate)ltac:(discriminate)ltac:(lia)Span Ceiling Rk Continue)
as(entry & fin & ct & payload & len & bytes & _ & A & Map & _ & _ & Code & _ & _ & Fixed3 & Other & Return & Done).
exists entry,fin,tag,root,size,total,ct,payload,len,bytes;split;[exact Map|split;[exact A|split;[
rewrite Other by discriminate;exact Field|split;[exact Code|split;[exact Min|split;[exact Max|
split;[|split;[exact Return|congruence]]]]]]]].
intros key In.
exact(eq_trans(Fixed3 key In)(eq_trans(Fixed2 key In)
(eq_trans(Fixed1 key In)(eq_trans(Fixed0 key In)(Fixed key In))))).
Qed.
End Qds5.

Module Qds6.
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
Import Qww QajP Q1f QpH QaF QaJ QY QaY QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YctR off field absent fail:prog 64:=
let bytes:=RField 2(Var Local field)in
If(Cmp Equal bytes(Const(n2w 0)))
(Store(YaE8 off)(Var Global absent))
(Seq(If(Cmp NotEqual bytes(Const(n2w 32)))
(Call(Some(None,None))(strlit "mpt_fail")[Const(n2w fail)])Skip)
(Store(YaE8 off)(RField 1(Var Local field)))).

Lemma Ygup {F}(s t:state 64 F)off field absent fail dst tag ptr size total default:
code s=Yi ->
Ya s YIe dst ->
FLOOKUP(locals s)field=Some(panSem.RStruct[ValWord tag;ValWord ptr;ValWord size;ValWord total]) ->
FLOOKUP(globals s)absent=Some(ValWord default) ->
evaluate(YctR off field absent fail,s)=(None,t) ->
exists key,
(key=default /\size=n2w 0 \/key=ptr /\size=n2w 32) /\Yj t dst off=panSem.Word key /\
globals t=globals s /\locals t=locals s /\
forall a,a<>(dst+n2w off)%w ->memory t a=memory s a.
Proof.
intros C D Field Absent Run.
assert(E:forall e key,eval s e=Some(ValWord key) ->
evaluate(Store(YaE8 off)e,s)=(None,t) ->
Yj t dst off=panSem.Word key /\globals t=globals s /\locals t=locals s /\
forall a,a<>(dst+n2w off)%w ->memory t a=memory s a).
{ intros e key V StoreRun.
destruct(YbE _ _ _ _ _ _(YcGn s dst off D)V StoreRun)as(_ & Cell & Other).
destruct(Ybi _ _ _ _ StoreRun)as(L & G).
exact(conj Cell(conj G(conj L Other))). }
unfold YctR in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Field in Run.
change((if negb(bool_decide((if bool_decide(size=n2w 0)then n2w 1 else n2w 0)=n2w 0:>word 64))
then evaluate(Store(YaE8 off)(Var Global absent),s)
else evaluate(Seq(If(Cmp NotEqual(RField 2(Var Local field))(Const(n2w 32)))
(Call(Some(None,None))(strlit "mpt_fail")[Const(n2w fail)])Skip)
(Store(YaE8 off)(RField 1(Var Local field))),s))=(None,t))in Run.
destruct(bool_decide(size=n2w 0))eqn:Zero.
- apply bool_decide_spec in Zero.
assert(Test:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
rewrite Test in Run;cbn[negb]in Run.
exists default;split;[left;auto|exact(E(Var Global absent)default Absent Run)].
- rewrite(proj2(bool_decide_spec _)eq_refl)in Run;cbn[negb]in Run.
destruct(Ya3 _ _ _ _ Run)as(u & Guard & StoreRun).
pose proof(YMq _ _ _ _ C Guard)as Same;subst u.
assert(Size:size=n2w 32).
{ rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Field in Guard.
destruct(bool_decide(size=n2w 32))eqn:X;[apply bool_decide_spec in X;exact X|exfalso].
change((if negb(bool_decide((if negb(bool_decide(size=n2w 32))then n2w 1 else n2w 0)=n2w 0:>word 64))
then evaluate(Call(Some(None,None))(strlit "mpt_fail")[Const(n2w fail)],s)
else evaluate(Skip,s))=(None,s))in Guard.
rewrite X in Guard;cbn[negb]in Guard.
exact(Y8e _ _ _ _ C Guard Logic.I). }
exists ptr;split;[right;auto|].
apply(E(RField 1(Var Local field)));[cbn[eval];rewrite Field;reflexivity|exact StoreRun].
Qed.
End Qds6.

Module Qds7.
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
Import Qds5 Qds6 Qs1 Qww Qah QjN QaM Qac QaB QY QZ QQ QJ Qaf QU QJ6 QT QN Qa7 QaFE Qaw.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Definition YgYq:prog 64:=
Seq(YctR 40(strlit "f2")(strlit "empty_trie_root")23)
(Seq(YctR 48(strlit "f3")(strlit "empty_code_hash")24)
(panLang.Return(Const(n2w 0)))).
Definition Ylno(p:prog 64):bool:=
match p with
| Seq(If(Cmp Equal(RField 2(Var Local key))(Const w))_ _)_=>
bool_decide(key=strlit "f2")&&bool_decide(w=n2w 0)
| _=>false
end.
Definition Yhuk:=map strlit["acct_out";"f2";"f3"].
Local Example root_digest_path:
prefix_target Ylno Yhuk YceY=Some YgYq.
Proof. vm_compute;reflexivity. Qed.

Definition YfPP f:=bool_decide(f=strlit "mpt_fail" \/f=strlit "memzero").
Local Example digest_tail_constants:
forallb(fun k=>forallb(Qah.entry_ok k YfPP)(functions guestAst) &&
keeps_key k YfPP YceY)YyV=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.

Theorem YimU {F}(s t:state 64 F)dst tag root size total ct ptr len bytes empty code_empty out:
code s=Yi ->Ya s YIe dst ->
FLOOKUP(locals s)(strlit "f2")=Some(panSem.RStruct[ValWord tag;ValWord root;ValWord size;ValWord total]) ->
FLOOKUP(locals s)(strlit "f3")=Some(panSem.RStruct[ValWord ct;ValWord ptr;ValWord len;ValWord bytes]) ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_empty) ->
evaluate(YceY,s)=(Some(panSem.Return out),t) ->
exists key,Yj t dst 40=panSem.Word key /\(key=empty \/key=root /\size=n2w 32).
Proof.
intros C D F2 F3 Root Code Run.
destruct(YgP _ _ _ _ root_digest_path _ _ _ _ _(reached_root YceY s)Run)
as(u & last & Path & At & Slots & Tail).
destruct(Yjy _ _ _ _ _ Path _ _ Tail)as(exit & Whole & Same).
rewrite Run in Whole;injection Whole as <-.
pose proof(f_equal(@memory _ _)Same:memory t=memory last)as Mem.
assert(Keep:forall k,List.In k YyV ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k In.
pose proof((proj1(forallb_forall _ _))digest_tail_constants k In)as Q.
apply Bool.andb_true_iff in Q as(Closed & Rule).
exact(proj2(Yam _ _ Closed _ _ _ _ C Rule At)). }
assert(Ru:FLOOKUP(globals u)(strlit "empty_trie_root")=Some(ValWord empty))by(rewrite Keep;[exact Root|cbn;auto]).
assert(Cu:FLOOKUP(globals u)(strlit "empty_code_hash")=Some(ValWord code_empty))by(rewrite Keep;[exact Code|cbn;auto]).
assert(Du:Ya u YIe dst)by(unfold Ya;rewrite Slots;[exact D|cbn;auto]).
assert(A:FLOOKUP(locals u)(strlit "f2")=Some(panSem.RStruct[ValWord tag;ValWord root;ValWord size;ValWord total]))
by(rewrite Slots;[exact F2|cbn;auto]).
assert(B:FLOOKUP(locals u)(strlit "f3")=Some(panSem.RStruct[ValWord ct;ValWord ptr;ValWord len;ValWord bytes]))
by(rewrite Slots;[exact F3|cbn;auto]).
unfold YgYq in Tail.
destruct(YaB(YctR 40(strlit "f2")(strlit "empty_trie_root")23)_ _ _ _ eq_refl Tail)as(x & SetRoot & Rest).
destruct(YaB(YctR 48(strlit "f3")(strlit "empty_code_hash")24)_ _ _ _ eq_refl Rest)as(y & SetCode & Return).
pose proof(YN _ _ C _ _ At)as CodeU.
destruct(Ygup u x 40(strlit "f2")(strlit "empty_trie_root")23 dst tag root size total empty
CodeU Du A Ru SetRoot)as(key & Choice & Value & G & L & _).
assert(CodeX:code x=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ SetRoot)CodeU).
assert(Dx:Ya x YIe dst)by(unfold Ya;now rewrite L).
destruct(Ygup x y 48(strlit "f3")(strlit "empty_code_hash")24 dst ct ptr len bytes code_empty
CodeX Dx ltac:(now rewrite L)ltac:(now rewrite G)SetCode)as(_ & _ & _ & _ & _ & Frame).
pose proof(f_equal(@memory _ _) (YaDL _ _ _ _ Return):memory last=memory y)as Kept.
exists key;split.
- unfold Yj in *;rewrite Mem,Kept,Frame;[exact Value|].
intro Eq;apply(proj1(Ydg dst 40 48 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)))in Eq;discriminate.
- destruct Choice as[(-> & _)|(Eq & Sz)];[left;reflexivity|right;exact(conj Eq Sz)].
Qed.

Theorem YkNP {F}(s t:state 64 F)hp fp sp ptr rem dst lo hi empty code_empty out:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "p")ptr ->Ya s(strlit "n")rem ->Ya s YIe dst ->
lo<=w2n ptr ->w2n ptr+w2n rem<=hi ->hi<=w2n hp ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_empty) ->
evaluate(decoder_body,s)=(Some(panSem.Return out),t) ->
exists key,Yj t dst 40=panSem.Word key /\(key=empty \/lo<=w2n key /\w2n key+32<=hi).
Proof.
intros M Arena Ordered P N D Low Fit Bound Empty CodeEmpty Run.
destruct(YkNv s t hp fp sp ptr rem dst lo hi out
M Arena Ordered P N D Low Fit Bound Run)
as(entry & last & tag & root & size & total & ct & payload & len & bytes &
Map & Dst & F2 & F3 & Min & Max & Fixed & Tail & Mem).
assert(A:FLOOKUP(globals entry)(strlit "empty_trie_root")=Some(ValWord empty))
by(rewrite Fixed;[exact Empty|cbn;auto]).
assert(B:FLOOKUP(globals entry)(strlit "empty_code_hash")=Some(ValWord code_empty))
by(rewrite Fixed;[exact CodeEmpty|cbn;auto]).
destruct(YimU entry last dst tag root size total ct payload len bytes empty code_empty out
(proj1 Map)Dst F2 F3 A B Tail)as(key & Cell & Choice).
exists key;split.
- unfold Yj;rewrite Mem;exact Cell.
- destruct Choice as[IsEmpty|(-> & Sz)];[left;exact IsEmpty|right].
rewrite Sz in Max;change(w2n(n2w 32:word 64))with 32 in Max.
exact(conj Min Max).
Qed.
End Qds7.

Module Qcta.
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
Import QbaI Qa0T Qds7 Qs1 QJ6 Qah Qjb Qac QQ Qaw Qae QY QT QN.

Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YhqM:=YyV++map strlit["frame_mem_ptr";"scratch_ptr"].
Definition YjSB:=
Eval vm_compute in grow_preparation 18[strlit "ws_get_account_optional"].
Definition Yguz f:=existsb(fun k=>bool_decide(f=k))YjSB.
Definition Yjrv:=
Eval vm_compute in grow_preparation 16[strlit "ws_account_leaf"].
Definition Yghw f:=existsb(fun k=>bool_decide(f=k))Yjrv.
Local Example leaf_keeps_keys:
forallb(fun k=>forallb(Qah.entry_ok k Yghw)(functions guestAst) &&
keeps_key k Yghw YaH7)YhqM=true.
Proof. vm_compute;reflexivity. Qed.
Local Example optional_keeps_roots:
forallb(fun k=>forallb(Qah.entry_ok k Yguz)(functions guestAst) &&
keeps_key k Yguz YJZ)YyV=true.
Proof. vm_compute;reflexivity. Qed.

Definition Yd5K {F}(s:state 64 F)lo hi:Prop:=
forall en out present ptr len,
Yl en=Yl s ->
evaluate(YaH7,en)=(Some(panSem.Return(YW1 present ptr len)),out) ->
present<>n2w 0 ->lo<=w2n ptr /\w2n ptr+w2n len<=hi.

Theorem YkOK {F}(s t:state 64 F)hp fp sp lo hi empty code_hash out:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->hi<=w2n hp ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->
Yd5K s lo hi ->
evaluate(Yaez,s)=(Some(panSem.Return out),t) ->
exists root,out=ValWord root /\(root=empty \/lo<=w2n root /\w2n root+32<=hi).
Proof.
intros M Arena Ordered Limit Empty CodeHash Span Run;pose proof(proj1 M)as C.
destruct(YkOU s t out C Run)
as(opt & optdone & account & OptFrame & OptRun & _ & Choice).
pose proof(f_equal(@code _ _)OptFrame:code opt=code s)as Oc.
pose proof(f_equal(@globals _ _)OptFrame:globals opt=globals s)as Og.
assert(Co:code opt=Yi)by congruence.
destruct Choice as[(_ & NoAccount)| (HasAccount & root & -> & Cell)].
- pose proof((proj1(forallb_forall _ _))optional_keeps_roots(strlit "empty_trie_root")
(or_introl eq_refl))as Q.
apply Bool.andb_true_iff in Q as(Closed & Rule).
pose proof(Yao _ _ Closed(YJZ,opt)Co Rule _ _ OptRun)as G.
change(FLOOKUP(globals optdone)(strlit "empty_trie_root")=FLOOKUP(globals opt)(strlit "empty_trie_root"))in G.
rewrite Og,Empty in G;rewrite G in NoAccount;injection NoAccount as <-.
exists empty;exact(conj eq_refl(or_introl eq_refl)).
- destruct(YkOk opt optdone(ValWord account)Co OptRun)
as(leaf & leafdone & present & ptr & len & Start & LeafRun & [(_ & E & _)|(Present & cut & last & Leaf & Cut & Call & CutMem)]).
{ injection E as E;contradiction. }
assert(Frame:Yl leaf=Yl s)by exact(eq_trans Start OptFrame).
pose proof(f_equal(@code _ _)Frame:code leaf=code s)as Lc.
pose proof(f_equal(@globals _ _)Frame:globals leaf=globals s)as Lg.
pose proof(f_equal(@memaddrs _ _)Frame:memaddrs leaf=memaddrs s)as Ld.
pose proof(f_equal(@globals _ _)Cut:globals cut=globals leafdone)as CutG.
pose proof(f_equal(@memaddrs _ _)Cut:memaddrs cut=memaddrs leafdone)as CutD.
pose proof(f_equal(@code _ _)Cut:code cut=code leafdone)as CutC.
assert(Cl:code leaf=Yi)by congruence.
assert(Cu:code cut=Yi)
by exact(eq_trans CutC(eq_trans(evaluate_code_invariant _ _ _ _ LeafRun)Cl)).
destruct(YkPL cut last present ptr len(ValWord account)Cu Leaf Call)
as(dec & fin & dst & value & Addr & Heap & G & _ & DecC & Domain & Room & Cap & P & N & Dst & Decode & End).
injection Addr as <-.
destruct(Span leaf leafdone present ptr len Frame LeafRun Present)as(Low & Fit).
assert(Keys:forall k,List.In k YhqM ->FLOOKUP(globals cut)k=FLOOKUP(globals s)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))leaf_keeps_keys k In)as Q.
apply Bool.andb_true_iff in Q as(Closed & Rule).
rewrite CutG,<-Lg.
exact(Yao _ _ Closed(YaH7,leaf)Cl Rule _ _ LeafRun). }
assert(Hp:FLOOKUP(globals cut)(strlit "heap_ptr")=Some(ValWord hp)).
{ rewrite CutG.
exact(Yd7s leaf leafdone hp _ Cl
ltac:(rewrite Lg;exact(proj1 Arena))LeafRun). }
rewrite Hp in Heap;injection Heap as <-.
assert(Fp:FLOOKUP(globals cut)(strlit "frame_mem_ptr")=Some(ValWord fp))
by(rewrite(Keys(strlit "frame_mem_ptr")ltac:(cbn;auto));exact(proj1(proj2 Arena))).
assert(Sp:FLOOKUP(globals cut)(strlit "scratch_ptr")=Some(ValWord sp))
by(rewrite(Keys(strlit "scratch_ptr")ltac:(cbn;auto));exact(proj2(proj2 Arena))).
set(next:=Yaa hp(n2w 56))in *.
assert(Dir:YaL dec next fp sp)
by(unfold YaL;rewrite G,!FLOOKUP_UPDATE;exact(conj eq_refl(conj Fp Sp))).
assert(Next:YbK next fp sp).
{ destruct Ordered as(At & Top & Bottom & Ord & EndSp & Ah & Af & As).
specialize(Room Top);change(w2n Yy)with scratchStart in Cap.
unfold YbK;repeat split;try assumption;try lia;unfold next,Yaa;apply aligned_align. }
assert(Within:hi<=w2n next).
{ specialize(Room(proj1(proj2 Ordered)));lia. }
assert(MapDec:mapped dec).
{ split;[exact DecC|];rewrite Domain,CutD,(proj1(evaluate_invariants _ _ _ _ LeafRun)),Ld;exact(proj2 M). }
assert(E:FLOOKUP(globals dec)(strlit "empty_trie_root")=Some(ValWord empty))
by(rewrite G,FLOOKUP_UPDATE,Keys by(cbn;auto);exact Empty).
assert(H:FLOOKUP(globals dec)(strlit "empty_code_hash")=Some(ValWord code_hash))
by(rewrite G,FLOOKUP_UPDATE,Keys by(cbn;auto);exact CodeHash).
destruct(YkNP dec fin next fp sp ptr len hp lo hi empty code_hash value
MapDec Dir Next P N Dst Low Fit Within E H Decode)as(key & Word & Range).
unfold Yj in Cell,Word;rewrite CutMem,End,Word in Cell;injection Cell as <-.
exists key;exact(conj eq_refl Range).
Qed.
End Qcta.

Module Qds8.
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
Import Qbzx QaGS QaL QwB Qnk QJ Qaf QaM Qac QJ6 Qa0T Qcta QN QT QU QaB Qav Qou QcJ QbD Qc2.

Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Yfl8:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ws");Const(n2w 24)]).
Definition Yd7v:=[Yfl8;Var Local(strlit "h")].
Definition Yd7y:prog 64:=DecCall(strlit "r")(Comb[One;One;One])
(strlit "trie_lookup")Yd7v YeEQ.
Definition Yd7x(p:prog 64):bool:=
match p with DecCall _ _ name _ _=>bool_decide(name=strlit "trie_lookup")|_=>false end.

Local Example account_lookup_path:
prefix_target Yd7x[]YaH7=Some Yd7y.
Proof. vm_compute;reflexivity. Qed.

Local Example account_lookup_decl:
FLOOKUP Yi(strlit "trie_lookup")=
Some([(strlit "root",One);(strlit "key_hash32",One)],
(Yh guestFn_trie_lookup,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Theorem YkNu {F}(s t:state 64 F)out:
code s=Yi ->
evaluate(YaH7,s)=(Some(panSem.Return out),t) ->
exists caller entry final ws root key,
reached YaH7 s Yd7y caller /\
FLOOKUP(globals caller)(strlit "ws")=Some(ValWord ws) /\
memory caller(ws+n2w 24)%w=panSem.Word root /\
code entry=Yi /\
reached YaH7 s(Yh guestFn_trie_lookup)entry /\
Ya entry(strlit "root")root /\Ya entry(strlit "key_hash32")key /\
evaluate(Yh guestFn_trie_lookup,entry)=(Some(panSem.Return out),final) /\
caller_path Yd7x Yd7y caller YaH7 s /\
Yl entry=Yl caller.
Proof.
intros C Run.
destruct(YgP _ _ _ _ account_lookup_path _ _ _ _ _(reached_root _ s)Run)
as(caller & last & Path & Site & _ & Eval).
destruct(YAU _ _ _ _ _ _ _ _ _ _ Site Eval)
as(vs & body & ls & shape & val & z & ret & Args & Lookup & At & Read & _ & Tail).
change(extra.OPT_MMAP(eval caller)Yd7v=Some vs)in Args.
cbn[Yd7v extra.OPT_MMAP]in Args.
destruct(eval caller Yfl8)as[root_value|]eqn:R;[|discriminate Args].
destruct(eval caller(Var Local(strlit "h")))as[key_value|]in Args;[|discriminate Args].
destruct(Yhm _ _ _ R)as(root & ->);injection Args as <-.
rewrite(YN _ _ C _ _ Site)in Lookup.
unfold lookup_code in Lookup;rewrite account_lookup_decl in Lookup.
destruct(_ && _)%bool eqn:Shapes in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
apply Bool.andb_true_iff in Shapes as[_ Shapes];apply bool_decide_spec in Shapes.
assert(KeyShape:shape_of key_value=One).
{ inversion Shapes as[|a b xs ys _ Good];subst.
inversion Good as[|c d cs ds K _];symmetry;exact K. }
destruct(Ye4 key_value KeyShape)as(key & ->).
destruct(YarT _ _ _ R)as(address & A & _ & Root).
cbn[eval extra.OPT_MMAP]in A.
destruct(FLOOKUP(globals caller)(strlit "ws"))as[[[ws]| |]|]eqn:Ws in A;try discriminate A.
change(Some(ValWord(ws+(n2w 24+n2w 0))%w)=Some(ValWord address))in A.
rewrite(proj1 WORD_ADD_0)in A;injection A as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(exit_entry:=st)in * end.
unfold YeEQ in Tail.
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>
destruct(YaB p q exit_entry ret out eq_refl Tail)as(released & Release & End)end.
destruct(YbI _ _ _ _ _ Release I)as(_ & _ & _ & _ & _ & last_release & _ & _ & _ & _ & ->).
unfold loc in End;rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End.
assert(Binding:FLOOKUP(locals exit_entry)(strlit "r")=Some val)
by(unfold exit_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[set_locals locals]in End;rewrite Binding in End.
destruct(_<=?_)in End;[injection End as Value _;subst val|discriminate End].
lazymatch type of Read with evaluate(_,?st)=_=>set(entry:=st)in * end.
exists caller,entry,z,ws,root,key;repeat split;try assumption;try reflexivity.
exact(YN _ _ C _ _ At).
Qed.
End Qds8.

Module Qctb.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qds1 Qds8 QJ6 QaU5 Qbzx QwB Qnk QaGS QaL QaDh Qay1 Qfh Qtq Qbu Qci Qac Qcta QbaI Qaw QbY Qan QaS QQ QN QT Qad QZ Qae.

Open Scope N_scope.

Local Example account_leaf_uses_hash_prefix:
before_mark Yd7x YaH7=YcGu.
Proof. reflexivity. Qed.

Local Lemma YlPa(bound:word 64)floor kinds live:
YjG(w2n bound)live kinds ->YLV 0 floor kinds live ->
forall a,YfjZ kinds live a ->floor<=w2n a.
Proof.
intros Layout Sep.
assert(Above:forall node,live node ->floor<=w2n node).
{ intros node In;destruct(Sep node In)as[Bad|Good];[|exact Good].
destruct(kinds node);cbn[Yde]in Bad;lia. }
assert(Offset:forall node off,live node ->off+8<=Yde(kinds node) ->
floor<=w2n(node+n2w off)%w).
{ intros node off In Fit;pose proof(Above node In);pose proof(proj1 Layout node In).
rewrite Yq by(pose proof(w2n_lt bound);lia);lia. }
intros a[Shape|Value].
- change(YaeC kinds live a)in Shape.
destruct Shape as(node & In & [->|Other]);[exact(Above node In)|].
destruct(kinds node)eqn:Kind in Other;try contradiction.
+ subst a;apply Offset;[exact In|now rewrite Kind].
+ destruct Other as(i & Small & ->);unfold slot_address.
apply Offset;[exact In|rewrite Kind;cbn[Yde];lia].
- change(YbRW kinds live a)in Value.
destruct Value as(node & off & In & At & [->| ->]);
apply Offset;[exact In| |exact In|];
destruct(kinds node);cbn[YRi Yde]in *;try discriminate At;
injection At as <-;lia.
Qed.

Theorem YdN5 {F}(s:state 64 F)hp ws nib lo hi:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
YbY s Yc3 Yc2 YF ->
Y1N s ws lo hi ->w2n YF<=w2n ws ->
FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->
Yd5K s lo hi.
Proof.
intros M Heap Limit Scratch Forest WsLow Nib NibLow en out present ptr len Frame Run Hit.
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as MemEn.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as GlobEn.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact M).
destruct(YkNu en out _(proj1 Me)Run)
as(caller & entry & final & found_ws & root & key & At & Found & AtRoot & Code & Visit & R & K &
Lookup & Prefix & EntryFrame).
destruct(YfW _ _ _ _ _ Prefix)as(mid & Before & Data).
rewrite account_leaf_uses_hash_prefix in Before.
assert(HeapEn:Yo en hp)by(unfold Yo;now rewrite GlobEn).
assert(ScratchEn:YbY en Yc3 Yc2 YF)
by(unfold YbY;now rewrite GlobEn).
assert(ForestEn:Y1N en ws lo hi).
{ unfold Y1N,YnC;rewrite MemEn,GlobEn;exact Forest. }
destruct(YhuK en mid hp Me HeapEn Limit ScratchEn Before)
as(HeapMid & (Lower & LimitMid) & Keep).
pose proof(f_equal fst Data:memory mid=memory caller)as Mem.
pose proof(f_equal snd Data:globals mid=globals caller)as Globals.
assert(Funded:YaG(w2n hp)(globals caller)).
{ rewrite <-Globals;exists(Yaa hp(n2w 32));split;[exact HeapMid|lia]. }
pose proof(Yfmh en mid(strlit "ws")(or_introl eq_refl)(proj1 Me)Before)as Key.
pose proof(Yb7m en caller ws hp lo hi ForestEn HeapEn Funded
ltac:(now rewrite <-Globals) (fun a A B=>eq_trans(eq_sym(f_equal(fun m=>m a)Mem))(Keep a ltac:(lia)B)))
as Published.
destruct Published as(bound & kinds & live & child & World & Root & _ & (Blocks & Graph & Values) & Sep & Live).
assert(found_ws=ws)by(rewrite World in Found;now injection Found);subst found_ws.
assert(root=child)by(rewrite Root in AtRoot;now injection AtRoot);subst root.
pose proof(f_equal(@memory _ _)EntryFrame:memory entry=memory caller)as EntryMem.
pose proof(f_equal(@globals _ _)EntryFrame:globals entry=globals caller)as EntryGlob.
pose proof(Yfmh en mid(strlit "mpt_nib_scratch")(or_intror eq_refl)(proj1 Me)Before)as Shift.
assert(NibEntry:FLOOKUP(globals entry)(strlit "mpt_nib_scratch")=Some(ValWord nib))
by(rewrite EntryGlob,<-Globals,Shift,GlobEn;exact Nib).
assert(Fits:w2n nib+64<=dimword 64)by(pose proof(w2n_lt ws);lia).
assert(Apart:forall a,YfjZ kinds live a ->w2n a+8<=w2n nib \/w2n nib+64<=w2n a).
{ intros a A;right;pose proof(YlPa bound(w2n ws+40)kinds live Blocks Sep a A);lia. }
apply(proj2(YkPd entry final kinds live child key nib lo hi present ptr len
Code ltac:(now rewrite EntryMem)ltac:(now rewrite EntryMem)Live R K NibEntry Fits Apart Lookup Hit)).
Qed.
End Qctb.

Module QbXU.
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
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Lemma cache_transfer {F}(x y:state 64 F)hp ws item:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->
YbR x hp ws item ->YbR y hp ws item.
Proof.
intros E D B(Binding & (Domain & WordAt) & Size & Older & Ready).
pose proof(f_equal fst E)as Mm;pose proof(f_equal snd E)as Gg;cbn in Mm,Gg.
split;[rewrite Gg;exact Binding|split].
- split;[rewrite D;exact Domain|unfold Yj in *;rewrite Mm;exact WordAt].
- split;[exact Size|split;[exact Older|]].
destruct Ready as(Base & Width & Wide & Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Yfr x y hp hp _ _ _(table_lanes item)_ Contents(N.le_refl _)Width eq_refl D B _).
intros b len a _ _;rewrite Mm;reflexivity.
Qed.
Lemma ws_slot_eval {F}(e:state 64 F)hp ws item:YbR e hp ws item ->
eval e(panLang.Load One(Op asm.Add[Var Global(strlit "ws");panLang.Const(n2w 32)]))=Some(ValWord(Yv item)).
Proof.
intros(Binding & (Domain & WordAt) & _).
cbn. rewrite Binding. cbn.
assert(Z:(n2w 32+n2w 0)%w=(n2w 32:word 64))by(vm_compute;reflexivity). rewrite Z.
unfold Yj in WordAt. destruct(classical_dec _)as[_|No];[rewrite WordAt;reflexivity|exfalso;exact(No Domain)].
Qed.
Example trie_tables:
FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)) /\ FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)) /\ arithmetic_reader 8(strlit "htab_get")=true.
Proof. split;[|split];vm_compute;reflexivity. Qed.

 

Local Lemma seq_child_cases {F} a b(u:state 64 F)q x:lchild(Seq a b)u q x ->(q=a /\x=u) \/(q=b /\evaluate(a,u)=(None,x)).
Proof. intros St;inversion St;subst;[left|right];split;auto. Qed.



Lemma dec_child {F} k sh ex q(s:state 64 F)r t:lchild(Dec k sh ex q)s r t ->
r=q /\exists val,eval s ex=Some val /\t=set_var k val s.
Proof. intros St;inversion St;subst;split;[reflexivity|];eexists;split;[eassumption|reflexivity]. Qed.

Ltac bad_name H:=exfalso;first[discriminate H|(vm_compute in H;discriminate H)].




 
Definition Ychh {F}(e t:state 64 F)(hp ws:word 64)(owns:word 64->N->Prop):=
exists stop item',Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\YbR t stop ws item' /\
Yat owns item' /\forall b len a,owns b len ->YA b len a ->memory t a=memory e a.
Lemma YfyI {F}(e x y:state 64 F)hp ws owns:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->
Ychh e x hp ws owns ->Ychh e y hp ws owns.
Proof.
intros E D B(stop & it & P & S & C & A & K).
pose proof(f_equal fst E)as Mm;pose proof(f_equal snd E)as Gg;cbn in Mm,Gg.
exists stop,it;split;[unfold Yo in *;rewrite Gg;exact P|split;[exact S|split;[exact(cache_transfer x y stop ws it E D B C)|split;[exact A|]]]].
intros b len a O W;rewrite Mm;exact(K b len a O W).
Qed.

Theorem YlTu {F}(e t:state 64 F)root hp fp sp ws item owns v:
mapped e ->Ya e(strlit "root")root ->YbR e hp ws item ->YaL e hp fp sp ->YbK hp fp sp ->
w2n hp<=w2n Yy ->sourceBase<=w2n ws ->Yat owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
Yb5 32(Ya1q ws owns)root ->
evaluate(Yh guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->
Ychh e t hp ws owns.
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
assert(Base:Ychh e e hp ws owns).
{ exists hp,item;split;[exact(proj1 P)|split;[lia|split;[exact Cache|split;[exact Ap|intros;reflexivity]]]]. }
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(Yf6(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
destruct(evaluate_invariants _ _ _ _ B1)as(Du1 & _ & Bu1 & _).
subst t u;apply(YfyI e e);[unfold Yx in *;cbn;rewrite Du;exact Mn1|cbn;rewrite Du1;exact Dn1|cbn;rewrite Bu1;exact Bn1|exact Base].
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
assert(Keep2:forall b len a,owns b len ->YA b len a ->memory mid2 a=memory e a).
{ intros b len a Ob Ca;destruct(Bound b len Ob)as(B88 & _ & Bh);unfold YA in Ca.
rewrite(Ycwy e2 mid2 hp fp sp nv a Me2 P2 O G2 ltac:(lia)).
- change(memory mid a=memory e a);rewrite Mm1;reflexivity.
- intro Bad;subst a.
assert(W24:w2n(n2w 0+n2w 24:word 64)=24)by(vm_compute;reflexivity).
rewrite W24 in Ca;lia. }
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
destruct(Yfjy e3 z3 stop ws item owns root ov v3 Me3 P3 Al(proj2 Span)Ws Cache3 Ap Bound3 Key Hot Hok Hov Run3)
as(stop3 & arrays & P3' & Al3 & Span3 & CacheZ & ApZ & KeepZ).
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(Yf6(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(YP _ e3 _ _ Run3 Me3)))Rt)as Dr end.
destruct(evaluate_invariants _ _ _ _ Rt)as(Dr1 & _ & Br1 & _).
subst t u last u3.
apply(YfyI e z3);[unfold Yx in *;cbn;rewrite Dr;reflexivity|cbn;rewrite Dr1;reflexivity|cbn;rewrite Br1;reflexivity|].
exists stop3,(Ydt item arrays);split;[exact P3'|split;[lia|split;[exact CacheZ|split;[exact ApZ|]]]].
intros b len a Ob Ca;rewrite(KeepZ b len a Ob Ca);change(memory mid2 a=memory e a);exact(Keep2 b len a Ob Ca).
Qed.

 
End QbXU.

Module Qcaa.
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

Import Qbx QU Qan QbY QQ Qab Qctb QaU5 QJ QN Qar Qanc Qcta QbaX Qad Qaw Qae QcX QbXU.
Import QbT Qdp QaMS Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Theorem YlDj {F}(e t:state 64 F)root hp fp sp ws item(owns:word 64->N->Prop)v:
mapped e ->Ya e(strlit "root")root ->YbR e hp ws item ->
YaL e hp fp sp ->YbK hp fp sp ->
w2n hp<=w2n Yy ->sourceBase<=w2n ws ->
Yat owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
88<=w2n root ->w2n root+32<=w2n ws ->
evaluate(Yvb,e)=(Some(panSem.Return v),t) ->
Ychh e t hp ws owns.
Proof.
intros M R C A O Lim Low Sep Bounds L U Run.
set(X:=fun(b:word 64)len=>owns b len \/ (b=n2w 88 /\len=w2n ws+40-88)).
pose proof C as(_ & _ & _ & Before & Ready).
assert(Apart:Yat X item).
{ intros b len c k[I|(-> & ->)]Sg;[exact(Sep b len c k I Sg)|].
left;pose proof(proj1(Yc1 e hp item c k Ready Sg));change(w2n(n2w 88:word 64))with 88;lia. }
assert(Valid:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[I|(-> & ->)];[exact(Bounds b len I)|].
pose proof(proj2(Yc1 e hp item _ _ Ready(or_introl(conj eq_refl eq_refl)))).
change(w2n(n2w 88:word 64))with 88;lia. }
 
assert(Query:Yb5 32(Ya1q ws X)root).
{ assert(Fit:w2n root+32<=dimword 64)by(pose proof(w2n_lt ws);lia).
split;[exact Fit|intros a(j & J & ->)].
exists(n2w 88),(w2n ws+40-88);split;[right;right;split;reflexivity|].
unfold YA;rewrite(Ynn root 32 j Fit J).
change(w2n(n2w 88:word 64))with 88.
assert(First:11<=(w2n root+j)/8)by(change(88/8<=(w2n root+j)/8);apply N.Div0.div_le_mono;lia).
pose proof(N.div_mod(w2n root+j)8 ltac:(discriminate));lia. }
destruct(YlTu e t root hp fp sp ws item X v M R C A O Lim Low Apart Valid
Query Run)as(top & next & Ptr & Grow & Cache & Clear & Keep).
exists top,next;split;[exact Ptr|split;[exact Grow|split;[exact Cache|split]]].
- intros b len c k I;exact(Clear b len c k(or_introl I)).
- intros b len a I;exact(Keep b len a(or_introl I)).
Qed.

Theorem Yd2P {F}(s cache:state 64 F)hp fp sp lo hi(ws:word 64)empty code_hash:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->hi<=w2n hp ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->
Yd5K s lo hi ->
88<=lo ->hi<=w2n ws ->
88<=w2n empty ->w2n empty+32<=w2n ws ->
reached Yxk s Yvb cache ->
exists key,Ya cache(strlit "root")key /\88<=w2n key /\w2n key+32<=w2n ws.
Proof.
intros M Arena Order Bound Default Hash Witness Low High EmptyLow EmptyHigh Into.
destruct(YkOJ s cache(proj1 M)Into)as(en & last & key & Frame & Run & Root).
pose proof(f_equal(@code _ _)Frame:code en=code s)as Code.
pose proof(f_equal(@memaddrs _ _)Frame:memaddrs en=memaddrs s)as Dom.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as Globals.
assert(Map:mapped en)by(split;[rewrite Code;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
assert(Ar:YaL en hp fp sp)by(unfold YaL;now rewrite Globals).
assert(W:Yd5K en lo hi).
{ intros u v present ptr len Fm Eval Hit.
exact(Witness u v present ptr len(eq_trans Fm Frame)Eval Hit). }
destruct(YkOK en last hp fp sp lo hi empty code_hash(ValWord key)
Map Ar Order Bound ltac:(now rewrite Globals)ltac:(now rewrite Globals)W Run)
as(actual & Eq & Span).
injection Eq as <-.
exists key;split;[exact Root|destruct Span as[->|[A B]];lia].
Qed.

Theorem YeUk {F}(s e t:state 64 F)hp fp sp lo hi ws nib empty code_hash item(owns:word 64->N->Prop)v:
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
Yat owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
evaluate(Yvb,e)=(Some(panSem.Return v),t) ->
Ychh e t hp ws owns.
Proof.
intros M A O Layout Forest Floor Nib Room Default Hash Lo Hi Ws EL EH Into
(h & f & p & Ar & Ord) (h' & P & Span & C)Sep Bounds Run.
unfold Yo in P;rewrite(proj1 Ar)in P;injection P as <-.
pose proof(YdN5 s hp ws nib lo hi M(proj1 A)
(proj1(proj2 O))Layout Forest Floor Nib Room)as Leaf.
destruct(Yd2P s e hp fp sp lo hi ws empty code_hash M A O ltac:(lia)
Default Hash Leaf Lo Hi EL EH Into)as(root & R & L & U).
assert(Low:sourceBase<=w2n ws)by(change(2701132496<=w2n ws)in Floor;unfold sourceBase;lia).
assert(Valid:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h)
by(intros b len I;destruct(Bounds b len I)as(Lb & Sz & HiB);lia).
destruct(YlDj e t root h f p ws item owns v(path_mapped _ _ _ _ M Into)R C Ar Ord
(proj1(proj2 Ord))Low Sep Valid L U Run)as(top & next & Ptr & Grow & Ready).
exists top,next;split;[exact Ptr|split;[lia|exact Ready]].
Qed.
End Qcaa.

Module QbJX.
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
Import Qbx QaKE QbOC Qcaa QT Qau Qan Qaj QbY QQ Qab Qai QcL QaU5 QfO QJ Qcn Qac Qaa QN Qar QG Qanc QaAi QakR QbaX Qad Qaw Qae QcX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Y6R {F} root(start:state 64 F)q u v t w z:
reached root start q u ->evaluate(root,start)=(Some(panSem.Return v),t) ->
evaluate(q,u)=(Some(panSem.Return w),z) ->clock t<=clock z.
Proof.
intros Path Run Child.
assert(B:clock(snd(evaluate(root,start)))<=clock(snd(evaluate(q,u)))).
{ clear -Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|exact(YDd _ _ _ _ H)]]. }
rewrite Run,Child in B;exact B.
Qed.

Theorem YlC7 input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item(owns:word 64->N->Prop)ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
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
Yat owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall u last top next,reached Yxk s YSM u ->
Yo u top ->w2n top<=w2n Yy ->YbR u top ws next ->
evaluate(YSM,u)=(Some(panSem.Return ret),last) ->lower<=clock last ->
exists h,Yo last h /\YbR last h ws next) ->
evaluate(Yxk,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,Yo t top /\YbR t top ws next /\Yat owns next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds Tail Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YcEj s t ret(proj1 Ms)Run)as(x & z & v & Read & Frame & Get & Cases).
assert(H:Yo x hp)by(change(Yo(Yl x)hp);rewrite Frame;exact(proj1 A)).
destruct(Ye1J input ctxt s0 k sys x z lower hp hp ws item v D Sys
(Yn _ _ _ _ _ _ At Read)U P H(conj(N.le_refl _)(proj1(proj2 O)))Work(Yv3 s x hp ws item Frame WC)Get
(N.le_trans _ _ _ Time(Y6R _ _ _ _ _ _ _ _ Read Run Get)))as(h & Hz & Bz & Cz & _).
destruct Cases as[Done|(e & y & u & last & out & Into & Entry & Call & Site & Next & Body & Exit)].
- exists h,item;split;[change(Yo(Yl t)h);rewrite Done;exact Hz|exact(conj(Yv3 z t h ws item Done Cz)Sep)].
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
destruct(YeUk s e y hp fp sp lo hi ws nib empty code_hash item owns out Ms A O Layout Forest(proj1 Work)
Nib Room Default Hash Lo Hi W EL EH Into Ae(ex_intro _ h(conj He(conj(proj1 Bz)(Yv3 z e h ws item Entry Cz))))
Sep Bounds Call)as(top & next & Hy & Grow & Cy & Away & _).
assert(Hu:Yo u top)by(change(Yo(Yl u)top);rewrite Next;exact Hy).
destruct(Tail u last top next Site Hu(proj2 Grow)(Yv3 y u top ws next Next Cy)Body
(N.le_trans _ _ _ Time(Y6R _ _ _ _ _ _ _ _ Site Run Body)))as(fin & Hf & Cf).
exists fin,next;split;[change(Yo(Yl t)fin);rewrite Exit;exact Hf|exact(conj(Yv3 last t fin ws next Exit Cf)Away)].
Qed.
End QbJX.

Module Qds9.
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
Import QT QN QJ Qaf Qao Qax Qch Qxk QtD Qae Qtg QCi QA8 Qa0 Qw3 Qee Qff QbY Qan Qad QG QZ QhG Qaa QQ Qbt QU QaL Qg0 QaU QbB.
Import QaQs QbOC Qd8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QBp Qawk QjH Qjr Qah Qdv Qdg QcI Qct.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QbXd QCv.
Import QcWT QcEE QcrR QXN QaO5 Qxk Qax Qbi Qjr QbY Qau QhQ Qpq Qjv.
Import QaBT QvL Qrv Qat QbG Qbk QbJ QcG.
Lemma Yhkg {F} (start:state 64 F)root(wrapper caller:state 64 F)(floor:N)call tail name n mark seqmark allocmark:
let seq:=Seq call tail in let bind:=Ya63 name n seq in
Ypz mark seq ->Ypz seqmark bind ->
excludes_site(YhI mark(Yi6 mark))(fun _=>true)root=true ->
excludes_site(YhI seqmark(Yi6 seqmark))(fun _=>true)root=true ->
mark root=false ->seqmark root=false ->mark call=true ->seqmark seq=true ->
allocmark bind=true ->(forallb(YaE allocmark Qct.writer_family)(functions guestAst)=true) ->
code start=Yi ->reached QG.entry_call start root wrapper ->YBT root=true ->
tail<>call ->Yh guestFn_alloc<>seq ->n<dimword 64 ->
code wrapper=Yi ->YjF(Ykk floor)wrapper ->
reached root wrapper call caller ->
exists dst,Ya caller name dst /\floor<=w2n dst /\w2n dst+n<=w2n Yy.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Floor At.
destruct(QaBT.scoped_sole_parent root mark seq start wrapper caller call Parent S1 S2 Ex Off At Hit)as(mid & Visit & Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(QaBT.scoped_sole_parent root seqmark bind start wrapper mid seq Grand S1 S2 Gex Goff Visit Ghit)as(en & Alloc & Step).
destruct(Yo8 allocmark root wrapper en bind floor Table C FloorCheck Floor Alloc Mark)as(hp & Pointer & Low & Hi).
pose proof(YN _ _ C _ _ Alloc)as Ce.
unfold bind,Ya63 in Step;inversion Step;subst;
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite Ce,Yet in L;destruct(_ && _)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>
destruct(YdK st z(n2w n)rv Ce eq_refl Call)as(dst & Old & Room & End & -> & _)end.
change(Yo en dst)in Old;unfold Yo in Old,Pointer;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.

Example trie_floor:YBT YSM=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlDa {F}(start suffix u t:state 64 F)cap a rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YSM suffix ->
Yo suffix cap ->w2n cap<=w2n Yy ->w2n a+8<=w2n cap ->w2n YF<=w2n a ->
reached YSM suffix Yt1 u ->evaluate(Yt1,u)=(Some(panSem.Return rv),t) ->memory t a=memory u a.
Proof.
intros M B Root H Hi Old Low At Run;pose proof(YN _ _(proj1 M)_ _ Root)as C.
assert(Floor:YjF(Ykk(w2n cap))suffix)by(exists cap;split;[exact H|lia]).
destruct sponge_entry_checks as(Decl & Parents & Mark).
destruct(Ygb Ycbu(fun _=>false)Ydaj Decl Parents YSM suffix u Yt1 C eq_refl eq_refl At Mark)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(Yn _ _ _ _ _ _ Root Visit)as All.
pose proof(YN _ _ C _ _ Visit)as Cc.
destruct(YgNL YSM suffix caller site args C eq_refl Visit Here)as[Hsh|Hsh].
- apply Yduc in Hsh;subst site;cbn[YJ]in Here;destruct Here as[_ <-].
assert(Fresh:exists dst,Ya caller(strlit "h")dst /\w2n cap<=w2n dst /\w2n dst+32<=w2n Yy).
{ apply(Yhkg start YSM suffix caller(w2n cap)YI0 hash_tail(strlit "h")32 hash_site Yb0g YbHE);
first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|exact(proj1 M)|exact Root|exact trie_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst & D & New & Top).
exact(Yc39 caller t(strlit "addr")20 dst a ls rt rv Cc ltac:(vm_compute;reflexivity)D ltac:(lia)Top Low(YbQs start caller YI0 M B eq_refl All)Enter Run).
- apply YfU5 in Hsh;subst site;cbn[YJ]in Here;destruct Here as[_ <-].
assert(Fresh:exists dst,Ya caller(strlit "h")dst /\w2n cap<=w2n dst /\w2n dst+32<=w2n Yy).
{ apply(Yhkg start YSM suffix caller(w2n cap)YcCx YfaY(strlit "h")32 YaR1 YdZB YfaX);
first[exact(proj1 storage_hash_sources)|exact(proj1(proj2 storage_hash_sources))|exact(proj2(proj2 storage_hash_sources))|exact(proj1 M)|exact Root|exact trie_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst & D & New & Top).
exact(Yc39 caller t(strlit "key")32 dst a ls rt rv Cc ltac:(vm_compute;reflexivity)D ltac:(lia)Top Low(Yg81 start caller YcCx M B eq_refl All)Enter Run).
Qed.
End Qds9.

Module Qctc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QanT Qds9 QbOC QT Qah Qan QaL QQ Qcs Qai Qaf QfO QJ Qaa QiO QN QG QaO5 Qad Qae QhV.
Import QdF.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Local Abbreviation body:=YSM.


Definition Yhew(f:funname):=existsb(fun k=>bool_decide(f=k))
(map strlit["trie_lookup";"keccak256";"rlp_validate_items"]).
Local Example suffix_keeps_nibble : keeps_key YaD YsQ body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YffF {F}(start s t:state 64 F)rv nib cap a lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yo s cap ->w2n cap<=w2n Yy ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n YF<=w2n a ->w2n nib+64<=w2n a ->w2n a+8<=w2n cap ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
memory t a=memory s a.
Proof.
intros M Base Root U P H Hi Nib Floor Low End Run Cut.
pose proof(YN _ _(proj1 M)_ _ Root)as C.
refine(Ybo5 body s(Yij a(memory s a))Yhew 14 body C _ ltac:(vm_compute;reflexivity)s t rv(reached_root _ _)Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory s a);change(memory en a=memory s a)in Earlier;rewrite <-Earlier.
pose proof(Yn _ _ _ _ _ _ Root Here)as All.
pose proof(YwH _ _ _ _ Here)as Time;rewrite Run in Time;change(clock t<=clock en)in Time.
unfold Yhew in Q;apply existsb_exists in Q;destruct Q as(fn & In & Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Look(Yh guestFn_trie_lookup).
assert(K:FLOOKUP(globals en)YaD=Some(ValWord nib)).
{ rewrite(proj2(Yam _ _(proj1 nibble_key_checked)body s _ en C suffix_keeps_nibble Here));exact Nib. }
exact(YcCL en z nib a val(YN _ _ C _ _ Here)K Low Done).
- lookup_merge_table_body Look(Yh guestFn_keccak256).
exact(YlDa start s en z cap a val M Base Root H Hi ltac:(lia)ltac:(lia)Here Done).
- lookup_merge_table_body Look(Yh guestFn_rlp_validate_items).
exact(YcCM start en z a lower val M Base All U P ltac:(lia)ltac:(lia)Done).
Qed.
End Qctc.

Module QbJY.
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
Import Qbx QbJX QbOC Qctc QT Qah Qau Qan Qaj Qlj QbY QQ Qab Qai QaU5 QJ Qcn Qcm Qaa QN Qaq Qar QG Qanc QaAi QbaX Qad Qaw Qae QcX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Definition reader_member f:=existsb(fun k=>bool_decide(f=k))Ya92.
Local Example ws_frame:
forallb(Qah.entry_ok(strlit "ws")reader_member)(functions guestAst)=true /\
keeps_key(strlit "ws")reader_member YSM=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yhkl input ctxt s0 k sys s t lower hp ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YSM s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->Yo s hp ->w2n hp<=w2n Yy ->YbR s hp ws item ->
evaluate(YSM,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists h,Yo t h /\YbR t h ws item.
Proof.
intros D start main Sys At U P Work H Limit C Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(proj1(path_mapped _ _ _ _ M Root))as Code.
destruct(Yhk YSM s t(w2n hp)ret Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & Ptr & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists top;split;[exact Ptr|].
refine(YbSG s t hp top ws item C Grow Dom Byte
(Yao _ _(proj1 ws_frame)(YSM,s)Code(proj2 ws_frame)_ _ Run)_).
intros b n a Region Cell.
destruct Work as(Floor & _ & _ & nib & K & Low).
pose proof(YjS input ctxt s0 k sys YSM s D Sys At)as Eq.
destruct C as(_ & _ & _ & End & Ready).
assert(Range:w2n ws<=w2n a /\w2n a+8<=w2n hp).
{ unfold YA in Cell;destruct Region as[(-> & ->)|Seg].
- pose proof(proj2(Yc1 s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia.
- destruct(Yc1 s hp item b n Ready Seg);lia. }
exact(YffF start s t ret nib hp a lower M(Yad _ _ _ D)Root U P H Limit
(eq_trans Eq K)ltac:(lia)ltac:(lia) (proj2 Range)Run Time).
Qed.

Theorem YlC8 input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item(owns:word 64->N->Prop)ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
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
Yat owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
evaluate(Yxk,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,Yo t top /\YbR t top ws next /\Yat owns next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds Run Time.
refine(YlC7 input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item owns ret D Sys At U P
Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds _ Run Time).
intros u last top next Site Hu Lim Cu Body Cut.
exact(Yhkl input ctxt s0 k sys u last lower top ws next ret D Sys(Yn _ _ _ _ _ _ At Site)U P Work Hu Lim Cu Body Cut).
Qed.
End QbJY.

Module Qbgh.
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
Import QbJX QbJY QT Qan Qaj Qlj QbY QQ Qab Qai QaU5 QXN QJ Qcn Qac Qaff Qaa QN Qar QG QaAi QbaX Qad Qaw QcX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YakV {F}(s:state 64 F)ws:=
Y7 s /\
YbY s Yc3 Yc2 YF /\
exists lo hi empty code_hash,Y1N s ws lo hi /\
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) /\
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) /\
88<=lo /\hi<=w2n ws /\88<=w2n empty /\w2n empty+32<=w2n ws.

Theorem Yd9w input ctxt s0 k sys s t lower hp ws item(owns:word 64->N->Prop)ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->Yo s hp ->YbR s hp ws item ->
YakV s ws ->Yat owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,Yo t top /\YbR t top ws next /\Yat owns next.
Proof.
intros D start main Sys At U P Work H WC((h & fp & sp & A & O) & Layout & lo & hi & empty & code_hash & Forest & Default & Hash & Lo & Hi & EL & EH)Sep Bounds Run Time.
unfold Yo in H.
assert(Same:h=hp)by(unfold YaL in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_ & _ & _ & nib & K & Room).
pose proof(YjS input ctxt s0 k sys Yck s D Sys At)as Eq.
destruct(Y8W _ _ _ _ _ s t ret Run)as(b & ls & rt & v & z & last & En & Get & Edge & Tail & Exit).
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(Yxk,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs & _ & L & _);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in *.
assert(Path:reached Yck s Yxk e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(Y6R _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:Y1N e ws lo hi).
{ apply(Yb7m s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(YlC8 input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item owns v D Sys
(Yn _ _ _ _ _ _ At Path)U P Work(Yv3 s e hp ws item eq_refl WC)A O Layout Fe
(eq_trans Eq K)Room Default Hash Lo Hi EL EH Sep Bounds Get Cut)as(top & next & Ptr & Ready & Away).
assert(Frame:Yl t=Yl z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;reflexivity. }
exists top,next;split;[change(Yo(Yl t)top);rewrite Frame;exact Ptr|exact(conj(Yv3 z t top ws next Frame Ready)Away)].
Qed.
End Qbgh.

Module Qctd.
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
Import Qbx Qos Qh0 Q8L Qbgh QY QT Qlj Qai QlC QXN QJ Qcn QN Qaq Qar QG QaUy QaRN Qad Qae QcX.
Open Scope N_scope.
Local Opaque evaluate Yi.


Import SourceSemantics.

Theorem YfoG input ctxt s0 k sys s t lower hp ws item(owns:word 64->N->Prop)ret pl bs msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->Yo s hp ->YbR s hp ws item ->
w2n hp<=w2n Yy ->w2n pl+64<=w2n ws ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->
Yb7 s ws bs ->YjX pl bs msg item ->
YakV s ws ->Yat owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yb7 t ws bs /\
exists top next,Yo t top /\YbR t top ws next /\
Yat owns next /\YjX pl bs msg next.
Proof.
intros D start main Sys At U P Work H Cache Limit PL BM MH(lo & hi & Min & Placed)Locations Reader Away Bounds Run Time.
pose proof Work as(Sponge & _ & _ & nib & K & Floor).
assert(Low:88<=w2n ws)by(change(2701132496<=w2n ws)in Sponge;lia).
pose proof Cache as(_ & (_ & Slot) & _ & Span & Ready).
pose proof(proj2(Yc1 s hp item(Yv item)88 Ready(or_introl(conj eq_refl eq_refl))))as Space.
set(hold:=fun b len=>owns b len \/ (b=ws /\len=w2n(Yv item)-w2n ws) \/
(b=bs /\len=w2n msg+176-w2n bs)).
assert(Sep:Yat hold item).
{ intros b len c width[Own|[(-> & ->)|(-> & ->)]]Seg.
- exact(Away b len c width Own Seg).
- left;pose proof(Ytb s hp item Ready c width Seg);lia.
- destruct(Locations c width Seg);unfold YS;lia. }
assert(Range:forall b len,hold b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[Own|[(-> & ->)|(-> & ->)]];[exact(Bounds b len Own)|lia|].
pose proof(Locations(Yv item)88(or_introl(conj eq_refl eq_refl))).
destruct Placed as(tab & _ & _ & _ & _ & Ptr & Gap & _).
unfold Yj in Slot;rewrite Slot in Ptr;injection Ptr as <-;lia. }
split.
- exists lo,hi;split;[exact Min|].
apply(Yrp s t ws bs lo hi _ Placed Slot Span).
pose proof(YjS input ctxt s0 k sys Yck s D Sys At)as Eq.
pose proof(YFb input ctxt s0 k sys s hp ws item lower hold D Sys At U P H Limit Work Cache Sep
ltac:(rewrite Run;exact Time))as Sites.
intros a L B.
refine(YatZ input ctxt s0 k sys s t ret nib hp a lower hold D Sys At U P H Limit
(eq_trans Eq K)ltac:(lia)ltac:(lia)_ Sites Run Time).
exists ws,(w2n(Yv item)-w2n ws).
split;[right;left;auto|split;[unfold YA;lia|apply Range;right;left;auto]].
- destruct(Yd9w input ctxt s0 k sys s t lower hp ws item hold ret D Sys At U P Work H Cache Reader Sep Range Run Time)
as(stop & next & Ptr & New & Apart).
exists stop,next;split;[exact Ptr|split;[exact New|split]].
+ intros b len c width Own;exact(Apart b len c width(or_introl Own)).
+ intros c width S.
specialize(Apart bs(w2n msg+176-w2n bs)c width(or_intror(or_intror(conj eq_refl eq_refl)))S).
pose proof New as(_ & _ & _ & Gap & Next).
pose proof(Ytb t stop _ Next c width S);unfold YS in Apart;lia.
Qed.
End Qctd.

Module QcY4.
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
Import QcGA QcGB QjB Qtj Q8u QaLN Qas QT Qqa Qan Qp7 Qaj QaD QQ Qcs Qab Qai QXN QJ Qcm Qaa QN Qar QG QaRN Qamo Qad QcX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yhbw input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=YaEx s bs pl rows n bo arr tx log builder msg fence first L in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
YDG s X ->evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
(exists top next,Yo t top /\YbR t top ws next /\
Yat(YcCH s bs pl rows n bo arr tx log builder msg fence first L kb)next) ->
exists next,YbB t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence L next.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time C(top & next & Ptr & Ready & Apart).
destruct(Yhc2 input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret Decl Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time)as(_ & Rt).
pose proof Rs as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Limit & BT & TF & FM & MF & FH & Bs & Ts & _) & _ & Ext & _) & _).
pose proof Rt as(_ & (_ & _ & _ & _ & _ & (hq & o & f & w & Hq & Aq & _ & _ & _ & _ & _ & _ & Bt & Tt & _) & _) & _).
pose proof(Yc7 t top hq Ptr Hq)as E;subst hq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(Yhk Yck s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q & P & Span).
pose proof(Yc7 t top q Ptr P)as Eq;subst q.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(YkL2 s t bs pl rows n bo arr tx log builder msg fence first L kb ws item hp C Ext H
ltac:(intros z Z;rewrite(Yc7 t top z Ptr Z);exact Aq) (eq_trans Bt(eq_sym Bs)) (eq_trans Tt(eq_sym Ts))D Byte).
exists top,next;split;[exact Ptr|split;[exact Span|split;[exact Ready|split;[exact Apart|]]]].
intros b len a Part W.
destruct(Yfbd head s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L hp
Gs Rs H Sponge PL BL After O BA b len Part)as(Lb & Sz & Hi & Above).
pose proof(Above a W).
apply(YatZ input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time].
Qed.
End QcY4.

Module Qdta.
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
Import QaUm QiO ProtectedGlobal Qah Qax Qct Qlb Qd8 QaS Qdg QcI.
Import Qcs.

Theorem YjJ7 {F}(s t:state 64 F)hp ret:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->
exists hash nib,FLOOKUP(globals t)(strlit "empty_trie_root")=Some(ValWord hp) /\
FLOOKUP(globals t)(strlit "empty_code_hash")=Some(ValWord hash) /\FLOOKUP(globals t)YaD=Some(ValWord nib) /\
w2n hp+32<=w2n hash /\w2n hash+32<=w2n nib.
Proof.
intros C H Hi E;change(evaluate(allocation_prefix Yb4g(Seq(Yk2 YaD 64)Ycs6),s)=(Some(panSem.Return ret),t))in E.
destruct(YaB(Yk2(strlit "empty_trie_root")32)_ s t ret eq_refl E)as(a & R & Tail).
destruct(Yr6 s a _ 32 hp C H Hi eq_refl R)as(Aft & AHi & _ & Ga).
set(hash:=Yaa hp(n2w 32))in *.
assert(Ha:Yo a hash)by(unfold Yo;rewrite Ga,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ R)C)as Ca.
destruct(YaB(Yk2(strlit "empty_code_hash")32)_ a t ret eq_refl Tail)as(b & S & Rest).
destruct(Yr6 a b _ 32 hash Ca Ha AHi eq_refl S)as(Bft & BHi & _ & Gb).
set(nib:=Yaa hash(n2w 32))in *.
assert(Hb:Yo b nib)by(unfold Yo;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ S)Ca)as Cb.
destruct(YaB(Yk2 YaD 64)Ycs6 b t ret eq_refl Rest)as(c & Nib & After).
destruct(Yr6 b c _ 64 nib Cb Hb BHi eq_refl Nib)as(_ & CHi & _ & Gc).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Nib)Cb)as Cc.
set(cnext:=Yaa nib(n2w 64))in *.
assert(Hc:Yo c cnext)by(unfold Yo;rewrite Gc,!FLOOKUP_UPDATE;reflexivity).
destruct(YaB YbKn _ c t ret eq_refl After)as(d & Alloc & Tail2).
destruct(Yr6 c d _ 40 cnext Cc Hc CHi eq_refl Alloc)as(_ & DHi & _ & Gd).
set(dnext:=Yaa cnext(n2w 40))in *.
assert(Hd:Yo d dnext)by(unfold Yo;rewrite Gd,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cc)as CodeAfterAllocation.
destruct(YaB YbKo Ybhq d t ret eq_refl Tail2)as(z & Key & Finish).
destruct(Yr6 d z _ 16 dnext CodeAfterAllocation Hd DHi eq_refl Key)as(_ & _ & _ & Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)CodeAfterAllocation)as Cz.
assert(Keep:forall k,call_global_check k(preserves_key k 6)Ybhq=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k K;exact(YbD k _(Ybw k 6)Ybhq K z t _ Cz Finish). }
exists hash,nib;repeat split;try assumption;rewrite Keep by(vm_compute;reflexivity);rewrite Gz,Gd,Gc,Gb,Ga,!FLOOKUP_UPDATE;reflexivity.
Qed.
End Qdta.

Module QcGC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA Qs0.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QbY Qlb.
Import Qf1 Qef.
Import QBu QbR QgF Qbk QaU QcG Qd8 Qct QaS QcL Qai QjZ Qjm Qas7 Qaw Qae QQ Qah Qdg QcI Qa8 Qax Qao QaW Qab Qbz QaN Qbi.
Local Opaque guestAst Yi Ybe.
 
Import SourceSemantics.
Import QajU Qqz QQA Qcn QcX QbY Qdj Qa4 Qar Qaq.
Import Qdta QiO Q5D Qcs Qaw Qah.
Local Example root_prefix_exclusions:forallb(YaE Yid YFF)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma YfuC {F} a b(s dest:state 64 F)p:
code s=Yi ->Yid(Seq a b)=false ->excludes_site Yid YFF a=true ->Yid p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _ root_prefix_exclusions _ _ _ _ C Early Tail);congruence|eauto].
Qed.

Local Example roots_after_mpt:
forallb(fun k=>forallb(Qah.entry_ok k YsQ)(functions guestAst) &&
keeps_key k YsQ YDO) [strlit "empty_trie_root";strlit "empty_code_hash";YaD]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YeNQ {F}(s u:state 64 F)p q t:
mapped s ->base_addr s=n2w sourceBase ->Yid p=true ->
reached QG.entry_call s p u ->reached p u q t ->
exists root hash nib,FLOOKUP(globals t)(strlit "empty_trie_root")=Some(ValWord root) /\
FLOOKUP(globals t)(strlit "empty_code_hash")=Some(ValWord hash) /\FLOOKUP(globals t)YaD=Some(ValWord nib) /\
sourceBase<=w2n root /\w2n root+32<=w2n nib.
Proof.
intros M Base Mark Path Desc;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q0 & t0 & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YaTr Yf2 _ entry u p C eq_refl eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YaTr Ymg _ a u p Ca eq_refl eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YaTr YmB _ b u p Cb eq_refl eq_refl Mark T2)as(c & Sponge & T3).
destruct(YfuC mpt_ssz_start _ c u p(eq_trans(evaluate_code_invariant _ _ _ _ Sponge)Cb)eq_refl eq_refl Mark T3)as(d & Ssz & T4).
pose proof(YP _ _ _ _ Mem M)as Ma.
pose proof(YP _ _ _ _ Sha Ma)as Mb.
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
pose proof(YP _ _ _ _ Ssz Mc)as Md.
destruct(YfuC YBP _ d u p(proj1 Md)eq_refl eq_refl Mark T4)as(e & Mpt & T5).
assert(Arenas:forall p(x y:state 64 F),arena_check Yye p=true ->
mapped x ->Y7 x ->evaluate(p,x)=(None,y) ->Y7 y).
{ intros a0 x y Safe Map A Run;exact(YvL _ YHz a0 Safe x y None Map A Run Logic.I). }
pose proof(Yyi entry a M Base Mem)as Aa.
pose proof(Arenas Ymg a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmB b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac Ssz)as(hp & fp & sp & (Ptr & _) & Low & Hi & _).
pose proof(Yn _ _ _ _ _ _ T5 Desc)as Runtime.
assert(Keep:forall k,List.In k[strlit "empty_trie_root";strlit "empty_code_hash";YaD] ->
FLOOKUP(globals t)k=FLOOKUP(globals e)k).
{ intros k InK;pose proof roots_after_mpt as R;rewrite List.forallb_forall in R.
apply R,Bool.andb_true_iff in InK as(Closed & Safe).
exact(proj2(Yam _ _ Closed _ _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))Safe Runtime)). }
destruct(YbI _ _ _ _ _ Mpt Logic.I)as(vs1 & pc1 & locals1 & sh1 & val1 & z1 & Args1 & Look1 & Run1 & Other1 & Eq1).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look1)as BodyEq.
rewrite BodyEq in Run1.
destruct(YjJ7(set_locals locals1(dec_clock d))z1 hp val1(proj1 Md)Ptr Hi Run1)as(hash & nib & R & H & N & E1 & E2).
assert(GlobalEq:globals e=globals z1).
{ rewrite Eq1;reflexivity. }
exists hp,hash,nib;split.
- rewrite(Keep(strlit "empty_trie_root") (or_introl eq_refl)),GlobalEq;exact R.
- split.
+ rewrite(Keep(strlit "empty_code_hash") (or_intror(or_introl eq_refl))),GlobalEq;exact H.
+ split.
* rewrite(Keep YaD(or_intror(or_intror(or_introl eq_refl)))),GlobalEq;exact N.
* split;[exact Low|lia].
Qed.
End QcGC.

Module QadT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbi QoM QJ Qaf QT QN Qaa Qa3O QpR QbqH Qax QG Qau QQ Qam Qbs Qac QaQ QhZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfa QasI Qpr QaWH Qba Qez Qan Qcs Qah ProtectedGlobal Qpo QbNc QpX QU QbvY.
Local Abbreviation sys:=(Yh guestFn_process_checked_system_transaction).
Import QgF QbR Qbk QaU.
Definition YecK f:=negb(existsb(fun k=>bool_decide(k=f))
[strlit "process_checked_system_transaction";strlit "process_unchecked_system_transaction";strlit "process_general_purpose_requests"]).
Example output_before_system_check:
forallb(cut_entry Yid YHq YecK)(functions guestAst)=true /\
Ye0 Yid YHq YecK QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YabL {F}(start s:state 64 F)p:
code start=Yi ->YHq p=true ->Yid p=false ->
reached QG.entry_call start p s ->
exists out,reached QG.entry_call start Yaq out /\reached Yaq out p s.
Proof.
intros C Target NotCut At;destruct output_before_system_check as(Closed & Allowed).
assert(Fails:Ye0 Yid YHq YecK p=false).
{ destruct p;cbn[Ye0]in *;try rewrite NotCut;try rewrite Target;reflexivity. }
destruct(Yft _ _ _ Closed _ _ _ _ C Allowed Fails At)as(q & out & Mark & Root & Tail).
pose proof(Yc9 Yid _ _ _ _ C Root Mark)as Member.
destruct block_output_dominates_messages as(_ & _ & _ & Unique & _).
rewrite Unique in Member;destruct Member as[<-|[]];exists out;auto.
Qed.
End QadT.

Module QbS1.
Import Qau.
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
Import QbJX QbJY QT Qan Qaj Qlj QbY QQ Qab Qai QaU5 QXN QJ Qcn Qac Qaff Qaa QN Qar QG QaAi QbaX Qad Qaw QcX.
Import Qbgh QcGC QaDk QadT QbR QcL Qax Qiq Qf9 QatJ Qij.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YcbX(p:prog 64):=match p with
|DecCall _ _ name _ _=>bool_decide(name=strlit "ws_get_storage")
|_=>false end.
Local Example YaDp:
forallb(YaE YcbX YlE)(functions guestAst)=true /\
forallb(YaE YcbX Yjl)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yfc9 input ctxt s0 k sys s lower ws bs lo hi:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->lower<=clock s ->
88<=lo ->Yul s ws bs lo hi ->YakV s ws.
Proof.
intros D start main Sys At U P Work Time Lo Forest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
destruct(YabL start sys main(proj1 M)eq_refl eq_refl Sys)as(out & Init & Before).
pose proof(Yn _ _ _ _ _ _ Before At)as Path.
split.
- refine(YkX YcbX start s Yck lower(proj1 YaDp)(proj2 YaDp)
eq_refl eq_refl _ _ _ M Base U P _(Yn _ _ _ _ _ _ Sys At)Time).
+ vm_compute;reflexivity.
+ destruct tag;reflexivity.
+ intros tag tail;destruct tag;reflexivity.
+ vm_compute;reflexivity.
- split;[exact(Yc0o start out s Yaq Yck M Base eq_refl Init Path)|].
destruct(YeNQ start out Yaq Yck s M Base eq_refl Init Path)
as(root & hash & nib & T & H & K & Low & End).
destruct Work as(_ & _ & _ & n & Kn & Fit).
pose proof(eq_trans(eq_sym K)(eq_trans(YjS input ctxt s0 k sys Yck s D Sys At)Kn))as E;injection E as <-.
exists lo,hi,root,hash;split;[exact(YcgH s ws bs lo hi Forest)|].
split;[exact T|split;[exact H|]].
destruct Forest as(_ & _ & _ & High);unfold sourceBase in Low;lia.
Qed.
End QbS1.

Module QaZ5.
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
Import QcGA QcGB Qctd QcY4 QjB Qbgf Qh0 Qtj Q8L Q8u QaLN QbS1 Qht QatJ Qas QT Qadg Qan Qp7 QaD Qcs Qai QXN QJ Qcn QN QG Qaz QaUy Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qar Qbgh.
 
Definition cache_carry(hp:word 64)item next:Prop:=
forall X:word 64->N->Prop,Yat X item ->
(forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
Yat X next.

Theorem YdZu input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=YaEx s bs pl rows n bo arr tx log builder msg fence first L in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
w2n(YE bs)+64<=w2n log ->88<=w2n kb ->w2n kb+32<=w2n pl ->
Yba start ws ->w2n pl+64<=w2n ws ->
Yb7 s ws bs ->YjX pl bs msg item ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence L item ->
evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yb7 t ws bs /\
exists next,YbB t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence L next /\YjX pl bs msg next /\
forall h,Yo s h ->cache_carry h item next.
Proof.
intros D start builder G R X Sys At U P Gs Rs PL BL After O BA Low Sponge Nib Bound KeyGap K88 Kpl Work PW Placed Loc C Sep Run Time.
pose proof(proj1 C)as(hp & H & _ & Limit & _ & Ready).
pose proof Rs as(_ & (_ & _ & _ & _ & _ & (q & _ & _ & _ & Hq & _ & _ & BT & TF & FM & MF & FH & Bs & _) & _) & _).
unfold Yo in Hq;rewrite H in Hq;injection Hq as <-.
pose proof Placed as(beg & last & Min & tab & bound & kinds & live & child & _ & _ & _ & Graph).
assert(Block:QatJ.Yul s ws bs beg last).
{ refine(YbeU s s ws bs beg last bound kinds live child Graph Bs _(proj1 Ready) (fun _ _=>eq_refl)).
exists hp;split;[exact H|lia]. }
pose proof(Yfc9 input ctxt s0 k sys s lower ws bs beg last D Sys At U P Work
(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run))Min Block)as Reader.
set(owns:=YcCH s bs pl rows n bo arr tx log builder msg fence first L kb).
assert(Fit:forall base len,owns base len ->88<=w2n base /\24<=len /\w2n base+len<=w2n hp).
{ intros base len[I|[(-> & ->)|(-> & ->)]].
- destruct(Yfbd head s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L hp
Gs Rs H Sponge PL BL After O BA base len I)as(Lb & Sz & Hi & _);auto.
- pose proof(Qht.YlI bs ltac:(pose proof(w2n_lt hp);lia));lia.
- lia. }
destruct(YfoG input ctxt s0 k sys s t lower hp ws item owns ret pl bs msg D Sys At U P Work
H Ready Limit PW ltac:(lia)ltac:(lia)Placed Loc Reader
(YgU5 s bs pl rows n bo arr tx log builder msg fence first L kb ws item C Sep)Fit Run Time)
as(Pt & top & next & Ptr & New & Apart & Locations).
pose proof(YFb input ctxt s0 k sys s hp ws item lower X D Sys At U P H Limit Work Ready
(Y9i s bs pl rows n bo arr tx log builder msg fence first L ws item kb C Sep)
ltac:(rewrite Run;exact Time))as Sites.
destruct(Yhbw input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret ws item kb D Sys At U P Gs Rs PL BL After O BA Low Sponge Nib Bound Sites Run Time C
(ex_intro _ top(ex_intro _ next(conj Ptr(conj New Apart)))))as(row & Ct & Gap).
pose proof(proj1 Ct)as(h & _ & _ & _ & _ & _ & (_ & A) & _ & _ & R1).
pose proof New as(_ & (_ & B) & _ & _ & R2).
rewrite A in B;injection B as Same.
assert(row=next)by(rewrite <-(YaJI t h row R1),<-(YaJI t top next R2),Same;reflexivity).
subst row;split;[exact Pt|exists next;split;[exact Ct|split;[exact Gap|split;[exact Locations|]]]].
intros h0 P0 X0 Away Bounds.
unfold Yo in P0;rewrite H in P0;injection P0 as <-.
destruct(Yd9w input ctxt s0 k sys s t lower hp ws item X0 ret D Sys At U P Work H Ready Reader Away Bounds Run Time)
as(stop0 & row0 & _ & (_ & (_ & Name) & _ & _ & R0) & Keep).
pose proof New as(_ & (_ & SlotNext) & _). rewrite SlotNext in Name;injection Name as Same0.
assert(row0=next)by(rewrite <-(YaJI t stop0 row0 R0),<-(YaJI t top next R2),<-Same0;reflexivity).
now subst row0.
Qed.
End QaZ5.

Module QvN.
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
Import QJf QjB Qos Qh0 Qa24 Qtj QaZ5 Qpa Q8L QCE Qbt4 Q8u QaWS Qas QY QT QU Qan Qp7 QaD Qlj QQ Qa6 Qsk Q0P Qab Qai QXN QfO QJ Qcn Qac Qaa QN QG Qaz QdZ.
Import Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation original:=(Yh guestFn_get_storage_original).

Lemma YgX {F}(s t:state 64 F)ws bs item kb pl rows n bo arr tx log builder msg fence first:
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yb7 s ws bs ->
(forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
Yb7 t ws bs.
Proof.
intros C(l & h & Min & P)Keep.
pose proof(proj1 C)as(hp & _ & _ & _ & _ & _ & (_ & Slot) & _ & Span & _).
pose proof P as(tab & b & k & v & c & S & Fit & _).
unfold QY.Yj in Slot.
rewrite S in Slot;injection Slot as Eq.
exists l,h;split;[exact Min|].
apply(Yrp s t ws bs l h tab P S);[now rewrite Eq|].
intros a L U;apply Keep;lia.
Qed.

Lemma YnS {F}(s t:state 64 F)ws bs:
Yl t=Yl s ->Yb7 s ws bs ->Yb7 t ws bs.
Proof.
intros E H;change(Yb7(Yl t)ws bs);rewrite E;exact H.
Qed.

Theorem Yb47 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
Ya c(strlit "addr")addr ->
Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YeJ c bs addr ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items item ->
88<=w2n kb ->w2n kb+32<=w2n pl ->w2n pl+64<=w2n ws ->
Yb7 c ws bs ->YjX pl bs msg item ->
G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
Yb7 t ws bs /\exists next,
YbB t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence items next /\YjX pl bs msg next /\
forall base:word 64,(forall x,reached original c Yck x ->
exists h,Yo x h /\w2n base<=w2n h) ->cache_carry base item next.
Proof.
intros D start main builder G R Map Sys At U P Sponge NibOrder Work Addr Order PL Gap After O BA Low Key Cache Sep K88 Kpl PW Placed Loc Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yl y=Yl x ->G x /\R x ->G y /\R y).
{ intros x y Eq(Gx & Rx);split.
- exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcK x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YYe original c c t addr v(reached_root _ _) (proj1 M)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- split;[exact(YnS c t ws bs Frame Placed)|].
exists item;exact(conj(YcD c t ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cache)(conj Sep(conj Loc(fun _ _ _ Clear _=>Clear)))).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(YbzD head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark)After(YhW c mark bs addr Entry Key)Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
pose proof(YaMy mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(YcD c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(YhW c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcD marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Yck,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YDd _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
assert(End:lower<=clock done_)by lia.
assert(Keep:forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory before ptr=memory c ptr).
{ intros ptr L H;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked), (Slab ptr L H).
rewrite(f_equal(@memory 64 _)Entry:memory mark=memory c);reflexivity. }
pose proof(Yn _ _ _ _ _ _ At AtWitness)as Visit.
pose proof Work as(_ & _ & _ & nib & Nib & _).
pose proof(YjS input ctxt s0 k sys Yck before D Sys Visit)as Eq.
pose proof(YgX c before ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Keep a ltac:(lia)H))as Pb.
destruct(YdZu input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v ws item kb D Sys Visit U P Gb Rb PL Before After O BA Low Sponge
(eq_trans Eq Nib) (NibOrder nib Nib)Gap K88 Kpl Work PW Pb Loc Cb Sep Read End)as(Pd & next & Cn & Sn & Locations & Carry).
split;[exact(YnS done_ t ws bs Exit Pd)|].
exists next;split;[exact(YcD done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first Exit Cn)|split;[exact Sn|split;[exact Locations|]]].
intros base Reach X Clear Fit.
destruct(Reach before AtWitness)as(top & Pt & Growth).
apply(Carry top Pt X Clear);intros b z U0;specialize(Fit b z U0);lia.
Qed.
End QvN.

Module QiF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QnJ Qb97 Qpx Qho Qpb QdA Qas Qbj Qa5 QaQ Qc6 QaN QbE Qcy.
Open Scope N_scope.

Import Qlg Qji Qbh QY9 QQK Qa1 Qab QaE QcK Qga QY QbA BBCopy QmK Qac.
Local Opaque evaluate guestAst.


Import QhR.
Definition Yq7 {F}(head:state 64 F)cut:Prop:=
forall x,QbE.driver_prefix head x ->Yal Yap x=true ->
cut<clock x ->Yln x.

 
End QiF.

Module QbC7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qqx QiF QhR Qho Qas QT QaK Qa1 Qc6 Qpb QQ QaQ Qcy Qbp QJ QaW Qac Qaa QN QG QawQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.




Import QbE Qa5 Qbj.
Lemma Ydxh {F}(start sys head x:state 64 F)lower:
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz x ->
lower<=clock(snd(evaluate(main,sys))) ->
exists pre,QbE.driver_prefix head pre /\Yal Yap pre=true /\
lower<clock pre /\Yl x=Yl pre.
Proof.
intros main M Root Path At Time.
destruct(Yls9 start sys head x(proj1 M)Root Path At)as(pre & Prefix & On & Eq).
pose proof(Yn _ _ _ _ _ _ Path(Ycf head pre Prefix))as Visit.
destruct(YeF pre On)as(w & G & Pos & Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick))as Iter.
assert(Cut:lower<clock pre).
{ pose proof(YaN _ _ _ _ Iter)as End.
destruct(evaluate(YU,dec_clock pre))as[r last]eqn:Run.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock last<=clock pre-1)in Le.
change(lower<=clock(snd(evaluate(main,sys))))in Time.
change(clock(snd(evaluate(main,sys)))<=clock last)in End;lia. }
exists pre;exact(conj Prefix(conj On(conj Cut Eq))).
Qed.




Import Qj2.
Import ListNotations.
Definition YbUo:list N:=
[49;59;60;63;71;84;85;160;161;162;163;164;240;241;242;244;245;250;255].

Lemma YevN {F}(x:state 64 F)v:
v<>93 ->YcxA x v ->(forall op,~YaXI x op) ->List.In v YbUo.
Proof.
intros No[W|(_ & Bad)]Safe;[|exfalso;exact(Safe _ Bad)].
assert(Check:forallb(fun n=>existsb(N.eqb n)(93::YbUo))Yfi=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Check v W)as I.
apply existsb_exists in I as(n & In & E);apply N.eqb_eq in E;subst n.
destruct In as[Eq|In];[congruence|exact In].
Qed.
End QbC7.

Module QaDT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qqx QbC7 QiF QhR QT Qke QeJ QaK Qbj Qcc QbQ Qc6 QQ QaQ QbS Qbp Qai QcL QJ Qac QeX Qaa QN QG Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.


Import QbE Qa5.
 
Definition Yut(start head a:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
exists cut pre,lower<=cut /\QbE.driver_prefix head pre /\Yal Yap pre=true /\
cut<clock pre /\Yl a=Yl(dec_clock pre) /\
YAb start head bs pl rows n bo arr tx log buf address msg fence first lo cut /\
Yq7 head cut.

Theorem YUL start sys head a lower bs pl rows n bo arr tx log buf address msg fence first lo:
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz a ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head a lower bs pl rows n bo arr tx log buf address msg fence first lo ->
Y7 a /\YdU a /\
exists root stack ev rec tail l,nested_frames root stack((ev,rec)::tail) /\xinv ev rec tail l a /\
Ycn a bs tx msg fence first((ev,rec)::tail) /\Yab a ev.
Proof.
intros main M Base U P Sys Path At Time(cut & pre & Le & Prefix & On & Strict & Frame & Before & Past).
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
destruct(Before pre Prefix On ltac:(lia))as(((Full & C) & _) & (ev & rec & tail & root & stack & X & N & Spill & _ & _ & Buffer & _) & _).
pose proof(proj1 X)as(Ev & Cur & _).
assert(Cs:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(Yi0 pre a pre root stack ev rec tail l bs tx msg fence first N Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
pose proof(Yn _ _ _ _ _ _ Root(Ycf head pre Prefix))as Visit.
pose proof(YlZ start pre Ycc lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Buf:Yab a ev)by(change(Yab(Yl a)ev);rewrite Frame;exact Buffer).
assert(Aa:Y7 a)by(change(Y7(Yl a));rewrite Frame;exact Arena).
pose proof(proj1(YpZ pre a(Past pre Prefix On ltac:(lia))Frame))as Span.
split;[exact Aa|split;[exact Span|]].
exists root,stack,ev,rec,tail,l;exact(conj N(conj Xa(conj Ca Buf))).
Qed.
End QaDT.

Module Qcte.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qig QcH QJf Qavd Qug Qbt5 Qto QY Qah QR6 QeJ QcK QaK QaxW Qf7 QaE QbQ QdL QQ QbS Qbp Qab QJ Qac Q6C QN Qaq QG Qad Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.



Import ListNotations.

 
Definition Ydln {F}(s:state 64 F)bs tx msg fence first:Prop:=
log_ready s bs tx msg fence first /\
forall ev,YD s ev ->forall l data cap,Yj s ev 88=panSem.Word l ->
Yj s l 0=panSem.Word data ->Yj s l 16=panSem.Word(n2w cap) ->
cap<dimword 64 ->w2n data<scratchStart ->
forall ws item,YaA s ws item ->forall base len,YnD ws item base len ->
YS base len data(8*cap).

Lemma YeGG {F}(s:state 64 F)ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ws item:
Ycp s ev rec ->Yj s ev 88=panSem.Word l ->YD s ev ->
Ydln s bs tx msg fence first ->YaA s ws item ->
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YFi s ev l hp(fun a=>YhQ bs tx msg((old++fresh)++warm)a \/
exists base len,YnD ws item base len /\YA base len a).
Proof.
intros Act Slot E(Res & Extra)Cache Layout.
destruct(Ycy3 s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm
Act Slot(Res ev E)Layout)as(data & count & cap & H & Hi & Vec & Pos & Fit & Low & Top & Gap & Apart).
exists data,count,cap;split;[exact H|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
intros a[Cell|(base & len & R & W)];[exact(Apart a Cell)|].
pose proof Cache as(h & Hh & _ & _ & Ws & Live).
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as <-.
destruct(Ykw s hp ws item Ws Live base len R)as(_ & _ & Bound).
unfold YA in W;split;[lia|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
specialize(Extra ev E l data cap Slot(proj1 Vec)(proj2(proj2 Vec))Small D ws item Cache base len R).
unfold YS in Extra;lia.
Qed.

Theorem Yjw9 {F}(start s t:state 64 F)root stack ev rec tail l op bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached QG.entry_call start Yz s ->
160<=op<=164 ->eval s Yan=Some(ValWord(n2w op)) ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Yab s ev ->Y7 s ->YdU s ->
Ydln s bs tx msg fence first ->
evaluate(Yz,s)=(None,t) ->
YMI start(Yl s)bs pl rows n bo arr tx log builder msg fence first ->
YMI start(Yl t)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Site Range Fetch N X Buf Arena Ready LogReady Call Cache kb Key.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof X as(((E & _) & _) & (Act & _) & _ & L88).
destruct(Yub s ev Buf Arena(Ready ev E))as(H32 & H64 & Gas & Align & _).
assert(K:FLOOKUP(globals s)Yd2=Some(ValWord kb)).
{ pose proof(Yao _ _(proj1(proj2(proj2 evm_startup_checks))) (Yz,s) (proj1 Ms)eq_refl _ _ Call)as Eq;cbn[snd]in Eq;rewrite <-Eq;exact Key. }
destruct(Cache kb K)as(ws & item & Work & Record & Input).
exists ws,item;split;[exact Work|split;[exact Record|]].
refine(YcD t(Yl t)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl _).
destruct(YcD(Yl s)s ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Input)
as(Live & Apart & KeyBuf & hp & old & fresh & warm & Layout & Sep).
pose proof(YeGG s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ws item Act L88 E LogReady Live Layout)as Storage.
destruct(Y3N start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch
Ms N X Buf Arena(Ybo _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)
as(_ & Bs & Ts & Keep & _ & stop & Ptr & Al & Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
split.
- destruct Live as(h & H & _ & _ & Low & C).
pose proof(proj1 Layout)as H0;unfold Yo in H,H0;rewrite H0 in H;injection H as <-.
exists stop;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Bounds)|split;[exact Low|]]]].
refine(Yh4 s t hp stop ws item C(proj1 Bounds)_ D B _).
+ exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Call).
+ intros base len a R W;apply Keep;right;exists base,len;auto.
- split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
exact(Yqk s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Layout Ptr Al Bounds Bs Ts D B(fun a A=>Keep a(or_introl A))).
Qed.
End Qcte.

Module QbJZ.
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
Import Qcte QcH QjB QuW Qb3o Qbt5 QaBF QbGt Q8u Qas QeJ QuV Qp7 QaxW Qr3 QaD QdL Qbf QN Qaq Qar Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QblB QME.
Lemma YjyT {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top os fs wm:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yf5 s bs pl rows n bo arr tx log builder msg fence first top os fs wm ->
hp=top /\old=os /\fresh=fs /\warm=wm.
Proof.
intros(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & T & W & (E & _) & _)
(P & _ & _ & _ & _ & _ & _ & _ & _ & _ & O' & T' & W' & (E' & _) & _).
split;[unfold Yo in H,P;rewrite H in P;now injection P|].
split.
- refine(YuV s hp top bs _ old os O O' _ _).
+ intros q I;exact(proj1(E q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
+ intros q I;exact(proj1(E' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- split.
+ refine(YuV s hp top tx _ fresh fs T T' _ _).
* intros q I;exact(proj1(E q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
* intros q I;exact(proj1(E' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
+ refine(YuV s hp top msg _ warm wm W W' _ _).
* intros q I;exact(proj1(E q(in_or_app _ _ _(or_intror I)))).
* intros q I;exact(proj1(E' q(in_or_app _ _ _(or_intror I)))).
Qed.

Definition YaIi {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
Ydln s bs tx msg fence first /\
YbnS s bs pl rows n bo arr tx log buf address msg fence first lo.

Lemma YdVE {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:
YaZU s ->YaIi s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros S;split.
- split;intros ev A l data cap Slot Data Cap Small D;pose proof(S ev A l data Slot Data);lia.
- now left.
Qed.

Lemma Ygk0 {F}(s:state 64 F)ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo L0 ws item kb hp old fresh warm:
let builder:=BuilderKeyBuffer buf in
xinv ev rec tail l s ->w2n log+YH<=w2n tx ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Ygj bs pl bo tx log msg fence L0 item ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 ->
YaIi s bs pl rows n bo arr tx log buf address msg fence first lo ->
exists L,Ygj bs pl bo tx log msg fence L item /\
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
YFi s ev l hp(fun a=>Y5W bs tx msg log(L++(old++fresh)++warm)a \/w2n a+8<=w2n bs \/
exists base len,YnD ws item base len /\YA base len a).
Proof.
intros builder X After Prefix Lay Gap0 Live((_ & Extra) & Ready).
pose proof(proj1(proj1(proj1 X)))as E.
pose proof X as(_ & _ & _ & L88).
pose proof Live as(prior & (rn & State) & Floor).
destruct(YftU s ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo X After
(ex_intro _ prior(conj(ex_intro _ rn(ex_intro _ L0 State))Floor))Ready)
as(R & top & os & fs & wm & Rows & Lookup & Storage).
destruct(YjyT s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top os fs wm Lay Lookup)
as(<- & <- & <- & <-).
destruct(YafV s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 R Live Rows)
as(items & Common & Sub).
exists items;split.
{ intros b k c len J Seg;apply(Gap0 b k c len);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(r & Hit & S)]]]]]]];try tauto.
do 7 right;exists r;exact(conj(proj1(Sub r Hit))S). }
split;[exact Common|].
pose proof Lay as(_ & _ & _ & BT & TF & _).
destruct Storage as(data & count & cap & Pt & Hi & Vec & Pos & Fit & Low & Top & Gap & Clear).
exists data,count,cap;refine(conj Pt(conj Hi(conj Vec(conj Pos(conj Fit(conj Low(conj Top(conj Gap _)))))))).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
intros a[Cell|[U|(base & len & Reg & W)]].
+ apply Clear;left.
destruct Cell as[[B|[T|[M|(r & b & len & I & Seg & Cell)]]]|J];try solve[unfold Y5W,YhQ;tauto].
left;right;right;right;exists r,b,len;split;[|auto].
apply in_or_app;apply in_app_or in I as[I|I];[left;exact(proj2(Sub r I))|now right].
+ apply Clear;right;lia.
+ pose proof(proj1 Prefix)as(h & Hh & _ & _ & Ws & Cache).
unfold Yo in Pt,Hh;rewrite Pt in Hh;injection Hh as <-.
destruct(Ykw s hp ws item Ws Cache base len Reg)as(_ & _ & Bound).
unfold YA in W;split;[lia|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
specialize(Extra ev E l data cap L88(proj1 Vec)(proj2(proj2 Vec))Small D ws item(proj1 Prefix)base len Reg).
unfold YS in Extra;lia.
Qed.
End QbJZ.

Module Qciq.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import BBCopy Qig QcH Qakg Qqx QaDT Qavd QbJZ QaKF QaBF QiF QvN Qvg Qas QT Qah QcK QaK QaD QdL QQ QaQ Qbp Qab Qai QJ Qaa QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Theorem YjxQ start sys head s t lower op bs pl rows n bo arr tx log buf address msg fence first lo kb:
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->160<=op<=164 ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
YaIi s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros main builder M Base U P Root Path At Time Funding Range Fetch Call After Ready
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live).
pose proof Prefix as(Cache & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time Funding)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1(proj1 X)))as E.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ygk0 s ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo L0 ws item kb hp old fresh warm
X After Prefix Lay Gap0 Live Ready)as(L & Gap & Rows & Storage).
destruct(Yub s ev Buf Arena(Copy ev E))as(H32 & H64 & Gas & Align & _).
pose proof(Y3N start s t root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Ms N X Buf Arena(Ybo _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Foot.
pose proof Foot as(St & Bs & Ts & Keep & High & top & Pt & Al & Span).
pose proof(YQp s t _ Ms Fetch(YbJu op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _).
assert(LK:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a Hit;apply Keep;left;left.
destruct Hit as[B|[T|[Msg|(row0 & b & len & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists row0,b,len;split;[apply in_or_app;now right|auto]. }
exists ws,item,L;split;[exact Work|split;[exact PW|split]].
- apply(YgX s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros a _ End;apply Keep;right;now left.
- split;[exact Loc|split].
2:{ split;[exact Gap|].
exact(Ybue s t ev rec bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L
Rows Lay After Dom Byte J(conj St(conj Bs(conj Ts(conj(fun a K=>Keep a(or_introl K))(proj2(proj2(proj2(proj2 Foot))))))))). }
split.
+ destruct Cache as(h & H0 & _ & _ & Low & C0).
unfold Yo in H,H0;rewrite H in H0;injection H0 as <-.
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(Yh4 s t hp top ws item C0(proj1 Span)_ Dom Byte _).
* exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Call).
* intros base len a R W;apply Keep;right;right;exists base,len;auto.
+ split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(Yqk s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte LK).
Qed.
End Qciq.

Module Qbib.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qqx QbC7 QiF QhR QT Qke QeJ QaK Qbj Qcc QbQ Qc6 QQ QaQ QbS Qbp Qai QcL QJ Qac QeX Qaa QN QG Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.


Theorem funded_frame start sys head a lower bs pl rows n bo arr tx log buf address msg fence first lo:
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz a ->
lower<=clock(snd(evaluate(main,sys))) ->
YAb start head bs pl rows n bo arr tx log buf address msg fence first lo lower ->
Yq7 head lower ->
Y7 a /\YdU a /\
exists root stack ev rec tail l,nested_frames root stack((ev,rec)::tail) /\xinv ev rec tail l a /\
Ycn a bs tx msg fence first((ev,rec)::tail) /\Yab a ev.
Proof.
intros main M Base U P Sys Path At Time Before Past.
destruct(Ydxh start sys head a lower M Sys Path At Time)as(pre & Prefix & On & Strict & Frame).
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
destruct(Before pre Prefix On ltac:(lia))as(((Full & C) & _) & (ev & rec & tail & root & stack & X & N & Spill & _ & _ & Buffer & _) & _).
pose proof(proj1 X)as(Ev & Cur & _).
assert(Cs:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(Yi0 pre a pre root stack ev rec tail l bs tx msg fence first N Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
pose proof(Yn _ _ _ _ _ _ Root(Ycf head pre Prefix))as Visit.
pose proof(YlZ start pre Ycc lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Buf:Yab a ev)by(change(Yab(Yl a)ev);rewrite Frame;exact Buffer).
assert(Aa:Y7 a)by(change(Y7(Yl a));rewrite Frame;exact Arena).
pose proof(proj1(YpZ pre a(Past pre Prefix On ltac:(lia))Frame))as Span.
split;[exact Aa|split;[exact Span|]].
exists root,stack,ev,rec,tail,l;exact(conj N(conj Xa(conj Ca Buf))).
Qed.
End Qbib.

Module QcY5.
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
Import QdV QaA Qf8 Qamw QJf QjB QaLP Qh0 Qa6Q QaUw Qa5t QaAn QvN Qtj Qbh6 Qpa QCE QbOv QaWS QaGd QbeA QahW QaQ8 Qas QY QT QzQ QU Qbd Qdl FirstDirectRows QqH Qt5 Qp7 Qij QaD QQ Qa6 Qsk Q0P Qbn Qac QN Qaq Qar Qa3 Qaz Qby QDy QHF QaO Qbm QaT Qav.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem Yhb9 {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+YH<=w2n tx ->Yah bs tx ->
G s ->R s ->Ya s(strlit "k")(YE bs) ->evaluate(YdR 24 "k",s)=(None,t) ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros builder G R M After Order Before Rows K Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(Yasj s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YFn(YR bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _).
destruct(Ybg s tx _ _ spec Tx Member)as(pre & item & post & Parts & (Slot & _)).
set(tab:=Yv item).
set(key:=YE bs).
destruct(YkP s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 24=Word tab)by(change(Yj(Yl en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:YagF en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
assert(Q:YaLm en O tab key).
{ exact(YcbV head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE(or_introl(or_introl Reg))Order). }
destruct(YaIs en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me
(Yui s en bs tx msg fence first O Entry Tables)Mark Q T Key V Body)as(Final & Protected & _).
pose proof(Yui fin t bs tx msg fence first O Exit Final)as Own.
assert(Keep:forall b len a,O b len ->YA b len a ->memory t a=memory s a).
{ intros b len a U C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Protected b len a U C). }
intros ptr Lp Up;apply(Keep(n2w 88)(w2n bs+80-88)ptr).
- left;left;left;unfold Ybp;do 5 right;auto.
- unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem Ylm3 {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
w2n pl+64<=w2n ws ->88<=w2n pl ->Yb7 c ws bs ->mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YeJ c bs addr ->G c ->R c ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach Yfg c YAo mid /\
evaluate(YAo,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last /\
Yb7 mid ws bs /\
Ya mid(strlit "addr")addr /\YeJ mid bs addr /\YbB mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\G mid /\R mid.
Proof.
intros builder G R PW Base Placed M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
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
assert(Mx:mapped x1)by exact(YP _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YV6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
pose proof(YDo c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(YcK c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc))as Rz.
pose proof(YcK z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rz)as Rx.
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- apply(YgX c mid ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros a La U;rewrite(Yhb9 head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx Rx(YaS _ _ _)Mark a ltac:(lia)U).
change(memory z1 a=memory c1 a);apply U1;left;lia.
- split.
+ destruct(YbI _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(Ya x1(strlit "addr")addr);apply Yav;[discriminate|exact Addr].
+ split.
{ pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YbDe c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(YhW c c1 bs addr eq_refl Key))as Kz.
exact(YcD2 x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
(Yhy z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(YhW z1 x1 bs addr eq_refl Kz) (YP _ _ _ _ Run1 M) (YaS _ _ _)Mark). }
split.
* pose proof(Y0N c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcD c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(YaSl head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(YcD z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark).
* refine(YaEv head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx Rx(YaS _ _ _)Mark).
Qed.
End QcY5.

Module QcY6.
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
Import QJf QjB Qh0 QvN Qtj QaZ5 QcY5 Qpa Q8L QCE Qbt4 Q8u QaWS QahW Qa4i Qas QT QU Qan Qp7 QaD Qlj QQ Qa6 Qsk Q0P Qab Qai QXN QfO QJ Qcn Qac Qaa QN Qa3 QG Qaz Qby QdZ.
Import Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yf3n input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys Yfg c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YeJ c bs addr ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items item ->
88<=w2n kb ->w2n kb+32<=w2n pl ->w2n pl+64<=w2n ws ->
Yb7 c ws bs ->YjX pl bs msg item ->
G c ->R c ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
Yb7 t ws bs /\exists next,
YbB t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence items next /\YjX pl bs msg next /\
forall base:word 64,(forall x,reached Yfg c Yck x ->
exists h,Yo x h /\w2n base<=w2n h) ->cache_carry base item next.
Proof.
intros D start main builder G R Map Sys At U P Sponge NibOrder Work Addr Sk Order PL Gap After O BA Low Key Cache Sep K88 Kpl PW Placed Loc Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yl y=Yl x ->G x /\R x ->G y /\R y).
{ intros x y Eq(Gx & Rx);split.
- exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcK x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(Ylm3 head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
PW ltac:(lia)Placed M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid & last & Lmid & EndRun & Close & Pm & A & Km & Cm & Gm & Rm).
pose proof(Yac _ _ _ _ Lmid)as Mid.
destruct(Yaey Yfg c mid last addr v Mid(proj1(path_mapped _ _ _ _ M Mid))A EndRun)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- pose proof(eq_trans Close Frame)as E.
split;[exact(YnS mid t ws bs E Pm)|].
exists item;exact(conj(YcD mid t ws item kb bs pl rows n bo arr tx log builder msg fence first E Cm)(conj Sep(conj Loc(fun _ _ _ A _=>A)))).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk & Rk).
pose proof(YbzD head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark)After(YhW mid mark bs addr Entry Km)Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
pose proof(YaMy mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(YcD mid mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(YhW mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcD marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(Yfg,c)))<=clock(snd(evaluate(Yck,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YDd _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
assert(End:lower<=clock done_)by lia.
assert(Keep:forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory before ptr=memory mid ptr).
{ intros ptr L H;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked), (Slab ptr L H).
rewrite(f_equal(@memory 64 _)Entry:memory mark=memory mid);reflexivity. }
pose proof(Yn _ _ _ _ _ _ At AtWitness)as Visit.
pose proof Work as(_ & _ & _ & nib & Nib & _).
pose proof(YjS input ctxt s0 k sys Yck before D Sys Visit)as Eq.
pose proof(YgX mid before ws bs item kb pl rows n bo arr tx log builder msg fence first Cm Pm
(fun a L H=>Keep a ltac:(lia)H))as Pb.
destruct(YdZu input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v ws item kb D Sys Visit U P Gb Rb PL Before After O BA Low Sponge
(eq_trans Eq Nib) (NibOrder nib Nib)Gap K88 Kpl Work PW Pb Loc Cb Sep Read End)as(Pd & next & Cn & Sn & Locations & Carry).
pose proof(eq_trans Close Exit)as E.
split;[exact(YnS done_ t ws bs E Pd)|].
exists next;refine(conj(YcD done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first E Cn)(conj Sn(conj Locations _))).
intros base BoundAt X Apart Bounds.
destruct(BoundAt before AtWitness)as(h & Ptr & LowH).
apply(Carry h Ptr X Apart).
intros b len I;specialize(Bounds b len I);lia.
Qed.
End QcY6.

Module QbwA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qlb QT Qax Qct QfC Qf1 QXN Qao QJ QN Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Definition Yd5U(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_storage")
|_=>false end.

Lemma YfjQ:forallb(YaE Yd5U writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ycba {F}(s en:state 64 F)hp:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->
reached(Yh guestFn_op_sload)s Yck en ->
exists top,Yo en top /\w2n hp<=w2n top<=w2n Yy.
Proof.
intros C H Lim At.
assert(Check:excludes_site YlV Yl9(Yh guestFn_op_sload)=true)by(vm_compute;reflexivity).
refine(Ym0(Yh guestFn_op_sload)s(w2n hp)C _ Yd5U YfjQ
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))_ _ At eq_refl).
intros p u args R Here.
pose proof(YaT _ _(proj1 permanent_sponge_checks)_ _ _ _ C Check R)as Absent.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.
End QbwA.

Module Qdtb.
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
Import QJf QjB Qtj Qpa QbGA Qbwx QCE Q8u Qb91 Qiw Qas QY QT Qan Qp7 Qap QaD QdN QQ Qa6 Qsk Q0P Qab Qai Qao QJ Qcn Qaa QN Qa3 QG Qaz Qby QdZ Qae.
Import QvN QcY6 Qh0 Q8L.
Import QaZ5 Qad QbwA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Theorem Ylej input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->Yb7 h ws bs ->YjX pl bs msg cache ->
G h ->R h ->
lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
Yb7 t ws bs /\exists next,
YbB t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence items next /\YjX pl bs msg next /\
(forall base,Yo h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep PW Placed Loc Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YcBL head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx & Rx & Cx & Keys & Shape & Slab).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YbQi h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(YaRR x target args p ls rt(YcV _ _ _ _(proj1 M)At)T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(YgX h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia)H))as Pc.
destruct(Yf3n input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(YhW x c bs target eq_refl(Keys target Key))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep K88 ltac:(lia)PW Pc Loc
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time)as(PlacedOut & nextOut & CacheOut & GapOut & LocOut & Carry).
split;[exact PlacedOut|exists nextOut;split;[exact CacheOut|split;[exact GapOut|split;[exact LocOut|]]]].
intros base Hbase;apply(Carry base).
intros u Path.
pose proof(proj1 Cache)as(cursor & Pcursor & _ & Bound & _).
unfold Yo in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as <-.
destruct(Ycba h u base(proj1 M)Hbase Bound(Yn _ _ _ _ _ _ Body Path))as(top & Pt & Growth & _).
exists top;auto.
Qed.
End Qdtb.

Module Qdtc.
Import QaQ5 Qcs Qdj.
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
Import Qh9 Qd6 Qbe QjB QaLP Qxu QLx QEj QPb QaVh Qtj QaUx Qbez QcsU QaIr QbGA QCE Q8u Qaqw Qa9C Qiw Qas QY QT Qa2 Qjf Qan Qp7 Qap QaD QaV QdN QQ QbZ Qa6 QEi QeV Qsk Qab Qai Qd7 QJ Qcn Qag QaS5 Qaa QN Qa3 QG QBl Qaz Qby QdZ Qae.
Import QvN Qh0 Q8L Q3j Qdtb.
Import QaZ5 Qad QbwA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y01=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ylei input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,reached(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
w2n pl+64<=w2n ws ->Yb7 h ws bs ->YjX pl bs msg cache ->
G h ->R h ->
w2n rec+104<=w2n ev ->YhM h ev rec ->
YNs h rec bs pl rows n bo arr tx log builder msg fence first ev ->
evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yb7 t ws bs /\exists next,
YbB t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence items next /\YjX pl bs msg next /\
(forall base,Yo h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib PW Ph Loc Gh Rh Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YaK3 h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank & Meter & Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun(y:state 64 HostMemory)row=>YbB y ws row kb bs pl rows n bo arr tx log builder msg fence first).
set(LiveCache:=fun y=>Yb7 y ws bs /\exists row,C y row /\
Ygj bs pl bo tx log msg fence items row /\YjX pl bs msg row /\
(forall base,Yo h base ->cache_carry base cache row)).
set(Q:=fun y=>LiveCache y /\G y /\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n Yy)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte((Px & row & Cx & Sx) & Gx & Rx).
split.
{ split.
- apply(YgX x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;now rewrite(f_equal fst Eq:memory y=memory x).
- exists row;split;[|exact Sx].
apply(Yxj ws row kb bs pl rows n bo arr tx log builder msg fence first x y);try assumption.
+ intros;now rewrite(f_equal snd Eq:globals y=globals x).
+ now rewrite(f_equal snd Eq:globals y=globals x).
+ intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Op:Yk5 x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)
(Yx7 x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(proj1 Post). }
refine(YZa(Yh guestFn_op_sload)h Q Move YLG _ M sload_checked r t
(conj(conj Ph(ex_intro _ cache(conj Cache(conj Sep(conj Loc(fun _ _ _ A _=>A)))))) (conj Gh Rh))Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here x body ls rt o z Visit(LiveX & Gx & Rx)En Body Flow.
pose proof(Yac _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
unfold YLG in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YCm _ h x ev rec M Fr site f args Stack Here x body ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_ & Keys & LowW).
split.
{ destruct LiveX as(Px & row & Cx & Sx).
split.
- apply(YgX x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply LowW;lia.
- exists row;split;[|exact Sx].
refine(Yxj ws row kb bs pl rows n bo arr tx log builder msg fence first x z _ _ Dom Byte LowW Cx).
+ intros k' I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+ destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(Ybw _ 7 f((proj1(forallb_forall _ _))stack_ws f(YAd f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ refine(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(Ybw _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YAd f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Hp & A & Lim & _) & _) & _).
refine(Yv0 x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+ constructor;[exact Hp|unfold Yo;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybw key 7 f((proj1(forallb_forall _ _))Check f(YAd f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx(YbP 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Dom Byte(conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Ywn guestFn_op_sload h x z site args body ls rt o kb
(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl & Words).
destruct(Yaeq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte
(or_intror(or_introl Words)))as(Gz & Rz & _ & Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Px & row & Cx & Sx).
split;[|exists row;exact(conj(Cp ws row Cx)Sx)].
apply(YgX x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Words;right;lia.
- apply bool_decide_spec in Ch.
assert(Quiet:Yeu f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v & ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+ pose proof(YeP _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya4 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split.
exact(Ylej input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yac _ _ _ _ L))
Top Away Ptr Cell Key Cache Sep PW Ph Loc Gh Rh Visit Here En Body ltac:(lia)).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
exact(Yful input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yac _ _ _ _ L))
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead(YzO pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Here En Body ltac:(lia)).
+ assert(Allowed:YGd f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(YdXW head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx)as(_ & Gz & Rz & W & _ & Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Px & row & Cx & Sx).
split;[|exists row;exact(conj(Cp ws row Cx)Sx)].
apply(YgX x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply W;lia || assumption.
Qed.
End Qdtc.

Module QbXV.
Import Qlj QaQ5.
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
Import QaRQ QJf QjB QEj Qtj QCm Qpa QaGY QaKE QcsV QbGA QCE Q8u QaTb QaS8 QaSw QaS7 Qas QY QT Qah QR6 Qfq QQH QaDp QaBA Qan Qp7 QaK Qap QuH QaD QacC QdN QQ Qsk Q0P Qab Qai Qcf Qaf Qc1 QJ QaW Qcn Qag Qaa Q6C QN Qa3 QG Qaz Qby QdZ.
Import Qdtc QvN Qh0 Q8L Q3j Qig QdO.
Import QaZ5 Qad QbwA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem Yg77 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->(exists p,reached main sys p head) ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->YKG start pl ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj s ev 112=Word cm ->Yj s cm 32=Word target ->YeJ s bs target ->
Yba start ws ->w2n pl+64<=w2n ws ->Yb7 s ws bs ->YjX pl bs msg cache ->
YbB s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->
eval s Yan=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->
Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items /\
Yb7 t ws bs /\exists next,YbB t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence items next /\YjX pl bs msg next /\
(forall base,Yo s base ->cache_carry base cache next).
Proof.
intros D start main builder G M Base Sys Path(phead & AtHead)Time U P Sponge Nib Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Room Away Ptr Cell Account Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb0)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as <-.
assert(KeyHead:FLOOKUP(globals head)Yd2=Some(ValWord kb)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YjS input ctxt s0 k sys phead head D Sys AtHead)as HeadNib.
pose proof(Early kb Init)as Kpl.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(YzO pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
 
set(Post:=Yb7 t ws bs /\exists next,YbB t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence items next /\YjX pl bs msg next /\
(forall base,Yo s base ->cache_carry base cache next)).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name Ylu ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items /\Q t /\Ya0 t ev rec).
2:{ destruct Result as(Rt & Qt & St);exact(conj Rt(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))). }
refine(Y6d Q KeepQ main sys s t ev rec 84 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
ltac:(cbn;auto 9)Path Fetch Ms Fr Gap(Ycz s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sload)h)in Body.
change(evaluate(Yh guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Yoe s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YvK s h ev rec Data Live)as Stack.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yd2=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
assert(Entry:Ya9M start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(YcBL head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After O BA LowFloor(fun q u L=>Sk q u(Yac _ _ _ _ L))
Gh Rh Ch Visit Here)as(_ & _ & Cx & _).
split;[exact(Sk _ _(Yac _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(Ya2J _ ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcD x(set_locals ls(dec_clock x))ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(YaMH input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(YaEi start _ rec lower M Base
(Yn _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(YaE1 start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>Yaum input ctxt s0 k x(w2n rec)D
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Body)At)
(Ycz s ev rec(proj1 Live))(YaE2 input ctxt s0 k sys x z sp lower v bs(w2n rec)
D M Base Sys(Yn _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End
(Ycz s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(YaHR input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
destruct(YhIt input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Room Away Ptr Cell
(YhW s h bs target Eq Account)Ch Sep HeadNib InputGap Gh Rh Gap Stack Frames Eval Good End)
as(Gy & Ry & Bank & _).
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
destruct(Ylei input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Room Away Ptr Cell
(YhW s h bs target Eq Account)Ch Sep HeadNib PW(YnS s h ws bs Eq Placed)Loc Gh Rh Gap Stack Frames Eval Good End)
as(Py & next & Cy & Sn & Locations & Carry).
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(Yao _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Ws & _).
pose proof(proj1 Cy)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(YgX y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
intros;apply Words;assert(Lim:w2n hp<=scratchStart)by exact Top;lia.
- exists next;split.
2:{ split;[exact Sn|split;[exact Locations|]].
intros base Hbase;apply(Carry base).
unfold Yo;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Hbase. }
exact(Yxj ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
Qed.
End QbXV.

Module Qcab.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import QaA Qbb QY QaI Qsk Qn5 Qbn QeR QbW QrC Qaf3 QaG Qaq Qar QaO Qad Qeu Qbm Qcd.
Open Scope N_scope.

Local Lemma block_read_table_after_record {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp row:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yaj s bs 72(Yv row) ->YaM s hp row ->
w2n bs+80<=w2n(Yv row).
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _ & _ & Group & _ & Bounds)
Heap Slot Linked.
unfold Yo in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
assert(Member:List.In YaC(block_rows++[YaC]))
by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block Member)
as(pre & chosen & post & Old & ((_ & Cell) & _)).
assert(InRow:List.In chosen((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;left;rewrite Old;apply in_elt).
destruct(proj1 Group chosen InRow)as(Ready & Apart).
assert(Same:chosen=row).
{ apply(Ya6 s hp hp chosen row Ready(proj1 Linked));change(Yj s bs 72=Word(Yv chosen))in Cell;
pose proof(proj2 Slot)as Field;congruence. }
subst chosen.
assert(Gap:YR bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold Ybp;right;right;right;right;right;auto. }
assert(Head:YV row(Yv row)88)by(left;split;reflexivity).
pose proof(Apart _ _ _ _ Gap Head)as BoundsHead.
pose proof(proj1(Bounds bs 80 ltac:(left;left;left;split;reflexivity)))as Low.
pose proof(proj1 Ready)as Source.
unfold YS in BoundsHead;change(w2n(n2w 88:word 64))with 88 in BoundsHead;unfold sourceBase in Source;lia.
Qed.

Theorem YarY {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YbT s tx ->YbS s bs tx ->w2n addr+20<=w2n bs ->
account_key_phase true s tx addr /\YeJ s bs addr.
Proof.
intros R Floor((hp & r & H & Slot & Row & Size) & (top & q & P & Cell & Tr & Width))Early.
pose proof R as(_ & _ & _ & _ & _ & _ & _ & Order & _).
split;right.
- exists hp,r;refine(conj H(conj Slot(conj Row(conj Size _)))).
pose proof(Floor(Build_record_table 8 20 24 32)(Yv r)(or_introl eq_refl)(proj2 Slot))as Sep.
unfold Ya4S,Y5y,YaJ5;left;rewrite Size;lia.
- exists top,q;refine(conj P(conj Cell(conj Tr(conj Width _)))).
pose proof(block_read_table_after_record s bs pl rows n bo arr tx log builder msg fence first top q R P Cell Tr).
unfold Y5y,YaJ5;left;rewrite Width;lia.
Qed.
End Qcab.

Module QcGD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbP Qbh4 QaRR Qaqv QT Qah Qa2 Qa21 Qap QFC QdK QQ QhJ Qcf QXN QNg QaG QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import list.
Import ListNotations.

Local Abbreviation mark:=(Yh guestFn_record_pre_state_read).

Local Example mark_keys:
List.forallb(fun k=>call_global_check k(enabled(YEu k))mark)frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YeIx {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec v:
mapped x ->YG ev ->Ya0 x ev rec ->
Yak x bs pl rows n bo arr tx log builder msg fence first ->
evaluate(mark,x)=(Some(panSem.Return v),z) ->Ya0 z ev rec.
Proof.
intros M Fr Live R Body.
refine(Yalv x z ev rec scratchStart Fr(proj1 Fr)_ _ Live).
- intros k In;exact(YbD k _(@Yms F k)_(proj1(forallb_forall _ _)mark_keys k In)
x z _(proj1 M)Body).
- exact(YazT x z bs pl rows n bo arr tx log builder msg fence first v R M Body).
Qed.

Local Example suffix_keys:
List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") ||
(List.forallb(Qah.entry_ok k YaOj)(functions guestAst) &&
Qah.keeps_key k YaOj Yck))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Local Example suffix_scratch:arena_check YfaR Yck=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yfbm {F}(x z:state 64 F)sp v:
mapped x ->Yll sp(globals x) ->evaluate(Yck,x)=(Some(panSem.Return v),z) ->
forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros M Sp Run k In.
pose proof(proj1(List.forallb_forall _ _)suffix_keys k In)as G.
apply orb_true_iff in G as[G|G].
- apply bool_decide_spec in G;subst k.
pose proof(YoB Yp4(@YtB(Yll sp)F) (@YCI(Yll sp)(YSw sp)F)Yda4 storage_seed(Ydbk sp))as Env.
change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Sp.
exact(Yp8 _(YSw sp)_ Env _ suffix_scratch x z _ M Sp Run Logic.I).
- apply andb_true_iff in G as[A B].
exact(Qah.Yao k YaOj A(Yck,x)(proj1 M)B _ z Run).
Qed.
End QcGD.

Module QcY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QaKE QcsG QaTb QaS8 QaYJ QaSw QaS7 QT Qij QQ Qab Qai QcL Qh7 QXN Qao QJ QaW Qcn QNg Qaa QN Qa3 QG Qbzu Qanc QbaX Qad QJW Qaw Qae QcX.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.


Theorem YlnT input ctxt s0 k sys s h lower ws item x z v sp floor bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->Yo s h ->w2n h<=w2n Yy ->YbR s h ws item ->
lower<=clock(snd(evaluate(Yck,s))) ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->
reached Yck s YIa x ->Yll sp(globals x) ->scratchStart<=floor ->w2n sp<=floor ->
evaluate(YIa,x)=(Some(panSem.Return v),z) ->Yuy x z floor.
Proof.
intros D start main M Base Sys Pre U P Work Heap0 Lim WC Time Bs Limit At Ptr High Low Run.
pose proof(Yn _ _ _ _ _ _ Sys Pre)as H.
pose proof(Yn _ _ _ _ _ _ H At)as RootX.
pose proof(Yn _ _ _ _ _ _ Pre At)as Visit.
pose proof(YaN _ _ _ _ At)as T0;rewrite Run in T0;cbn[snd]in T0.
assert(EndX:lower<=clock z)by lia.
refine(Yfkg x z floor sp v(path_mapped _ _ _ _ M RootX)Ptr Low _ _ Run).
- intros site y args L Here.
pose proof(Yac _ _ _ _ L)as LocalSite.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ H At)LocalSite)as Root.
pose proof(YaN _ _ _ _ LocalSite)as End;rewrite Run in End;cbn[snd]in End.
destruct(evaluate(site,y))as[o u]eqn:E;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ E)as Tick.
assert(Check:Ya8P site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
refine(YkX Ya8P start y site lower(proj1 rlp_excluded)(proj2 rlp_excluded)
eq_refl eq_refl _ _ _ M Base U P Check Root ltac:(lia)).
+ vm_compute;reflexivity.
+ destruct tag;reflexivity.
+ intros tag tail;destruct tag;reflexivity.
- assert(Trie:Ydbl x sp lower floor).
{ intros site y args b ls rt zz val L Here En K T Body.
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ L))as Site.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ H Site))as My.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 My)En cache_decl)as ->.
pose proof(reached_child _ _ _ _ _ _ Site(Qh7.call_child _ _ _ _ _ _ _ Here En))as Call.
set(e:=set_locals ls(dec_clock y))in *.
pose proof(Yn _ _ _ _ _ _ H Call)as Path.
destruct(YdaX input ctxt s0 k sys s e h lower ws item D Sys Pre U P Work Heap0 Lim WC Time Call)as(hp & Heap & Ready).
assert(WS:sourceBase<=w2n ws)by(pose proof(proj1 Work)as Floor;refine(N.le_trans _ _ _ _ Floor);vm_compute;discriminate).
assert(A:Y7 e).
{ refine(YkX Yafi start e Yvb lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)
eq_refl eq_refl _ _ _ M Base U P _ Path _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Body)). }
destruct A as(h0 & fp & sp0 & Pt & O).
assert(E:Yo e h0)by exact(proj1 Pt).
unfold Yo in E,Heap;rewrite Heap in E;injection E as <-.
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp))in K.
rewrite(proj2(proj2 Pt))in K;injection K as ->.
intros a Big;exact(Yfbo e zz hp fp sp ws item val(path_mapped _ _ _ _ M Path)
Pt O WS Ready Body a(N.le_trans _ _ _ Low Big)). }
pose proof(Yaum input ctxt s0 k x floor D RootX High
(YaE2 input ctxt s0 k sys x z sp lower v bs floor
D M Base Sys Visit U P Bs Limit Ptr EndX Run High Low Trie))as Writers.
intros q y f inputs body local sh u rv L Call Leaf Entry Body.
destruct Leaf as[Root|[Read|[Hash| ->]]].
+ exact(Writers q y f inputs body local sh u rv L Call(or_introl Root)Entry Body).
+ exact(Writers q y f inputs body local sh u rv L Call(or_intror(or_introl Read))Entry Body).
+ exact(Writers q y f inputs body local sh u rv L Call(or_intror(or_intror Hash))Entry Body).
+ intros a A;exact(YhrV input ctxt s0 k sys x u bs inputs body local sh rv D M Sys
Visit Bs Limit q y L Entry Body a(N.le_trans _ _ _ High A)).
Qed.
End QcY7.

Module Qcac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qbe QcY7 QaYJ QaQ7 QT FirstDirectRows Qij QQ Qab Qai Qd7 Qh7 QXN QJ Qcn Qag Qd1 Qis QNg Qaa QN Qa3 QG Qad QJW Qae QcX.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.


Import HostMemory.
Import ListNotations.
Definition YdbQ f:=arithmetic_reader 8 f || bool_decide(f=strlit "ws_get_storage").
Lemma Yd0D:YeM Ysa YdbQ Yck=true /\
YeM Ysa storage_quiet Yck=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YdZ0 input ctxt s0 k sys s h lower ws item t ret sp floor bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->Yo s h ->w2n h<=w2n Yy ->YbR s h ws item ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->
Yll sp(globals s) ->scratchStart<=floor ->w2n sp<=floor ->
evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yuy s t floor.
Proof.
intros D start main M Base Sys Pre U Pair Work Heap Lim WC Bs Limit Ptr Low Bound Run Time.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Pre))as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>Yuy s x floor).
assert(Same:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ H a A;rewrite(f_equal fst Eq:memory y=memory x);exact(H a A). }
refine(YaAd Yck s P Same YdbQ _ Ms(proj1 Yd0D)
_ t(fun _ _=>eq_refl)Run Logic.I).
intros site f args Allowed Here x b ls rt r z L H En Body Flow a High.
pose proof(YcV _ _ _ _(proj1 Ms)L)as C.
rewrite <-(H a High).
unfold YdbQ in Allowed;apply orb_true_iff in Allowed as[Reader|Writer].
- now rewrite(proj1(reader_entry x z f args b ls rt r C Reader En Body)).
- apply bool_decide_spec in Writer;subst f.
destruct(YcG x z(strlit "ws_get_storage")args b ls rt r C ltac:(vm_compute;reflexivity)En Body Flow)as(v & ->).
assert(Fn:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YIa,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
pose proof(YcbP s x Yck sp site Ms Ptr(proj2 Yd0D)L)as K.
exact(YlnT input ctxt s0 k sys s h lower ws item(set_locals ls(dec_clock x))z v sp floor bs
D M Base Sys Pre U Pair Work Heap Lim WC ltac:(rewrite Run;exact Time)Bs Limit
(reached_child _ _ _ _ _ _(Yac _ _ _ _ L)(Qh7.call_child _ _ _ _ _ _ _ Here En))K Low Bound Body a High).
Qed.
End Qcac.

Module QaSB.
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
Import QJf QjB Qa24 QaRR QaWS QcGD Qcac QT QU FirstDirectRows Qap QQ Qsk Q0P Qab Qai Qcf QXN QJ QaW Qcn Qac Qag Qaa QaG QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation original:=(Yh guestFn_get_storage_original).


Lemma YpM {F}(x z:state 64 F)ev rec:
Yl z=Yl x ->Ya0 x ev rec ->Ya0 z ev rec.
Proof. intros Eq;exact(YhF x z ev rec(f_equal(@Yx _)Eq)). Qed.

Theorem YgnD input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
reached main sys Yck before ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->
YG ev ->Ya0 mark ev rec ->mapped mark ->
Yak mark bs pl rows n bo arr tx log builder msg fence first ->
YbB mark ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YeJ mark bs addr ->Ya mark(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,mark)=(Some(panSem.Return value),marked) ->
Yl before=Yl marked ->
evaluate(Yck,before)=(Some(panSem.Return v),done_) ->lower<=clock done_ ->
Ya0 done_ ev rec.
Proof.
intros D start main Map Base Sys Visit U P Work Bs Limit Fr Stack Mk Tk Cache Key K Write Next Read End.
pose proof(YeIx mark marked bs pl rows n bo arr tx log builder msg fence first ev rec value Mk Fr Stack Tk Write)as Live.
pose proof(YpM marked before ev rec Next Live)as Sb.
pose proof Sb as(_ & _ & _ & base & sp & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Ptr & _ & _ & _ & Bound).
pose proof(YaMy mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
Cache Key Mk K Write)as Ck.
pose proof(YcD marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
pose proof(proj1 Cb)as(hp & Heap & _ & Lim & _ & WC).
refine(Yalv before done_ ev rec(w2n ev)Fr(N.le_refl _)_ _ Sb).
- exact(Yfbm before done_ top v(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Visit))Ptr Read).
- exact(YdZ0 input ctxt s0 k sys before hp lower ws item done_ v top(w2n ev)bs
D Map Base Sys Visit U P Work Heap Lim WC Bs Limit Ptr(proj1 Fr)Bound Read End).
Qed.

Theorem Yb48 input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
reached main sys original c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->
YG ev ->Ya0 c ev rec ->
Yak c bs pl rows n bo arr tx log builder msg fence first ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YeJ c bs addr ->Ya c(strlit "addr")addr ->
evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ya0 t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Live R Cache Key Addr Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
destruct(YYe original c c t addr v(reached_root _ _) (proj1 M)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(YpM c t ev rec Frame Live).
- apply(YpM done_ t ev rec Exit).
pose proof(YaN _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
refine(YgnD input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb ev rec D Map Base Sys(Yn _ _ _ _ _ _ At AtWitness)U P Work Bs Limit Fr
(YpM c mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark)_
(YcD c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(YhW c mark bs addr Entry Key)K Write Next Read ltac:(lia)).
exact(Yhy c mark _ _ _ _ _ _ _ _ _ _ _ _ R(f_equal(@memory 64 _)Entry)(f_equal(@globals 64 _)Entry)
(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)).
Qed.
End QaSB.

Module QaC7.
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
Import QY QT QU QcsB QaI QnV QQ QJ Qac Qgh QN QaX QaDn QaSr.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Definition YDZ {F}(s:state 64 F):=
forall v,FLOOKUP(locals s)(strlit "value")=Some v ->length(flatten v)=4%nat.

Lemma YaLf {F}(x:state 64 F)args ls rt:
code x=Yi ->
QJ.entry_call x(strlit "set_storage")args(Yh guestFn_set_storage)ls rt ->
YDZ(set_locals ls(dec_clock x)).
Proof.
intros C(vs & A & Look & _)value Read.
assert(Fn:FLOOKUP Yi(strlit "set_storage")=Some([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(Yh guestFn_set_storage,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool eqn:G in Look;[injection Look as <- <-|discriminate Look].
apply andb_true_iff in G as(_ & Shapes);apply bool_decide_spec in Shapes.
apply YcLM.
cbn[set_locals dec_clock locals]in Read.
rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in Read.
destruct(ALOOKUP _ _)as[w|]eqn:R;[injection Read as ->|discriminate Read].
apply ALOOKUP_In in R;apply List.in_rev in R.
pose proof(QnV.zip_shapes _ vs(strlit "value")value Shapes R)as I.
destruct I as[E|[E|[E|[]]]];try discriminate E;now injection E as <-.
Qed.

Lemma Y9k {F}(s t:state 64 F)addr key ret:
mapped s ->Ya s(strlit "addr")addr ->Ya s(strlit "key")key ->
evaluate(Yh guestFn_set_storage,s)=(Some(panSem.Return ret),t) ->
exists account after v en fin,
reached(Yh guestFn_set_storage)s(Yh guestFn_get_account_optional)account /\
Ya account(strlit "addr")addr /\evaluate(Yh guestFn_get_account_optional,account)=(Some(panSem.Return v),after) /\
Yl account=Yl s /\Yl en=Yl after /\Yl t=Yl fin /\
(YDZ s ->YDZ en) /\
Ya en(strlit "addr")addr /\Ya en(strlit "key")key /\
(forall ts tab,FLOOKUP(globals after)(strlit "ts")=Some(ValWord ts) ->Yaj after ts 32 tab ->Ya en(strlit "outer")tab) /\
evaluate(Yawd,en)=(Some(panSem.Return ret),fin).
Proof.
intros M A K Run.
change(Yh guestFn_set_storage)with(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]YfCI)in Run.
destruct(YI4 _ s s t _ _ _ _ _ ret(reached_root _ s)Run)
as(vs & b & ls & rt & val & after & last & Args & Look & At & Get & _ & Rest & Exit).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(account:=x)in * end.
lazymatch type of Rest with evaluate(_,?x)=_=>set(c:=x)in * end.
unfold YfCI in Rest;rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body]in Rest.
destruct(eval c Yhbg)as[[[w]|fs|tag fs]|]eqn:G;try discriminate Rest.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Rest.
2:{ rewrite(evaluate_eqn(Raise _ _))in Rest;cbn[evaluate_body eval]in Rest;destruct(FLOOKUP _ _)in Rest;try destruct(_ && _)%bool in Rest;discriminate Rest. }
rewrite(evaluate_eqn panLang.Skip)in Rest;cbn[evaluate_body]in Rest.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(out & fin & Loaded & Tail & ->).
set(en:=set_var(strlit "outer")out c)in *.
exists account,after,val,en,fin;refine(conj At(conj eq_refl(conj Get(conj eq_refl(conj eq_refl(conj Exit(conj _(conj _(conj _(conj _ Tail)))))))))).
- intros Shape value Read;apply Shape;unfold en,c in Read;cbn[set_var set_locals locals]in Read;now rewrite !FLOOKUP_UPDATE in Read.
- unfold en,c,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact A.
- unfold en,c,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- intros ts tab Ts(Slot & Stored);cbn[Yhck eval extra.OPT_MMAP]in Loaded.
change(FLOOKUP(globals c)(strlit "ts")=Some(ValWord ts))in Ts;rewrite Ts in Loaded.
change(mem_load One(ts+(n2w 32+n2w 0))%w(memaddrs c)(memory c)(structs c)=Some out)in Loaded.
rewrite(proj1 WORD_ADD_0)in Loaded;cbn[mem_load mem_load_f]in Loaded;destruct(classical_dec _)in Loaded;[|discriminate Loaded].
unfold Yj in Stored;change(memory c(ts+n2w 32)%w=Word tab)in Stored;rewrite Stored in Loaded;injection Loaded as <-.
unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaC7.

Module QcY8.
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
Import QaB QaC7 QT QU QarL QaJ QQ QanS Qat QJ Qac Qaa QN Qc7 Qar Qbde QGf Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Permutation.
Import lemmas.
Lemma YhOL {F}(s t:state 64 F)hp ret:
YDZ s ->mapped s ->Yo s hp ->w2n hp<=w2n Yy ->evaluate(YGT,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached YGT s Yazg en /\mapped en /\locals en=locals s |+(strlit "v",ValWord hp) /\globals en=globals s |+(strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
w2n hp+32<=w2n(Yaa hp(n2w 32))<=w2n Yy /\memaddrs en=memaddrs s /\be en=be s /\
(forall x,w2n x<w2n hp \/ w2n hp+32<=w2n x ->memory en x=memory s x) /\evaluate(Yazg,en)=(None,fin) /\Yl t=Yl fin.
Proof.
intros Width M H Fit Run;unfold YGT in Run.
destruct(YPO _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs & body & ls & rt & val & z & last & [= <-] & Look & _ & Call & Continuation & Body & ->).
unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?a)=_=>set(entry:=a)in Call end.
destruct(YdK entry z(n2w 32)val(proj1 M)eq_refl Call)as(p & P & Room & Limit & -> & Mem & G).
change(Yo s p)in P;unfold Yo in H,P;rewrite H in P;injection P as <-.
lazymatch type of Body with evaluate(_,?a)=_=>set(b:=a)in Body end.
destruct(YaB value_store _ _ _ _ eq_refl Body)as(en & Store & Rest).
destruct(YaB Yazg _ _ _ _ eq_refl Rest)as(fin & Write & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Call M)).
assert(V:Ya b(strlit "v")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybi _ _ _ _ Store)as(L & Gl).
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & Byte & _);destruct(evaluate_invariants _ _ _ _ Call)as(D' & _ & Byte' & _).
exists en,fin;split;[eapply reached_child;[eapply reached_child;[exact Continuation|apply seq_right_run;exact Store]|apply seq_left_run]|].
split;[exact(YP _ _ _ _ Store Mb)|split;[exact L|split;[exact(eq_trans Gl G)|]]].
split;[exact(conj(Room Fit)Limit)|split;[exact(eq_trans D D')|split;[exact(eq_trans Byte Byte')|]]].
split;[|auto].
intros x[Low|High].
- rewrite(Ysh b en(Var Local(strlit "v")) (Var Local(strlit "value"))hp(w2n hp)Mb V(N.le_refl _)Store x Low).
change(memory z x=memory s x);rewrite Mem;reflexivity.
- destruct(QarL.Y2p _ _ _ _ Store)as(value & Read).
pose proof(proj2(QarL.Yd0b b en(Var Local(strlit "v")) (Var Local(strlit "value"))hp value Mb V Read Store))as Preserve.
change(FLOOKUP(locals b)(strlit "value")=Some value)in Read.
unfold b in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read.
pose proof(Width value Read)as Size.
assert(Sz:Galette.HOL.src.list.src.list.LENGTH(flatten value)=4)by(rewrite Galette.HOL.src.list.src.list.LENGTH_length,Size;reflexivity).
rewrite Preserve by(rewrite Sz;exact High);change(memory z x=memory s x);rewrite Mem;reflexivity.
Qed.
Theorem YfwZ {F}(s t:state 64 F)hp row key ret:
YDZ s ->mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "inner")(Yv row) ->Ya s(strlit "key")key ->
evaluate(YGT,s)=(Some(panSem.Return ret),t) ->
exists en fin rv,reached YGT s(Yh guestFn_jset)en /\evaluate(Yh guestFn_jset,en)=(Some(panSem.Return rv),fin) /\
Yl t=Yl fin /\mapped en /\Ya en(strlit "t")(Yv row) /\Ya en(strlit "key")key /\Ya en(strlit "value")hp /\
globals en=globals s |+(strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\w2n hp+32<=w2n(Yaa hp(n2w 32))<=w2n Yy /\
memaddrs en=memaddrs s /\be en=be s /\forall x,w2n x<w2n hp \/ w2n hp+32<=w2n x ->memory en x=memory s x.
Proof.
intros Width M H Fit T K Run;destruct(YhOL s t hp ret Width M H Fit Run)as(u & last & Site & Mu & Loc & G & Span & Dom & Byte & Old & Write & End).
destruct(Ycxo u last row hp key(strlit "inner")(strlit "key")(strlit "v")Mu
ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact K)
ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en & fin & rv & Deep & Entry & Exit & Te & Ke & Ve & Body).
exists en,fin,rv;refine(conj(Qaa.Yn _ _ _ _ _ _ Site Deep)(conj Body(conj(eq_trans End Exit)(conj _(conj Te(conj Ke(conj Ve(conj _(conj Span(conj _(conj _ _))))))))))).
- change(mapped(Yl en));rewrite Entry;exact Mu.
- exact(eq_trans(f_equal(@globals 64 F)Entry)G).
- exact(eq_trans(f_equal(@memaddrs 64 F)Entry)Dom).
- exact(eq_trans(f_equal(@be 64 F)Entry)Byte).
- intros x B;change(memory(Yl en)x=memory s x);rewrite Entry;exact(Old x B).
Qed.
End QcY8.

Module Qctf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaSB QaRR QcY8 QaC7 QT QU Qap QaD QsK QQ Qab Qcf QJ QxQ Qim QNM QF6 QazE QN Qaq Qar Qx2 QGf Qad QeE Qcd QbJv Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import ListNotations.

Theorem Ygen {F}(s t:state 64 F)hp log inner key value ret ev rec:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YaM s hp inner ->
w2n log+YH<=w2n(Yv inner) ->w2n log+YH<=w2n hp ->
YG ev ->Ya0 s ev rec ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")(Yv inner) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ya0 t ev rec.
Proof.
intros M H Lim Row Far Room Fr0 Live J Cap T K V Run.
pose proof(w2n_lt hp)as Dim.
destruct(Ybl9 _ s s t hp log inner key value ret Row M H Lim ltac:(lia)J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & count & At & Ev & Fr & _ & Te & Ke & Ve & Al & Span & _ & Ge & De & Be & Jf).
set(top:=Yaa hp(n2w(Yas inner)))in *.
assert(Hen:Yo en top).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(R:YaM en top inner).
{ apply(YVi en hp top inner);[|exact(proj1 Span)].
apply(Yed s en hp inner Row De Be).
intros b len a Seg C.
pose proof(Yil s hp inner b len Row Seg).
pose proof(YHK s hp log inner Row Far log YH b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YA,YS in *;lia. }
apply(YpM fin t ev rec Fr).
refine(Yalv s fin ev rec scratchStart Fr0(proj1 Fr0)_ _ Live).
- intros name I;rewrite(YUD en fin _(proj1(path_mapped _ _ _ _ M At))Ev name I).
rewrite Ge;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros a High;change scratchStart with(w2n Yy)in High.
rewrite(YJ9 en fin top inner key value rv(proj1 R)Hen(proj2 Span)
(path_mapped _ _ _ _ M At)Te Ke Ve Ev a High).
apply Jf;lia.
Qed.

Theorem YcEY {F}(s t:state 64 F)hp log target key ret ev rec:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YaM s hp target ->
w2n log+YH<=w2n(Yv target) ->w2n log+YH<=w2n hp ->
YG ev ->Ya0 s ev rec ->YDZ s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "inner")(Yv target) ->Ya s(strlit "key")key ->
evaluate(YGT,s)=(Some(panSem.Return ret),t) ->Ya0 t ev rec.
Proof.
intros M H Fit Tr Far Room Fr Live Width J Cap T K Run.
destruct(YfwZ s t hp target key ret Width M H Fit T K Run)as(en & fin & rv & Site & Ev & Exit & Me & Tab & Key & Val & Gl & Span & Dom & Byte & Old).
set(h:=Yaa hp(n2w 32))in *.
assert(He:Yo en h)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(Re:YaM en h target).
{ apply(Yqf en hp h target);[apply(Yed s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;left;pose proof(YAV s hp target b len Tr Seg);unfold YA in W;lia. }
apply(YpM fin t ev rec Exit).
refine(Ygen en fin h log target key hp rv ev rec Me He(proj2 Span)Re Far ltac:(lia)Fr _ Je C Tab Key Val Ev).
refine(Yalv s en ev rec scratchStart Fr(proj1 Fr)_ _ Live).
- intros name I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
- intros a High;apply Old;right;change scratchStart with(w2n Yy)in High;lia.
Qed.
End Qctf.

Module Qdtd.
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
Import QaRR QT Qah Qap QFC Qbw QMk Qgt Qoe QQ QH4 Qat Qcf QJ Qac Qbs QN Qad QbU Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.


Local Lemma YikC:forallb(fun key=>forallb(entry_ok key YQr)(functions guestAst) &&
keeps_key key YQr(Yh guestFn_htab_new))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yh8o {F}(s t:state 64 F)name hp ev rec:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YG ev ->Ya0 s ev rec ->
evaluate(Yb34 name,s)=(None,t) ->Ya0 t ev rec.
Proof.
intros M H Fit Fr Live Run.
destruct(YcW s t(Some name)_ _ Run)as(body & ls & rt & rv & mid & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
pose proof(Yfdo(dec_clock s)vs ls rt body(proj1 M)Lookup)as Lex.
pose proof(table_decl)as D.
unfold lookup_code in Lookup;rewrite(proj1 M),D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
refine(Yalv s t ev rec scratchStart Fr(proj1 Fr)_ _ Live).
- intros k I;change(FLOOKUP(globals(Yl t))k=FLOOKUP(globals s)k);rewrite Frame.
pose proof(proj1(forallb_forall _ _)YikC k I)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(Yao _ _ Closed(_,en)(proj1 M)Checked _ _ Body).
- intros a High;change(memory(Yl t)a=memory s a);rewrite Frame.
change(Yh guestFn_htab_new)with(DecCall(strlit "t")One(strlit "alloc")[panLang.Const(n2w 88)]table_fields)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(av & pc & ll & sh & val & u & last & A & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;injection A as <-.
assert(C:code en=Yi)by exact(proj1 M).
unfold lookup_code in Look;rewrite C,Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdK st u(n2w 88)val C eq_refl Call)as(p & Ptr & Room & Lim & -> & Mem & G)end.
change(Yo s p)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Fit);change(w2n hp+88<=w2n(Yaa hp(n2w 88)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st)in * end.
pose proof(proj1(YP _ _ _ _ Call M))as Cu.
assert(W:YeI table_fields bound a).
{ apply(Yfdm bound hp a);[exact Cu|reflexivity| |change scratchStart with(w2n Yy)in High;lia].
intros key shape Known;assert(Ne:key<>strlit "t")by(intro Eq;subst key;discriminate Known).
unfold YH3;unfold bound;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE.
repeat match goal with |-context[if ?d then _ else _]=>destruct d end;try congruence;exact(Lex key shape Known). }
change(memory last a=memory s a).
rewrite(YgH table_fields bound a Cu W(table_fields,bound)(reached_root _ _)ltac:(vm_compute;reflexivity)_ _ Tail).
change(memory u a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qdtd.

Module QcGE.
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
Import Qdtd Qctf QaSB QU Qap QaD Qu7 QQ QH4 QD5 Qcf Qac QNM QF6 QN Qaq Qar QBY Qad QeE Qcd.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.
Lemma Yfa6 {F}(s t:state 64 F)tx hp log kb target registry addr ev rec:
mapped s ->Ym1 s tx hp log kb target registry ->w2n log+YH<=w2n hp ->
YG ev ->Ya0 s ev rec ->Ya s(strlit "outer")(Yv target) ->
Ya s(strlit "addr")addr ->evaluate(Yo3,s)=(None,t) ->Ya0 t ev rec.
Proof.
intros M(_ & _ & Base & Al & H & Fit & J & Cap & (Tr & Far & _) & _)Bound Fr Live T K Run.
unfold Yo3 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YabH,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(Yakj s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)
as(Loc & G & Keep0 & h & src & Ptr & A & Span & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(YaCy mid t target hp addr(strlit "outer")(strlit "addr")(strlit "inner")
(YP _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)
ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)
as(en & fin & rv & Entry & Exit & Tab & Key & Val & Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(Yl en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact(YP _ _ _ _ Alloc M)).
assert(He:Yo en h)by(change(Yo(Yl en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D & _ & B & _).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)B).
assert(Re:YaM en h target).
{ apply(Yqf en hp h target);[apply(Yed s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YAV s hp target b len Tr Seg);unfold YA in W;lia. }
apply(YpM fin t ev rec Exit).
refine(Ygen en fin h log target addr hp rv ev rec Me He(proj2 Span)Re Far ltac:(lia)Fr _ _ _ Tab Key Val Ev).
- apply(YpM mid en ev rec Entry). exact(Yh8o s mid(strlit "inner")hp ev rec M H Fit Fr Live Alloc).
- rewrite Gl,G by(cbn;tauto);exact J.
- rewrite Gl,G by(cbn;tauto);exact Cap.
Qed.
End QcGE.

Module Qcir.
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
Import QT QU QMO QJB QaD QbNR QQ QaAO Qbf QaG QN Qaq Qar Qad Qcd Qae.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).

Theorem YdB4 {F}(s t:state 64 F)hp log target key val ret owns peers:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
YaM s hp target ->YKX s hp target key ->
Ya s(strlit "t")(Yv target) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
YcS s hp owns(target::peers) ->
(forall q,List.In q peers ->Yv target<>Yv q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log YH ->evaluate(js,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
Yv row=Yv target /\Yas row=Yas target /\
YaM t top row /\YcS t top owns(row::peers) /\
(forall b len a,owns b len ->YS b len log YH ->YA b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YV q b len ->YA b len a ->
memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr Q T K V Group Ne Bounds Log Run.
pose proof(proj2(proj1 Group target(or_introl eq_refl)))as Safe.
assert(Away:Yat(fun b n=>b=log /\n=YH)target).
{ intros b n c k[-> ->]D;exact(Safe _ _ _ _ Log D). }
destruct(Bounds _ _ Log)as(_ & _ & End).
destruct(Yb1U s t hp log target key val ret Tr H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap Away Q M T K V Run)
as(top & row & P & A & Grow & Id & Width & Done & Apart & Keep).
assert(Each:forall q b len,List.In q peers ->YV q b len ->
(88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\YS b len log YH /\
Yat(fun c k=>c=b /\k=len)target).
{ intros q b len I Seg.
destruct(proj1 Group q(or_intror I))as((Base & W & Wide & Rep) & Gap).
split;[exact(Ycu s hp _ _ _ _ Rep Base Wide b len Seg)|].
split;[specialize(Gap _ _ _ _ Log Seg);unfold YS in *;tauto|].
intros x n c k[-> ->]D;exact(proj2 Group target q(or_introl eq_refl)(or_intror I)(Ne q I)b len c k Seg D). }
assert(Peers:forall q b len a,List.In q peers ->YV q b len ->YA b len a ->
memory t a=memory s a).
{ intros q b len a I Seg W;destruct(Each q b len I Seg)as((L & N & E) & Gap & S);exact(Keep b len a L N E Gap S W). }
exists top,row;refine(conj P(conj A(conj Grow(conj Id(conj Width(conj Done(conj _(conj _ Peers)))))))).
- apply YbHw.
+ destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Yki s t hp top owns peers
(Ywe s hp owns(target::peers)peers(fun q I=>or_intror I)Group)(proj1 Grow)D B Peers).
+ exact(proj1 Done).
+ intros b n c k O D.
refine(Apart b n(proj2(proj2(Bounds _ _ O)))_ b n c k(conj eq_refl eq_refl)D).
intros x m d l[-> ->]S;exact(Safe _ _ _ _ O S).
+ intros q I _.
assert(Gap:Yat(YV q)row).
{ intros b n c k Seg D;destruct(Each q b n I Seg)as((_ & _ & E) & _ & S).
exact(Apart b n E S b n c k(conj eq_refl eq_refl)D). }
exact(conj Gap(apart_sym q row Gap)).
- intros b len a O Gap W;destruct(Bounds _ _ O)as(L & N & E).
refine(Keep b len a L N E Gap _ W);intros x m c k[-> ->]S;exact(Safe _ _ _ _ O S).
Qed.
End Qcir.

Module QbS2.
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
Import Qcir QY QT QU QaMR QcD QJl QZ QxD QaD QaI QQ QH4 QD5 Qac QaAO QNM QF6 Qbf QaG QN Qaq Qar QLc QBY Qad QeE Qcd Qae.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).


Theorem YbLf {F}(s t:state 64 F)hp log target key owns peers:
mapped s ->Yo s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
YaM s hp target ->YKX s hp target key ->
Ya s(strlit "outer")(Yv target) ->Ya s(strlit "addr")key ->
YcS s hp owns(target::peers) ->
(forall q,List.In q peers ->Yv target<>Yv q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log YH ->evaluate(Yo3,s)=(None,t) ->
exists top row src,Yo t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n Yy /\
Yv row=Yv target /\Yas row=Yas target /\
Yv src=hp /\Yas src=32 /\YaM t top src /\Yd5 t(Yv src) /\
Ya t(strlit "inner")(Yv src) /\
(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
YcS t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->Yv src<>Yv q) /\
(forall b len a,owns b len ->YS b len log YH ->YA b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YV q b len ->YA b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Run.
unfold Yo3 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YabH,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(Yakj s mid(strlit "inner")hp owns _ M H Base Fit Al Group
(fun b len O=>proj2(proj2(Bounds _ _ O)))Alloc)
as(Loc & G & Keep0 & h & src & Ptr & A & Span & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(YaCy mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner")
(YP _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)
ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)
as(en & fin & rv & Entry & Exit & Tab & Key & Val & Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(Yl en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact(YP _ _ _ _ Alloc M)).
assert(He:Yo en h)by(change(Yo(Yl en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D & _ & B & _).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)B).
assert(Ge:YcS en h owns(target::src::peers)).
{ eapply(Yki mid en h h owns _(Yaf5 mid h owns(src::target::peers) (target::src::peers)ltac:(intros;cbn;tauto)Peers) (N.le_refl _)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)).
- intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Entry). }
assert(Re:YaM en h target).
{ apply(Yqf en hp h target);[apply(Yed s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YAV s hp target b len Tr Seg);unfold YA in W;lia. }
assert(Qe:YKX en h target key).
{ destruct Q as[Z|(Allocated & Pre & Apart)].
- left;unfold Yd5,Yj;rewrite Old;[exact Z|].
pose proof(YAV s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)));rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;split;[intros b Ib;destruct(Allocated b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
assert(Ne':forall q,List.In q(src::peers) ->Yv target<>Yv q).
{ intros q[<-|I];[rewrite Addr;exact(Others target(or_introl eq_refl))|exact(Ne q I)]. }
destruct(YdB4 en fin h log target key hp rv owns(src::peers)Me He(proj2 Span)
ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap)Re Qe Tab Key Val Ge Ne'
ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Ev)
as(top & row & P & At & Grow & Id & Size & Done & Gf & Keep & Rest).
assert(Same:forall b len a,YV src b len ->YA b len a ->memory t a=memory mid a).
{ intros b len a S W;change(memory(Yl t)a=memory(Yl mid)a);rewrite Exit,<-Entry;exact(Rest src b len a(or_introl eq_refl)S W). }
assert(Z:Yaj mid(Yv src)24(n2w 0))by(rewrite Addr;exact(YcsT s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(YbqZ mid h src Ready Z)as(Src & Empty & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
exists top,row,src;split;[change(Yo(Yl t)top);rewrite Exit;exact P|].
split;[exact At|split;[lia|split;[exact Id|split;[exact Size|split;[exact Addr|split;[exact Width|]]]]]].
split;[exact(Yqf t h top src(Yed mid t h src Src Dt Bt Same)(proj1 Grow))|].
split.
- unfold Yd5,Yj;rewrite(Same(Yv src)88);[exact Empty|left;auto|].
unfold YA;rewrite Addr,Yq by(pose proof(w2n_lt h);lia);lia.
- split;[unfold Ya;rewrite(kl _ _(strlit "inner")_ Run eq_refl),Addr;exact Name|].
split;[intros k Diff;rewrite(kl _ _ k _ Run eq_refl);exact(Loc k Diff)|].
split.
+ eapply(Yki fin t top top owns _(Yaf5 fin top owns(row::src::peers) (src::row::peers)ltac:(intros;cbn;tauto)Gf) (N.le_refl _)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)).
* intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Exit).
+ split.
* intros q[<-|I];rewrite Addr;[rewrite Id;exact(not_eq_sym(Others target(or_introl eq_refl)))|exact(not_eq_sym(Others q(or_intror I)))].
* split.
-- intros b len a O Gap W;change(memory(Yl t)a=memory s a);rewrite Exit.
exact(eq_trans(Keep _ _ _ O Gap W)(Old a ltac:(specialize(Bounds _ _ O);unfold YA in W;lia))).
-- intros q b len a I Seg W;change(memory(Yl t)a=memory s a);rewrite Exit.
destruct(proj1(proj1 Group q(or_intror I)))as(Bq & Wq & Wide & Rep).
pose proof(Ycu s hp _ _ _ _ Rep Bq Wide b len Seg).
exact(eq_trans(Rest q b len a(or_intror I)Seg W)(Old a ltac:(unfold YA in W;lia))).
Qed.
End QbS2.

Module Qcis.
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
Import QaA QY QzN QGT QJB QZ QaD QdL Qgr QbW QTr QaG QN Qaq Qar QaO Qad.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.



Theorem YduF {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top next updated:
let owns:=YR bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->Yo t top ->
(forall b len a,owns b len ->YS b len log YH ->YA b len a ->
memory t a=memory s a) ->
YcS t top owns(next++updated) ->
(forall m,List.In m items ->exists q,List.In q updated /\Yv q=Yv m) ->
(forall r m,List.In r next ->List.In m items ->Yv r<>Yv m) ->
YtL t bs pl rows n bo arr tx log builder msg fence first next.
Proof.
intros owns items Lay Before After Pt Keep Group Cover Ne h os fs ws Post.
pose proof Lay as(_ & _ & _ & _ & Tx & Fm & Mf & Fh & _ & _ & Bl & Tl & Wl & _).
pose proof Post as(Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr & _).
unfold Yo in Pt,Ph;rewrite Pt in Ph;injection Ph as <-.
assert(Cells:forall o spec,List.In spec(owner_rows o) ->
Yj t(owner_record o bs tx msg)(record_offset spec)=Yj s(owner_record o bs tx msg)(record_offset spec)).
{ intros o spec I;pose proof(Yc0A o spec I)as B.
pose proof(w2n_lt hp);unfold Yj;destruct o;cbn[owner_record]in *.
- apply(Keep bs 80);[left;left;left;split;reflexivity|left;exact Before|].
unfold YA;rewrite Yq by lia;lia.
- apply(Keep tx 72);[left;right;split;reflexivity|right;exact After|].
unfold YA;rewrite Yq by lia;lia.
- apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold YA;rewrite Yq by lia;lia. }
assert(From:forall q,List.In q((os++fs)++ws) ->exists m,List.In m items /\Yv q=Yv m).
{ intros q I;apply List.in_app_or in I as[I|I].
- apply List.in_app_or in I as[I|I].
+ destruct(Y9Q s t bs _ _ _ Bl Bo(Cells block_fields)q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;left;exact Im|exact E].
+ destruct(Y9Q s t tx _ _ _ Tl To(Cells transaction_fields)q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;right;exact Im|exact E].
- destruct(Y9Q s t msg _ _ _ Wl Wo(Cells warm_fields)q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;right;exact Im|exact E]. }
split.
- apply(Ywe t top owns(next++updated));[|exact Group].
intros q I;apply List.in_app_or in I as[I|I];[apply List.in_or_app;left;exact I|].
destruct(From q I)as(m & Im & E);destruct(Cover m Im)as(r & Ir & Eq).
assert(Ir':List.In r(next++updated))by(apply List.in_or_app;right;exact Ir).
rewrite(Ya6 t top top q r(proj1(proj1 Gr q I))(proj1(proj1 Group r Ir'))(eq_trans E(eq_sym Eq)));exact Ir'.
- intros r q Ir Iq;destruct(From q Iq)as(m & Im & E);rewrite E;exact(Ne r m Ir Im).
Qed.
End Qcis.

Module Qctg.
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
Import Qcir QY QT QU QcD QZ QaD QQ Qac QaAO QNM QF6 Qbf QaG QN Qaq Qar QchG QGf Qad QeE Qcd Qae.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).

Theorem Yd3W {F}(s t:state 64 F)hp log target key ret owns peers:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
YaM s hp target ->YKX s hp target key ->
Ya s(strlit "inner")(Yv target) ->Ya s(strlit "key")key ->
YcS s hp owns(target::peers) ->
(forall q,List.In q peers ->Yv target<>Yv q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log YH ->evaluate(YGT,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
Yv row=Yv target /\Yas row=Yas target /\
YaM t top row /\YcS t top owns(row::peers) /\
(forall b len a,owns b len ->YS b len log YH ->YA b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YV q b len ->YA b len a ->
memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr Q T K Group Ne Bounds Log Run.
destruct(Ydd7 s t hp target key ret M H Fit T K Run)as(en & fin & rv & Site & Ev & Exit & Me & Tab & Key & Val & Gl & Span & Dom & Byte & Old).
set(h:=Yaa hp(n2w 32))in *.
assert(He:Yo en h)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(Below:forall r b len,List.In r(target::peers) ->YV r b len ->w2n b+len<=w2n hp).
{ intros r b len I Seg;destruct(proj1(proj1 Group r I))as(B & W & Wide & Rep).
exact(proj2(proj2(Ycu s hp _ _ _ _ Rep B Wide b len Seg))). }
assert(Ge:YcS en h owns(target::peers)).
{ apply(Yki s en hp h owns _ Group ltac:(lia)Dom Byte).
intros r b len a I Seg W;apply Old;specialize(Below _ _ _ I Seg);unfold YA in W;lia. }
assert(Re:YaM en h target).
{ apply(Yqf en hp h target);[apply(Yed s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YAV s hp target b len Tr Seg);unfold YA in W;lia. }
assert(Qe:YKX en h target key).
{ destruct Q as[Z|(Alloc & Pre & Apart)].
- left;unfold Yd5,Yj;rewrite Old;[exact Z|].
pose proof(YAV s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)));rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;split;[intros b Ib;destruct(Alloc b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
destruct(YdB4 en fin h log target key hp rv owns peers Me He(proj2 Span)Je C Re Qe Tab Key Val Ge Ne
ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Ev)
as(top & row & P & A & Grow & Id & Width & Done & Gf & Keep & Rest).
exists top,row;split;[change(Yo(Yl t)top);rewrite Exit;exact P|].
split;[exact A|split;[lia|split;[exact Id|split;[exact Width|split;[exact(YhL fin t top row Exit Done)|]]]]].
split.
- apply(Yki fin t top top owns _ Gf(N.le_refl _)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)).
intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Exit).
- split.
+ intros b len a O Gap W;change(memory(Yl t)a=memory s a);rewrite Exit.
exact(eq_trans(Keep _ _ _ O Gap W)(Old a ltac:(specialize(Bounds _ _ O);unfold YA in W;lia))).
+ intros q b len a I Seg W;change(memory(Yl t)a=memory s a);rewrite Exit.
exact(eq_trans(Rest _ _ _ _ I Seg W)(Old a ltac:(specialize(Below _ _ _(or_intror I)Seg);unfold YA in W;lia))).
Qed.
End Qctg.

Module Qbnm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import Qctg QCw QbN QaB QT QU QaD QQ QN Qaq Qar Qad Qcd Qae QaG Qbf QaAO.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).

Theorem YaOA {F}(s t:state 64 F)hp log target key ret owns peers:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
YaM s hp target ->YKX s hp target key ->
FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(Yv target)]) ->Ya s(strlit "key")key ->
YcS s hp owns(target::peers) ->
(forall q,List.In q peers ->Yv target<>Yv q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log YH ->evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
Yv row=Yv target /\Yas row=Yas target /\
YaM t top row /\YcS t top owns(row::peers) /\
(forall b len a,owns b len ->YS b len log YH ->YA b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YV q b len ->YA b len a ->
memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr Q Pair K Group Ne Bounds Log Run.
destruct(YaB YzI _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold YzI in Sel;rewrite evaluate_eqn in Sel;cbn[YCp evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcU _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yv target))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(Yv target))s)in *.
assert(T:Ya u(strlit "inner")(Yv target))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")key)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Gu:YcS u hp owns(target::peers)).
{ exact(Yki s u hp hp owns _ Group(N.le_refl _)eq_refl eq_refl(fun _ _ _ _ _ _ _=>eq_refl)). }
exact(Yd3W u t hp log target key ret owns peers M H Fit J Cap(YhL s u hp target eq_refl Tr)
(Yfbc s u hp target key eq_refl Q)T Ku Gu Ne Bounds Log Tail).
Qed.
End Qbnm.

Module QrX.
Import Base.
Import words.
Import panSem.
Import QaG QaI Qad Qe0 Qk2 Qar Qaq Qi4 QY Qim Qu7 Qac QN QT QJ.
Open Scope N_scope.

Definition YhU {F}(s:state 64 F)hp sources(X:word 64->N->Prop) :=
forall row,List.In row sources ->Yas row=32 ->
Ybb s hp row /\ forall b len,YV row b len ->X b len.

Lemma Ylmi {F}(s:state 64 F)tx hp log kbuf outer sources(X:word 64->N->Prop):
Ym1 s tx hp log kbuf outer sources ->
(forall row,List.In row sources ->Yas row=32 ->forall b len,YV row b len ->X b len) ->
YhU s hp sources X.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Rows & _) & _)Cover row I Width.
exact(conj(proj1(proj1(Rows row I)))(Cover row I Width)).
Qed.

Lemma Yhb3 {F}(s t:state 64 F)hp sources X(Y:word 64->N->Prop):
YhU s hp sources X ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len,X b len ->Y b len) ->
(forall row,List.In row sources ->Yas row=32 ->Yb0(YV row)s t) ->
YhU t hp sources Y.
Proof.
intros Rows D B More K row I Size;destruct(Rows row I Size)as((Base & Width & Wide & Contents) & Cover).
split;[|intros b len Part;exact(More b len(Cover b len Part))].
refine(conj Base(conj Width(conj Wide _))).
exact(Ylh s t hp hp(Yv row)(Yas row)(table_stride row)(table_lanes row)(table_arrays_at row)Contents(N.le_refl _)Width eq_refl D B(K row I Size)).
Qed.

Lemma Yalw {F}(s t:state 64 F)hp sources X:
YhU s hp sources X ->memaddrs t=memaddrs s ->be t=be s ->Yb0 X s t ->
YhU t hp sources X.
Proof.
intros R D B Kept;apply(Yhb3 s t hp sources X X R D B(fun _ _ W=>W)).
intros row I Size b len a Part W;exact(Kept b len a(proj2(R row I Size)b len Part)W).
Qed.

Lemma YRe {F}(s t:state 64 F)hp sources X:
Yl t=Yl s ->YhU s hp sources X ->YhU t hp sources X.
Proof.
intros E R;apply(Yalw s t hp sources X R(f_equal(@memaddrs 64 F)E) (f_equal(@be 64 F)E)).
intros b len a Part W;exact(f_equal(fun z=>memory z a)E).
Qed.


Definition Ydu sources b len :=
exists row,List.In row sources /\Yas row=32 /\YV row b len.

Lemma YayM {F}(s t:state 64 F)hp sources X(Y:word 64->N->Prop):
YhU s hp sources X ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len,X b len ->Y b len) ->Yb0(Ydu sources)s t ->
YhU t hp sources Y.
Proof.
intros Rows D B More Keep;apply(Yhb3 s t hp sources X Y Rows D B More).
intros row I Size b len a Part W;apply(Keep b len a);[exists row;auto|exact W].
Qed.
End QrX.

Module QcGF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Parameters.
Import Qaym QLU QarJ QdF QaiP Qa5m QaL QbO QfC Qah Qdw QfE Qao QcA Qcm Qcu Qaw QG QaN Qan Qf1 Qcg Qrw Qth Qax Qba Qd8 Qaq9 Q7m Qag.
Import QbhP Qvd QbM QKs Qa2X QUa QwO QaG QaDm Qazj.
Local Abbreviation Ygz:=(Yhh false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QjS QXm Qlf QcG.
Import QbfR QaII Qbf Qk2 Qbg Qbl Qaq Qah.
Import QaLI QaJI QaJJ QaJK Qeb QiB QMi Qh3.
Example index_set_heap_observer:
forallb(YaE YF5 QiB.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem builder_index_setter_heap_range {F}storage(initial s en:state 64 F):
let allocation:=Yhh storage in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
Yf4 s ->reached allocation s setter en ->Yf4 en.
Proof.
intros allocation M Base Root Range At.
assert(Rel:YWD allocation s 0).
{ intros p u args body ls sh w R;exact(YuT initial M Base p u args body ls sh w(Yn _ _ _ _ _ _ Root R)). }
refine(Yarf allocation s 0(YN _ _(proj1 M)_ _ Root)
(eq_trans(YOq _ _ _ _ Root)Base)Rel YF5 index_set_heap_observer Range ltac:(destruct storage;reflexivity)setter en At eq_refl(N.le_0_l _)).
Qed.



Example index_allocation_keeps_destination storage :
forallb(Qah.entry_ok(Yae storage)YL2)(functions guestAst)=true /\
keeps_key(Yae storage)YL2(Yhh storage)=true.
Proof. destruct storage;vm_compute;split;reflexivity. Qed.

Theorem builder_index_allocation_updates_row {F}storage(initial s t:state 64 F)hp r buf rv owns:
let allocation:=Yhh storage in
let protected:=YtV owns buf in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
Yo s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->
Yas r<=60 ->Yay s hp r ->Yat protected r ->
(forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
aligned 3 buf ->w2n buf+64<=dimword 64 ->Ya s(strlit "kb")buf ->
FLOOKUP(globals s)(Yae storage)=Some(ValWord(Yv r)) ->
evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
exists top arrays,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
Yay t top(Ydt r arrays) /\Yat protected(Ydt r arrays) /\
(Ydt r arrays=r \/w2n hp<=w2n(array_keys arrays)) /\
forall b len x,owns b len ->YA b len x ->(w2n x+8<=w2n buf \/w2n buf+64<=w2n x) ->memory t x=memory s x.
Proof.
intros allocation protected M Base Root H A Low Max Width Ready Apart Bounds Align Fit KB Name Run.
pose proof(path_mapped _ _ _ _ M Root)as Ms;pose proof(proj1 Ms)as C.
destruct(Ydk3 storage s t rv C Run)as(en & z & ret & Site & SetRun & End).
destruct(Ycg8 storage s en C Site)as(tab & key & val & Table & T & K & V).
rewrite(proj2(Yam _ _(proj1(index_allocation_keeps_destination storage))_ _ _ _ C(proj2(index_allocation_keeps_destination storage))Site)),Name in Table;injection Table as <-.
pose proof(YdkY storage s en buf C KB Site)as Arg.
destruct(Yo8 YaLs allocation s en setter(w2n hp)
setter_floor_checked C ltac:(destruct storage;vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h & Ptr & Grow & Limit).
destruct(builder_index_setter_heap_range storage initial s en M Base Root(ex_intro _ hp(conj H(conj Low(conj Max A))))Site)
as(h' & P & _ & _ & Al).
rewrite Ptr in P;injection P as <-.
assert(Live:Yay en h r).
{ destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yfr s en hp h _ _ _(table_lanes r)_ Content Grow W eq_refl(YbN _ _ _ _ Site)(reached_byte_order _ _ _ _ Site)_).
intros b len a Seg Cell;destruct(YgU s hp _ _ _ _ Content L Wide b len Seg)as(_ & _ & B).
pose proof(Apart buf 64 b len(or_intror(conj eq_refl eq_refl))Seg)as Away.
apply(Yboj storage s en hp buf Ms H Max KB Fit Site a);unfold YA in Cell;unfold YS in Away;lia. }
destruct(YdSV en z h r buf val ret owns(path_mapped _ _ _ _ Ms Site)Ptr Al Limit Width Live Apart
ltac:(intros b len O;specialize(Bounds b len O);lia)Align Fit T Arg V SetRun)
as(top & arrays & Hp & Ag & Span & New & Away & Origin & Words).
exists top,arrays;split;[change(Yo(Yl t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|split;[|split;[exact Away|split]]]]].
- change(Yay(Yl t)top(Ydt r arrays));rewrite End;exact New.
- destruct Origin as[Same|NewArrays];[left;exact Same|right;lia].
- intros b len x O Cell Outside;change(memory(Yl t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x(or_introl O)Cell).
apply(Yboj storage s en hp buf Ms H Max KB Fit Site x);[specialize(Bounds b len(or_introl O));unfold YA in Cell;lia|exact Outside].
Qed.

Import Qaun QrX Qi4.

 
End QcGF.

Module Qcit.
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
Import Qbe QdP QT QU Qdl QxC QlZ QaD Qge QrK Qee QQ Qat QjK Qd9 QbD Qao Qi8 QN Qa3 Qik Qad Qae.
Import QxD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
 
Theorem YgeA {F}(s y:state 64 F)log tab hp p args:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")tab ->lreach(Yh guestFn_jset)s p y ->YJ p(strlit "htab_set")args ->
Ya y(strlit "t")tab /\YwP s y hp log /\mapped y.
Proof.
intros M Hp Hi0 LogFit J Cap T L Hc.
unfold Yo in Hp.
pose proof(proj1 M)as C;unfold Ya in T.
cbn[Yh guestFn_jset body]in L.
apply Yhi in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & S1 & _ & L)];[ncall E0 Hc|].
destruct(YKh v1 S1)as(ox & oy & ->).
pose proof En1 as(vs1 & _ & Lk1 & _);unfold lookup_code in Lk1;rewrite C in Lk1.
pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs1 b1 ls1 rt1 Lk1(set_locals ls1(dec_clock s))z1 _ C Run1)as Data.
injection Data as Mem1 Gl1.
set(x1:=set_var(strlit "old")(panSem.RStruct[ValWord ox;ValWord oy])(set_locals(locals s)z1))in L.
assert(C1:code x1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
assert(Gx1:globals x1=globals s)by exact Gl1.
assert(Mx1:memory x1=memory s)by exact Mem1.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
apply Yew in L;destruct L as[[E0 _]|[L|(x2 & E2 & L)]];[ncall E0 Hc|exfalso;refine(YnX _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity|].
assert(E2':evaluate(journal_guard,x1)=(None,x2))by(rewrite<-E2;f_equal;f_equal;vm_compute;reflexivity).
destruct(YaBs x1 x2 _ C1 ltac:(rewrite Gx1;exact Cap)E2')as(-> & n0 & N0 & Room).
change(w2n n0<YbC)in Room.
apply Yl1 in L;destruct L as[[E0 _]|(v3 & Ev3 & _ & L)];[ncall E0 Hc|].
destruct(ld1 x1 _ v3 Ev3)as(ad & _ & ->).
assert(V3:exists bytes,Val(memory x1 ad)=ValWord bytes)by(destruct(memory x1 ad)as[w];exists w;reflexivity).
destruct V3 as(bytes & V3);rewrite V3 in L.
set(x3:=set_var(strlit "klen")(ValWord bytes)x1)in L.
apply Yhi in L;destruct L as[[E0 _]|(b4 & ls4 & rt4 & v4 & z4 & En4 & Run4 & _ & _ & L)];[ncall E0 Hc|].
pose proof En4 as(vs4 & A4 & Lk4 & _).
cbn[extra.OPT_MMAP eval]in A4;unfold x3 in A4;rewrite Yni in A4;cbn in A4;injection A4 as <-.
unfold lookup_code in Lk4;change(code x3)with(code x1)in Lk4;rewrite C1,Yet in Lk4.
destruct(_ && _)%bool in Lk4;[injection Lk4 as <- <- <-|discriminate Lk4].
set(c4:=set_locals(FEMPTY |++ list.ZIP(List.map fst[(strlit "n",One)],[ValWord bytes]))(dec_clock x3))in Run4.
assert(Hn:Ya c4(strlit "n")bytes)by(unfold Ya,c4;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdK c4 z4 bytes v4 C1 Hn Run4)as(p0 & Pp & Room4 & Lim4 & -> & Mem4 & G4).
change(FLOOKUP(globals x1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite Gx1,Hp in Pp;injection Pp as <-.
set(stop:=Yaa hp bytes)in *.
specialize(Room4 Hi0).
set(x4:=set_var(strlit "kc")(ValWord hp)(set_locals(locals x3)z4))in L.
assert(C4:code x4=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run4)C1).
assert(Gx4:globals x4=globals s |+(strlit "heap_ptr",ValWord stop))by(change(globals z4=globals s |+(strlit "heap_ptr",ValWord stop));rewrite G4;change(globals x1 |+(strlit "heap_ptr",ValWord stop)=globals s |+(strlit "heap_ptr",ValWord stop));rewrite Gx1;reflexivity).
assert(Mx4:memory x4=memory s)by(change(memory z4=memory s);rewrite Mem4;exact Mx1).
destruct(evaluate_invariants _ _ _ _ Run4)as(D4 & _ & B4 & _).
apply Yew in L;destruct L as[[E0 _]|[L|(x5 & E5 & L)]];[ncall E0 Hc| |].
{ destruct(call_leaf _ _ _ _ _ L)as(E0 & _);ncall E0 Hc. }
assert(Lkc:eval x4(Var Local(strlit "kc"))=Some(ValWord hp))by(cbn[eval];unfold x4;lk;reflexivity).
assert(Lkl:eval x4(Var Local(strlit "klen"))=Some(ValWord(n2w(w2n bytes))))by(rewrite n2w_w2n;cbn[eval];unfold x4,x3;lk;reflexivity).
rewrite YD0 in Lim4,Hi0.
pose proof(copy_call_range x4 x5 _ _ _ hp(w2n bytes)C4 Lkc Lkl ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(change(dimword 64)with 18446744073709551616;lia)E5)as W5.
assert(G5:globals x5=globals x4).
{ exact(Qik.globals_check_sound _ YzT
(panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "kc");Var Local(strlit "key");Var Local(strlit "klen")])eq_refl x4 x5 None C4 E5). }
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(C5:code x5=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E5)C4).
assert(Lt5:FLOOKUP(locals x5)(strlit "t")=Some(ValWord tab))
by(rewrite(kl _ _(strlit "t")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;exact T).
assert(Lo5:FLOOKUP(locals x5)(strlit "old")=Some(panSem.RStruct[ValWord ox;ValWord oy]))
by(rewrite(kl _ _(strlit "old")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;reflexivity).
assert(Lk5:FLOOKUP(locals x5)(strlit "kc")=Some(ValWord hp))
by(rewrite(kl _ _(strlit "kc")_ E5 ltac:(vm_compute;reflexivity));unfold x4;lk;reflexivity).
assert(Go:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals s)k).
{ intros k Nk;rewrite G5,Gx4,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]. }
assert(J5:FLOOKUP(globals x5)(strlit "journal")=Some(ValWord log))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);exact J).
assert(N5:FLOOKUP(globals x5)(strlit "journal_n")=Some(ValWord n0))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);rewrite<-Gx1;exact N0).
apply Yl1 in L;destruct L as[[E0 _]|(v6 & Ev6 & _ & L)];[ncall E0 Hc|].
pose proof(YaHY x5 log n0 J5 N5)as Es;change(eval x5 YaWs=Some v6)in Ev6;rewrite Es in Ev6;injection Ev6 as <-.
set(slot:=YgA log n0)in *.
set(x6:=set_var(strlit "r")(ValWord slot)x5)in L.
destruct(Ye8Q log n0 LogFit Room)as(SE & SH);fold slot in SE,SH.
assert(SL:w2n log<=w2n slot)by lia.
assert(I6:jinv x6 s tab ox hp slot log oy(globals x5)).
{ unfold jinv,x6;lk;split;[exact Lt5|split;[exact Lo5|split;[exact Lk5|split;[reflexivity|]]]].
split;[reflexivity|split;[exact C5|split;[exact(eq_trans D5(eq_trans D4 D1))|split;[exact(eq_trans B5(eq_trans B4 B1))|]]]].
intros a Low _;change(memory x5 a=memory s a);rewrite(W5 a(or_introl Low));rewrite Mx4;reflexivity. }
jst I6 L Hc x7 E7 0 SL SH LogFit.
jst I6 L Hc x8 E8 8 SL SH LogFit.
jst I6 L Hc x9 E9 16 SL SH LogFit.
jst I6 L Hc x10 E10 24 SL SH LogFit.
apply Yew in L;destruct L as[[E0 _]|[L|(xi & Ei & L)]];[ncall E0 Hc|apply YLq in L;[ncall L Hc|intros ? ? Hq;inversion Hq]|].
pose proof I6 as(Lt & _ & _ & _ & G & Cx & Dx & Bx & Mo).
assert(N10:FLOOKUP(globals x10)(strlit "journal_n")=Some(ValWord n0))by(rewrite G;exact N5).
pose proof(Yezy x10 xi n0 N10 Ei)as ->.
apply Yew in L;destruct L as[[E0 _]|[L|(xr & _ & L)]];[ncall E0 Hc| |apply YLq in L;[ncall L Hc|intros ? ? Hq;inversion Hq]].
destruct(call_leaf _ _ _ _ _ L)as(_ & ->).
split;[exact Lt|split;[exact Mo|split;[exact Cx|exact(eq_trans Dx(proj2 M))]]].
Qed.
End Qcit.

Module QbXW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QcGF Qcit Qlb QT QU Qax QGT Qtd QaD QNI Qbzw QQ Qh3 QfC Qf1 Qao QJ QaHq Qk2 QNM QaG QN Qaq Qar Qa3 Qx2 Qad Qbl QeE Qcd Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation js:=(Yh guestFn_jset).
Local Abbreviation hs:=(Yh guestFn_htab_set).

Lemma Ygev {F}(s en:state 64 F)hp:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->reached js s hs en ->
exists top,Yo en top /\w2n hp<=w2n top<=w2n Yy.
Proof.
intros C H Lim At.
assert(Check:excludes_site YlV Yl9 js=true)by(vm_compute;reflexivity).
refine(Ym0 js s(w2n hp)C _ YF5 index_set_heap_observer
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))_ _ At eq_refl).
intros p u args R Here.
pose proof(YaT _ _(proj1 permanent_sponge_checks)_ _ _ _ C Check R)as Absent.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.

Theorem YdTX {F}(s:state 64 F)log hp r:
mapped s ->
Yo s hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
YaM s hp r ->Ya s(strlit "t")(Yv r) ->
w2n log+YH<=w2n(Yv r) ->YzD js s log.
Proof.
intros M H Lim J Cap Tr T Floor.
split.
2:{ intros en At;destruct(YcVg false true s en(proj1 M)At)as(Bad & _);discriminate. }
intros en At.
destruct(Ygev s en hp(proj1 M)H Lim At)as(top & Pt & Grow & Max).
destruct(YcVg false false s en(proj1 M)At)as(_ & site & y & args & ls & rt & L & Call & Enter & ->).
pose proof(YAV s hp r(Yv r)88 Tr(or_introl(conj eq_refl eq_refl)))as(_ & _ & End0).
destruct(YgeA s y log(Yv r)hp site args
M H Lim ltac:(pose proof(w2n_lt hp);lia)J Cap T L Call)as(Ty & Frame & My).
destruct(targ js s site y(Ya1a false)args(proj1 journal_targs)L Call)as(rest & ->).
pose proof(YbHY y(Ya1a false)(strlit "t")rest _ ls rt ltac:(cbn;tauto)(proj1 My)Enter)as Tc.
assert(Te:Ya(set_locals ls(dec_clock y))(strlit "t")(Yv r)).
{ unfold Ya in *;rewrite Tc;exact Ty. }
pose proof(YHK s hp log r Tr Floor)as Apart.
assert(TrY:YaM y hp r).
{ eapply(Yed s y hp r Tr(YbN _ _ _ _(Yac _ _ _ _ L))
(QNI.reached_byte_order _ _ _ _(Yac _ _ _ _ L))).
intros b len a Seg W;pose proof(YAV s hp r b len Tr Seg)as(_ & _ & End).
pose proof(Apart log YH b len(conj eq_refl eq_refl)Seg)as Gap.
unfold YS in Gap;unfold YA in W;apply Frame;lia. }
destruct TrY as((Base & Width & Wide & Live) & Link).
assert(Ready:Ybb y top r).
{ refine(conj Base(conj Width(conj Wide _))).
exact(Ylh y y hp top _ _ _(table_lanes r)_ Live Grow Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
assert(TrE:YaM(set_locals ls(dec_clock y))top r)by(exact(Yhs y(set_locals ls(dec_clock y))top r eq_refl eq_refl eq_refl(conj Ready Link))).
destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 My)in Lookup.
destruct(YYK vs ls rt Lookup)as(_ & key & value & _ & _ & K & V).
exists top,r,key,value;refine(conj TrE(conj Pt(conj Max(conj Te(conj K(conj V(conj Floor _))))))).
lia.
Qed.
End QbXW.

Module Qdte.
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
Import QaB QT QU Qax QaJ QiB Qbi Qbzw QQ QanS Qat QJ Qac QN Qc7 QGf Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Permutation.
Import lemmas.

Local Lemma YhAH {F} writer(s en:state 64 F):
code s=Yi ->reached(Yh guestFn_alloc)s(update_body writer)en ->False.
Proof.
intros C At.
assert(Check:forallb(YaE(YddU writer)writer_family)(functions guestAst)=true)
by(destruct writer;vm_compute;reflexivity).
pose proof(YaT _ _ Check(Yh guestFn_alloc)s _ _ C ltac:(destruct writer;vm_compute;reflexivity)At)as Bad.
destruct writer;discriminate Bad.
Qed.
Local Lemma YhAy {F} writer(s en:state 64 F)k sh args q vs body ls rt val z:
code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)(strlit "alloc")vs=Some(body,(ls,rt)) ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
reached(DecCall k sh(strlit "alloc")args q)s(update_body writer)en ->
reached q(set_var k val(set_locals(locals s)z))(update_body writer)en.
Proof.
intros C A L E R.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(a & u & Step & Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(ws & W & B & _)end;rewrite A in W;injection W as <-;rewrite L in B;injection B as <- <- _.
- unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exfalso;eapply YhAH;[|exact Rest];exact C.
- match goal with H:evaluate _=_|-_=>first[rewrite E in H;injection H as <- <-;exact Rest|rewrite H in E;injection E as -> ->;exact Rest]end.
Qed.
Lemma YlH6 {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->evaluate(YGT,s)=(Some(panSem.Return ret),t) ->
exists en fin,mapped en /\locals en=locals s |+(strlit "v",ValWord hp) /\globals en=globals s |+(strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
w2n hp+32<=w2n(Yaa hp(n2w 32))<=w2n Yy /\memaddrs en=memaddrs s /\be en=be s /\
(forall x,w2n x<w2n hp ->memory en x=memory s x) /\evaluate(Yazg,en)=(None,fin) /\Yl t=Yl fin /\
(forall writer u,reached YGT s(update_body writer)u ->reached Yazg en(update_body writer)u).
Proof.
intros M H Fit Run;unfold YGT in Run.
destruct(YPO _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs & body & ls & rt & val & z & last & Args & Look & _ & Call & _ & Body & ->).
assert(Route:forall writer u,reached YGT s(update_body writer)u -> reached(Seq value_store(Seq Yazg(panLang.Return(panLang.Const(n2w 0))))) (set_var(strlit "v")val(set_locals(locals s)z))(update_body writer)u).
{ intros writer u At;exact(YhAy writer s u _ _ _ _ _ _ _ _ _ _(proj1 M)Args Look Call At). }
injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?a)=_=>set(entry:=a)in Call end.
destruct(YdK entry z(n2w 32)val(proj1 M)eq_refl Call)as(p & P & Room & Limit & -> & Mem & G).
change(Yo s p)in P;unfold Yo in H,P;rewrite H in P;injection P as <-.
lazymatch type of Body with evaluate(_,?a)=_=>set(b:=a)in Body end.
destruct(YaB value_store _ _ _ _ eq_refl Body)as(en & Store & Rest).
destruct(YaB Yazg _ _ _ _ eq_refl Rest)as(fin & Write & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Call M)).
assert(V:Ya b(strlit "v")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybi _ _ _ _ Store)as(L & Gl).
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & Byte & _);destruct(evaluate_invariants _ _ _ _ Call)as(D' & _ & Byte' & _).
exists en,fin;split;[exact(YP _ _ _ _ Store Mb)|split;[exact L|split;[exact(eq_trans Gl G)|]]].
split;[exact(conj(Room Fit)Limit)|split;[exact(eq_trans D D')|split;[exact(eq_trans Byte Byte')|]]].
split;[intros x Low;rewrite(Ysh b en(Var Local(strlit "v")) (Var Local(strlit "value"))hp(w2n hp)Mb V(N.le_refl _)Store x Low);change(memory z x=memory s x);rewrite Mem;reflexivity|].
split;[exact Write|split;[reflexivity|]].
intros writer u At.
destruct(Ya5 _ _ _ _(Route writer u At))as[(Bad & _)|(p & a & Step & Deep)];[destruct writer;discriminate Bad|].
inversion Step;subst.
- destruct(Ya5 _ _ _ _ Deep)as[(Bad & _)|(q & c & S & _)];[destruct writer;discriminate Bad|inversion S].
- unfold b in Store;assert(en=a)by congruence;subst a.
destruct(Ya5 _ _ _ _ Deep)as[(Bad & _)|(q & c & S & Dp)];[destruct writer;discriminate Bad|].
inversion S;subst;[exact Dp|].
destruct(Ya5 _ _ _ _ Dp)as[(Bad & _)|(w & d & Z & _)];[destruct writer;discriminate Bad|inversion Z].
Qed.
End Qdte.

Module Qcth.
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
Import QbXW Qdte QT QU QaD Qbi Qbzw QQ QD5 QJ QaHq Qk2 QNM QaG QN Qaq Qar QGf Qad QeE Qcd Qae.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).

Lemma YgqZ {F} writer(s u:state 64 F)r value key target query val:
mapped s ->Ya s target(Yv r) ->Ya s query key ->Ya s val value ->
reached(YcsU target query val)s(update_body writer)u ->
exists ls,Ya(set_locals ls(dec_clock s))(strlit "t")(Yv r) /\
reached js(set_locals ls(dec_clock s))(update_body writer)u.
Proof.
intros M T K V Run.
destruct(Ya5 _ _ _ _ Run)as[(Bad & _)|(a & b & Step & Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(vs & Args & Lookup & _)end.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in T,K,V;rewrite T,K,V in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(js,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
eexists;split;[|exact Rest];reflexivity.
Qed.

Theorem Yfhd {F}(s t:state 64 F)log hp r addr ret:
mapped s ->
Yo s hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
YaM s hp r ->Ya s(strlit "inner")(Yv r) ->Ya s(strlit "key")addr ->
w2n log+YH<=w2n(Yv r) ->
evaluate(YGT,s)=(Some(panSem.Return ret),t) ->
YzD YGT s log.
Proof.
intros M H Fit J Cap Tr T K Floor Run.
destruct(YlH6 s t hp ret M H Fit Run)as(y & fin & My & Loc & G & Span & Dom & Byte & Old & _ & _ & Route).
set(top:=Yaa hp(n2w 32))in *.
assert(Hy:Yo y top)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(TrY:YaM y hp r).
{ refine(Yed s y hp r Tr Dom Byte _).
intros b len x Seg W;pose proof(YAV s hp r b len Tr Seg)as(_ & _ & End).
unfold YA in W;apply Old;lia. }
destruct TrY as((Base & Width & Wide & Live) & Link).
assert(Ready:Ybb y top r).
{ refine(conj Base(conj Width(conj Wide _))).
exact(Ylh y y hp top _ _ _(table_lanes r)_ Live ltac:(lia)Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
assert(P:forall ls,Ya(set_locals ls(dec_clock y))(strlit "t")(Yv r) ->
YzD js(set_locals ls(dec_clock y))log).
{ intros ls Te;refine(YdTX(set_locals ls(dec_clock y))log top r My Hy(proj2 Span)_ _
(Yhs y(set_locals ls(dec_clock y))top r eq_refl eq_refl eq_refl(conj Ready Link))Te Floor).
- change(FLOOKUP(globals y)(strlit "journal")=Some(ValWord log));rewrite G,FLOOKUP_UPDATE;exact J.
- change(FLOOKUP(globals y)(strlit "journal_cap")=Some(ValWord(n2w YbC)));rewrite G,FLOOKUP_UPDATE;exact Cap. }
assert(Origin:forall writer u,reached YGT s(update_body writer)u ->
exists ls,Ya(set_locals ls(dec_clock y))(strlit "t")(Yv r) /\
reached js(set_locals ls(dec_clock y))(update_body writer)u).
{ intros writer u At;refine(YgqZ writer y u r hp addr(strlit "inner")(strlit "key")(strlit "v")My _ _ _(Route writer u At));
unfold Ya;rewrite Loc,FLOOKUP_UPDATE;[exact T|exact K|reflexivity]. }
split;intros u At.
- destruct(Origin false u At)as(ls & Te & Deep);exact(proj1(P ls Te)u Deep).
- destruct(Origin true u At)as(ls & Te & Deep);exact(proj2(P ls Te)u Deep).
Qed.
End Qcth.

Module Qb3p.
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
Import QaB Qcth QU QaD Qbi Qbzw QQ QbN QJ QaHq QN Qar QCw QGf Qad Qcd Qae.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.


Theorem Yco3 {F}(s t:state 64 F)log hp r addr ret:
mapped s ->
Yo s hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
YaM s hp r ->FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(Yv r)]) ->Ya s(strlit "key")addr ->
w2n log+YH<=w2n(Yv r) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
YzD Yqn s log.
Proof.
intros M H Fit J Cap Tr Pair K Floor Run.
destruct(YaB YzI _ s t ret eq_refl Run)as(u & Sel & Tail).
assert(Route:forall writer x,reached Yqn s(update_body writer)x ->
reached YGT u(update_body writer)x).
{ intros writer x At.
destruct(Ya5 _ _ _ _ At)as[(Bad & _)|(a & b & Step & Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst.
- destruct(Ya5 _ _ _ _ Rest)as[(Bad & _)|(p & c & S & D)];[destruct writer;discriminate Bad|].
inversion S;subst.
match goal with W:eval _ _=Some(ValWord ?v)|-_=>cbn[YCp eval]in W;rewrite Pair in W;
change(Some(ValWord(n2w 0))=Some(ValWord v))in W;injection W as <- end.
change(reached(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))))c(update_body writer)x)in D.
destruct(Ya5 _ _ _ _ D)as[(Bad & _)|(q & d & Z & _)];[destruct writer;discriminate Bad|inversion Z].
- assert(b=u)by congruence;subst b;exact Rest. }
unfold YzI in Sel;rewrite evaluate_eqn in Sel;cbn[YCp evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcU _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yv r))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(Yv r))s)in *.
assert(T:Ya u(strlit "inner")(Yv r))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")addr)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
destruct(Yfhd u t log hp r addr ret M H Fit J Cap
(Yhs s u hp r eq_refl eq_refl eq_refl Tr)T Ku Floor Tail)as(Sets & Deletes).
split;intros x At;[exact(Sets x(Route false x At))|exact(Deletes x(Route true x At))].
Qed.
End Qb3p.

Module QbJ0.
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
Import QaB QbS2 Qctg QeH QT Qah QU Qba QaD QQ QaAO QaG QN Qaq Qar QCw QBY Qad Qcd Qae.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).


Theorem YbuG {F}(s t:state 64 F)hp log target key valuekey ret owns peers:
mapped s ->Yo s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
YaM s hp target ->YKX s hp target key ->
Ya s(strlit "outer")(Yv target) ->Ya s(strlit "addr")key ->
YcS s hp owns(target::peers) ->
(forall q,List.In q peers ->Yv target<>Yv q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log YH ->Ya s(strlit "key")valuekey ->
eval s YCp=Some(ValWord(n2w 1)) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
exists top row src,Yo t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n Yy /\
Yv row=Yv target /\Yas row=Yas target /\
Yv src=hp /\Yas src=32 /\YaM t top src /\
YcS t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->Yv src<>Yv q) /\
(forall b len a,owns b len ->YS b len log YH ->YA b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YV q b len ->YA b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log KV Guard Run.
destruct(YaB YzI _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold YzI in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Yo3,s)=(None,u))in Sel.
destruct(YbLf s u hp log target key owns peers M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Sel)
as(h & row & src & Ptr & A & Grow & Id & Width & Addr & Size & Ready & Empty & Name & Loc & Gu & Nu & Keep & Rest).
assert(Stable:forall k,Y3l k ->keeps_key k Ydm Yo3=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_ & Table)Checked;exact(Yao _ _ Table(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
destruct(Yd3W u t h log src valuekey ret owns(row::peers) (YP _ _ _ _ Sel M)Ptr(proj2 Grow)
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)
Ready(or_introl Empty)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact KV)Gu Nu
ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Tail)
as(top & updated & Pt & At & Span & Eq & W & Rt & Gt & Keep' & Rest').
exists top,row,updated;split;[exact Pt|split;[exact At|split;[lia|split;[exact Id|split;[exact Width|]]]]].
split;[exact(eq_trans Eq Addr)|split;[exact(eq_trans W Size)|split;[exact Rt|split;[exact Gt|]]]].
split;[rewrite Eq;exact Nu|split].
- intros b len a O Gap Cell;exact(eq_trans(Keep' b len a O Gap Cell)(Keep b len a O Gap Cell)).
- intros q b len a I Seg Cell;exact(eq_trans(Rest' q b len a(or_intror I)Seg Cell)(Rest q b len a I Seg Cell)).
Qed.
End QbJ0.

Module QaOG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qtj Qpa QCE Qas QU Qp7 Qr3 QaD Qu7 Qj8 QCH QBQ QQ Qaoq Qac QaLc QEF QapY QBf Qar QaLe QaDn QCw.
Import QaC7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

 
Definition YEU {F}(en:state 64 F)tx(floor:word 64)log kb address lo items hp outer registry count:=
FLOOKUP(globals en)journal_key=Some(ValWord count) /\
w2n floor<=w2n hp /\Yv outer=address /\
Ym1 en tx hp log kb outer registry /\
YrX en log(w2n count)(Yvx en tx address registry) /\
YwZ en log(w2n count)outer registry /\
Ykv en log(w2n count)hp outer /\YUH en tx log(w2n count)hp registry /\
YPF lo registry /\
(forall ptr,YfM registry ptr ->exists q,List.In q items /\Yv q=ptr) /\
(eval en YCp=Some(ValWord(n2w 1)) \/exists src,List.In src registry /\Yas src=32 /\
FLOOKUP(locals en)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(Yv src)])).

Theorem YahU {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
mapped s ->G s ->R s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
evaluate(Yawd,s)=(Some(panSem.Return ret),t) ->
exists en fin hp outer registry count,(YDZ s ->YDZ en) /\Yl en=Yl s /\mapped en /\G en /\R en /\Ya en(strlit "addr")target /\
Ya en(strlit "key")kb /\Ya en(strlit "outer")address /\
YEU en tx prior log kb address lo items hp outer registry count /\
evaluate(Yqn,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros G R M Gs Rs Before After Addr Key Table Run.
pose proof Rs as(reg & (count & Count & Cap & (hp & outer & registry & Eq & Grow & Id & Live & Ptr & Keys & Inner)
& Targets & _ & _ & _ & Cover) & Low).
subst address.
pose proof Live as(_ & _ & _ & _ & _ & _ & _ & _ & (Row & _) & Owned).
destruct(YgRf s t hp outer registry target ret M Row Owned Table Addr Run)
as(en & fin & Frame & Exit & Loc & Body & Choice).
exists en,fin,hp,outer,registry,count;split.
{ intros Width value Read;apply Width;rewrite Loc in Read by discriminate;exact Read. }
split;[exact Frame|].
split;[change(mapped(Yl en));now rewrite Frame|].
split;[exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)|].
split;[exact(YcK s en bs pl rows n bo arr tx prior log kb(Yv outer) (BuilderKeyBuffer buf)msg fence first lo items Before After Frame Rs)|].
split;[unfold Ya;rewrite Loc by discriminate;exact Addr|].
split;[unfold Ya;rewrite Loc by discriminate;exact Key|].
split;[unfold Ya;rewrite Loc by discriminate;exact Table|].
split;[|exact(conj Body Exit)].
unfold YEU.
assert(J:YrX s log(w2n count)(Yvx s tx(Yv outer)registry)).
{ intros i I;destruct(Targets i I)as(tab & key & old & A & B & C & T).
exists tab,key,old;refine(conj A(conj B(conj C _))).
destruct T as[T|[T|T]];[now left|right;now left|right;right;exact(proj2(Eq tab)T)]. }
refine(conj _(conj Grow(conj eq_refl(conj _(conj _(conj _(conj _(conj _(conj _(conj _ Choice)))))))))).
- rewrite(f_equal(@globals 64 _)Frame:globals en=globals s);exact Count.
- exact(Ybay s en tx hp log kb outer registry Frame Live).
- change(YrX(Yl en)log(w2n count)(Yvx(Yl en)tx(Yv outer)registry));rewrite Frame;exact J.
- change(YwZ(Yl en)log(w2n count)outer registry);rewrite Frame;exact Ptr.
- change(Ykv(Yl en)log(w2n count)hp outer);rewrite Frame;exact Keys.
- change(YUH(Yl en)tx log(w2n count)hp registry);rewrite Frame;exact Inner.
- intros p H;exact(Low p(proj1(Eq p)H)).
- intros p H;exact(Cover p(proj1(Eq p)H)).
Qed.
End QaOG.

Module Qcti.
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
Import panProps.
Import QbXW Qcth QT QU Qax QxD QaD Qu7 Qgt Qbi Qbzw QQ QH4 QJ QaHq Qk2 QNM QaG QN Qaq Qar QBY QeE Qcd.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).


Lemma Yh8j {F} writer(s u:state 64 F):
code s=Yi ->reached YabH s(update_body writer)u ->False.
Proof.
intros C At.
assert(Check:forallb(YaE(YddU writer)YQr)(functions guestAst)=true)
by(destruct writer;vm_compute;reflexivity).
pose proof(YaT _ _ Check YabH s _ _ C ltac:(destruct writer;vm_compute;reflexivity)At)as Bad.
destruct writer;discriminate Bad.
Qed.

Theorem YdJy {F}(s t:state 64 F)tx hp log buf r prior addr:
mapped s ->Ym1 s tx hp log buf r prior ->
Ya s(strlit "outer")(Yv r) ->Ya s(strlit "addr")addr ->
evaluate(Yo3,s)=(None,t) ->
YzD Yo3 s log /\
(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k).
Proof.
intros M(_ & _ & Base0 & Al & H & Fit & J & Cap & (Tr & Floor & _) & _)T K Run.
unfold Yo3 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YabH,s))as[[res|]y]eqn:Alloc in Run;[discriminate Run|].
destruct(Yakj s y(strlit "inner")hp(fun _ _=>False) []M H Base0 Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)
as(Loc & G & Old & top & src & Hy & Align & Span & Name & _).
pose proof(YP _ _ _ _ Alloc M)as My.
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
assert(Route:forall writer u,reached Yo3 s(update_body writer)u ->
reached Ybls y(update_body writer)u).
{ intros writer u At.
destruct(Ya5 _ _ _ _ At)as[(Bad & _)|(a & b & Step & Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst.
- exfalso;exact(Yh8j writer _ _(proj1 M)Rest).
- assert(b=y)by congruence;subst b;exact Rest. }
split.
2:{ intros k Ne;rewrite(kl _ _ k _ Run ltac:(vm_compute;reflexivity));exact(Loc k Ne). }
assert(TrY:YaM y hp r).
{ refine(Yed s y hp r Tr Dom Byte _).
intros b len x Seg W;pose proof(YAV s hp r b len Tr Seg)as(_ & _ & End).
unfold YA in W;apply Old;lia. }
destruct TrY as((Base & Width & Wide & Live) & Link).
assert(Ready:Ybb y top r).
{ refine(conj Base(conj Width(conj Wide _))).
exact(Ylh y y hp top _ _ _(table_lanes r)_ Live ltac:(lia)Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
assert(P:forall ls,Ya(set_locals ls(dec_clock y))(strlit "t")(Yv r) ->
YzD js(set_locals ls(dec_clock y))log).
{ intros ls Te;refine(YdTX(set_locals ls(dec_clock y))log top r My Hy(proj2 Span)_ _
(Yhs y(set_locals ls(dec_clock y))top r eq_refl eq_refl eq_refl(conj Ready Link))Te Floor).
- change(FLOOKUP(globals y)(strlit "journal")=Some(ValWord log));rewrite G by(cbn;tauto);exact J.
- change(FLOOKUP(globals y)(strlit "journal_cap")=Some(ValWord(n2w YbC)));rewrite G by(cbn;tauto);exact Cap. }
assert(Origin:forall writer u,reached Yo3 s(update_body writer)u ->
exists ls,Ya(set_locals ls(dec_clock y))(strlit "t")(Yv r) /\
reached js(set_locals ls(dec_clock y))(update_body writer)u).
{ intros writer u At;refine(YgqZ writer y u r hp addr(strlit "outer")(strlit "addr")(strlit "inner")My _ _ Name(Route writer u At));
unfold Ya;rewrite Loc by discriminate;[exact T|exact K]. }
split;intros u At.
- destruct(Origin false u At)as(ls & Te & Deep);exact(proj1(P ls Te)u Deep).
- destruct(Origin true u At)as(ls & Te & Deep);exact(proj2(P ls Te)u Deep).
Qed.
End Qcti.

Module Qdtf.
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
Import QaqN Qim QeE QF6 QhU QaS Qab.
Import QbXj QD5.
Import QH4.
Import QaMR QLc Qb2E QeH Qah Qba.
Theorem YkCC {F}(s t:state 64 F)hp log outer prior key owns peers:
let a:=table_arrays_at outer in let bits:=(n2w(Yas outer)*n2w 8)%w in
sourceBase<=w2n hp ->aligned 3 hp ->YcS s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
owns log YH ->
(Yd5 s(Yv outer) \/Yoi(Yv outer)hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)) ->
mapped s ->Ya s(strlit "outer")(Yv outer) ->Ya s(strlit "addr")key ->
YgQ s(Yv outer)bits(YfM prior) ->
evaluate(Yo3,s)=(None,t) ->
exists top row src,Yv src=hp /\Yas src=32 /\Yo t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n Yy /\Yv row=Yv outer /\
YaM t top row /\YgQ t(Yv row)bits(YfM(src::prior)) /\YTl t row(src::prior) /\Yas row=Yas outer /\YaM t top src /\Yd5 t(Yv src) /\
Yat(fun b n=>b=log /\n=YH)row /\Yat(fun b n=>b=log /\n=YH)src /\Yat(YV row)src /\
Ya t(strlit "inner")(Yv src) /\(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k).
Proof.
intros a bits Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Owned Run.
unfold Yo3 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YabH,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(Yakj s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)
as(Loc & G & Keep & next & src & Ptr & A & Grow & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
assert(Old:forall b n x,YV outer b n ->YA b n x ->memory mid x=memory s x).
{ intros b n x Seg Cell;apply Keep;pose proof(Yil s hp outer b n Row Seg);unfold YA in Cell;lia. }
assert(Q:Yd5 mid(Yv outer) \/Yoi(Yv outer)next(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride outer)key(Yas outer)).
{ destruct Query as[Z|Q].
- left;unfold Yd5,Yj in *;rewrite(Old(Yv outer)88);[exact Z|left;auto|].
pose proof(Yil s hp outer(Yv outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:Yat(fun b n=>b=log /\n=YH)outer).
{ intros b n c k[-> ->]D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
assert(Inside:Yat(fun b n=>b=log /\n=YH)src).
{ intros b n c k[-> ->]D;exact(proj2(proj1 Peers src(or_introl eq_refl))_ _ _ _ Log D). }
assert(Z:Yaj mid(Yv src)24(n2w 0))by(rewrite Addr;exact(YcsT s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(YbqZ mid next src Ready Z)as(Src & Empty & _).
assert(Apart:Yat(YV src)outer).
{ apply(proj2 Peers outer src);[right;left;reflexivity|left;reflexivity|rewrite Addr;exact(Others outer(or_introl eq_refl))]. }
destruct(YgQ4 mid t next log outer src prior key
(Yqf mid hp next outer(Yed s mid hp outer Row Dom Byte Old)ltac:(lia))
Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)
Outside Q(YP _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)
ltac:(unfold Ya;rewrite Loc by discriminate;exact K)ltac:(rewrite Addr;exact Name)Src Empty Apart Inside ltac:(pose proof(Bounds _ _ Log);lia)Width
(YUS s mid hp outer _ _ Row Dom Old Owned)Run)as(top & row & P & Align & Size & Id & R & O & I & W & Linked & E & Out & Pair).
destruct(YcW mid t None _ _ Run)as(fn & ls & rt & rv & fin & _ & _ & _ & Locals).
exists top,row,src;refine(conj Addr(conj Width(conj P(conj Align(conj _(conj Id(conj R(conj O(conj I(conj W(conj Linked(conj E(conj Out(conj Inside(conj Pair _)))))))))))))));[lia|].
split;[unfold Ya;rewrite Locals,Addr;exact Name|intros k Ne;rewrite Locals;apply Loc;exact Ne].
Qed.
End Qdtf.

Module Qdtg.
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
Import panProps.
Import QaB Qcti Qcth QeH QT Qah QU Qba QaD Qu7 Qbi Qbzw QQ QJ QaHq QaAO QNM QaG QN Qar Qx2 QCw Qdtf QBY QGf.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).



Theorem YjH7 {F}(s t:state 64 F)tx hp log buf r prior addr key ret:
mapped s ->Ym1 s tx hp log buf r prior ->
Ya s(strlit "outer")(Yv r) ->Ya s(strlit "addr")addr ->
YKX s hp r addr ->Ya s(strlit "key")key ->
eval s YCp=Some(ValWord(n2w 1)) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
YzD Yqn s log.
Proof.
intros M Dir T K Query KV Guard Run.
destruct(YaB YzI _ s t ret eq_refl Run)as(u & Sel & Tail).
assert(Route:forall writer x,reached Yqn s(update_body writer)x ->
reached Yo3 s(update_body writer)x \/ reached YGT u(update_body writer)x).
{ intros writer x At.
destruct(Ya5 _ _ _ _ At)as[(Bad & _)|(a & b & Step & Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst.
- left;destruct(Ya5 _ _ _ _ Rest)as[(Bad & _)|(p & c & S & D)];[destruct writer;discriminate Bad|].
inversion S;subst.
match goal with W:eval _ _=Some(ValWord _)|-_=>rewrite Guard in W;injection W as <- end.
exact D.
- assert(b=u)by congruence;subst b;right;exact Rest. }
unfold YzI in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Yo3,s)=(None,u))in Sel.
destruct(YdJy s u tx hp log buf r prior addr M Dir T K Sel)as((Sets & Dels) & Loc).
destruct Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (R & L & _) & O).
pose proof(YAV s hp r _ _ R(or_introl(conj eq_refl eq_refl)))as(_ & _ & Header).
set(P:=fun(b:word 64)(n:N)=>b=log /\n=YH).
assert(G:YcS s hp P[r]).
{ split;[intros q[<-|[]];exact(conj(proj1 R)(YHK s hp log r R L))|intros q p[<-|[]][<-|[]];congruence]. }
destruct(YkCC s u hp log r prior addr P[]Base Al G ltac:(intros c len[-> ->];lia)
R H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap(conj eq_refl eq_refl)Query M T K O Sel)
as(top & row & src & Created & _ & Ptr & _ & Grow & _ & _ & _ & _ & _ & Ready & _ & _ & _ & _ & Name & _).
assert(Stable:forall k,Y3l k ->keeps_key k Ydm Yo3=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_ & Table)Checked;exact(Yao _ _ Table(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
destruct(Yfhd u t log top src key ret(YP _ _ _ _ Sel M)Ptr(proj2 Grow)
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)
Ready Name ltac:(unfold Ya;rewrite Loc by discriminate;exact KV)ltac:(rewrite Created;lia)Tail)as(VS & VD).
split;intros x At.
- destruct(Route false x At)as[A|A];[exact(Sets x A)|exact(VS x A)].
- destruct(Route true x At)as[A|A];[exact(Dels x A)|exact(VD x A)].
Qed.
End Qdtg.

Module QbaY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qtj Qpa QCE Qas QU Qp7 Qr3 QaD Qu7 Qj8 QCH QBQ QQ Qaoq Qac QaLc QEF QapY QBf Qar QaDn QCw QaOG QZ QaWM QaHq QaAO QaR Qbpf QbGg Qaq Qad QrC Qdk.
Import Qdtg Qb3p.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

Lemma YahZ {F}(s:state 64 F)tx hp log kb outer registry target:
Ym1 s tx hp log kb outer registry ->w2n target<=w2n log ->
YKX s hp outer target.
Proof.
intros(_ & _ & _ & Al & _ & _ & _ & _ & ((Ready & _) & Bound & _) & _)Early.
destruct Ready as(_ & Width & _ & _ & _ & _ & _ & End & pos & z & ls & free & Lay & _).
assert(Small:Yas outer<=60)by(unfold YkQ in Width;intuition lia).
change YH with 16777216 in Bound.
right;eapply YaQ1;[exact Lay|exact End|exact Al|left;lia].
Qed.

Theorem Yg9u {F}(s t:state 64 F)bs tx floor log kb address lo items hp outer registry count msg fence first owns target ret:
mapped s ->YZ s bs tx msg fence first owns ->
YEU s tx floor log kb address lo items hp outer registry count ->
88<=w2n log ->w2n log+YH<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YCp=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YKX s hp outer target) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
exists last sources,FLOOKUP(globals t)journal_key=Some(ValWord last) /\w2n last<=YbC /\
YM3 t tx floor log kb address sources(w2n last) /\
YrX t log(w2n last)(Yvx t tx address sources) /\YPF lo sources /\
((w2n last=w2n count+1 /\sources=registry) \/
(w2n last=w2n count+2 /\exists fresh,Yv fresh=hp /\Yas fresh=32 /\sources=fresh::registry)).
Proof.
intros M Tables(N0 & Grow & Id & Live & Targets & Ptr & Keys & Inner & Low & Cover & Choice)
L After Older Buf Hp Addr K Table Query Run.
subst address.
assert(Inc:forall n:word 64,w2n n<YbC ->w2n(n+n2w 1)%w=w2n n+1).
{ intros n I;apply Yq;change(dimword 64)with 18446744073709551616;unfold YbC in I;lia. }
assert(Weaken:forall rs n,YM3 t tx hp log kb(Yv outer)rs n ->
YM3 t tx floor log kb(Yv outer)rs n).
{ intros rs n(top & row & members & Eq & G & Rest).
exists top,row,members;exact(conj Eq(conj(N.le_trans _ _ _ Grow G)Rest)). }
pose proof Live as(_ & _ & _ & Al & _ & _ & _ & _ & (_ & _ & Each & _) & _).
destruct Choice as[Miss|(src & I & _ & Pair)].
- pose proof Tables as(top & _ & _ & _ & H & _ & _ & _ & Tx & Fst & Msg & Bound & _).
pose proof Live as(_ & _ & _ & _ & H0 & _).
unfold Yo in H,H0;rewrite H0 in H;injection H as <-.
assert(Q:YKX s hp outer target).
{ destruct(Query Miss)as[Early|Q];[exact(YahZ s tx hp log kb outer registry target Live Early)|exact Q]. }
pose proof(YjH7 s t tx hp log kb outer registry target kb ret M Live Table Addr Q K Miss Run)as Updates.
destruct(Ylnv s t bs tx hp log kb outer registry msg fence first owns count target kb ret
M Tables Live Targets Ptr Keys Inner N0 L ltac:(lia)Older(or_intror After)ltac:(lia)Table Addr Q K Miss Updates Run)
as(fresh & A & Width & C & Cap & Dir & Last).
exists((count+n2w 1)+n2w 1)%w,(fresh::registry);split;[exact C|].
rewrite !Inc by(try rewrite Inc by lia;lia).
replace(w2n count+1+1)with(w2n count+2)by lia.
refine(conj Cap(conj(Weaken _ _ Dir)(conj Last(conj _ _)))).
+ apply YgDN;[exact Low|now rewrite A].
+ right;split;[reflexivity|exists fresh;auto].
- destruct(Each src I)as(Tr & Earlier & Floor & _).
pose proof Live as(_ & _ & _ & _ & Ptr0 & Fit & J & Capacity & _).
pose proof(Yco3 s t log hp src kb ret M Ptr0 Fit J Capacity Tr Pair K Floor Run)as Updates.
destruct(YcCJ s t tx hp log kb outer registry count src kb ret M Live I Targets Ptr Keys Inner
N0 L ltac:(lia) (or_intror After)Pair K(YaqY s hp kb src Al Tr Earlier)Updates Run)
as(C & Cap & Dir & Last).
exists(count+n2w 1)%w,registry;split;[exact C|].
rewrite Inc by exact Cap.
refine(conj _(conj(Weaken _ _ Dir)(conj Last(conj Low _))));[lia|left;auto].
Qed.
End QbaY.

Module Qa9F.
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
Import QaA Qcis Qbnm Qb3p QbJ0 QbaY QaOG QU QzN QJB QLb Qp7 QZ QaD QaWM Qj8 QQ QbW QaAO Qbf QaG QN Qar QCw Qbpf Qad.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.




Local Lemma decided_refl(a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.
Definition YQX(target:table_instance) (xs:list table_instance):=
List.filter(fun q=>negb(bool_decide(Yv q=Yv target)))xs.
Lemma Yrl target xs q:List.In q(YQX target xs) <->
List.In q xs /\Yv q<>Yv target.
Proof.
unfold YQX;rewrite List.filter_In,negb_true_iff;split;intros(I & E);split;try assumption.
- intro Eq;rewrite Eq,decided_refl in E;discriminate.
- destruct(bool_decide _)eqn:D;[apply bool_decide_spec in D;contradiction|reflexivity].
Qed.
End Qa9F.

Module QcGG.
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
Import QaA QaB Qctf QcGE QaSB QbS2 Qa9F QbaY QaOG QaC7 QeH Qas Qah QU QJB QLb Qp7 Qap Qba QaD QQ Qcf QbN QaG QN Qar QCw QBY Qad Qcd.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.




Import panProps.
Import Parameters.
Theorem Ye5T {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address lo items hp outer registry count target ret ev rec:
let builder:=BuilderKeyBuffer buf in
mapped s ->Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
YEU s tx prior log kb address lo items hp outer registry count ->
w2n log+YH<=w2n tx ->w2n target<=w2n log ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
YDZ s ->YG ev ->Ya0 s ev rec ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->Ya0 t ev rec.
Proof.
intros builder M(prev & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & PF & Cover & Choice)After Low Addr K Table Four Fr Stack Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold Yo in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=YR bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log YH)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Lay as(_ & _ & _ & _ & TxEnd & FM & MF & FH & _).
assert(Room:w2n log+YH<=w2n hp)by lia.
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(Yaa0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
pose proof(YahZ s tx hp log kb outer registry target Live Low)as Q.
set(rest:=YQX outer active).
assert(Group:YcS s hp owns(outer::(items++rest))).
{ apply(Ywe s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(Yrl _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yv outer<>Yv q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(Yrl _ _ _)I0)))]. }
destruct(YaB YzI _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold YzI in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(Yo3,s)=(None,u))in Sel.
destruct(YbLf s u hp log outer target owns(items++rest)M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log Sel)
as(h & row & src & PtrU & A & Grow & Id & Width & New & Size & Ready & Empty & Name & Loc & Gu & Nu & Keep & Rest).
assert(Stable:forall k,Y3l k ->keeps_key k Ydm Yo3=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_ & Closed)Checked;exact(Yao _ _ Closed(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
refine(YcEY u t h log src kb ret ev rec(YP _ _ _ _ Sel M)PtrU(proj2 Grow)Ready ltac:(rewrite New;lia)ltac:(lia)Fr
(Yfa6 s u tx hp log kb outer registry target ev rec M Live Room Fr Stack Table Addr Sel)_
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read.
- destruct(Each r I)as(Tr & Earlier & Far & _).
destruct(YaB YzI _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold YzI in Sel;rewrite evaluate_eqn in Sel;cbn[YCp evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcU _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yv r))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(Yv r))s)in *.
assert(T:Ya u(strlit "inner")(Yv r))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")kb)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
refine(YcEY u t hp log r kb ret ev rec M H Fit(YhL s u hp r eq_refl Tr)Far Room Fr(YpM s u ev rec eq_refl Stack)_ J Cap T Ku Tail).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read.
Qed.
End QcGG.

Module Qcad.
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
Import QTS QaGY QCE QT QU Qp7 QaK Qap QaD QaV QQ Qbp QaH Qcf QJ Qac Qag QiU QN QEZ Qay.
Import Qar.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Local Lemma sstore_route:exists n,YfR(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Local Lemma sstore_fn:FLOOKUP Yi(strlit "op_sstore")=Some([], (Yh guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma YcB8 {F} (Q:list table_instance->state 64 F->Prop)
(Keep:forall items x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y)main(start a out:state 64 F)ev rec bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
reached main start Yz a ->
eval a Yan=Some(ValWord(n2w 85)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
let P:=fun z:state 64 F=>exists items,Ybs z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Q items z in
(forall h y r,reached main start(Yh guestFn_op_sstore)h ->
Yl h=Yl a ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yaf r ->
P y /\Ya0 y ev rec) ->
evaluate(Yz,a)=(None,out) ->P out /\Ya0 out ev rec.
Proof.
intros Site Fetch M Fe Gap Low Before After P Body Call.
set(en_d:=YaY a(n2w 85)).
pose proof(Yis main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->P x /\Ya0 x ev rec ->P y /\Ya0 y ev rec).
{ intros x y SF((items & I & Qx) & St);split;[exists items;split;[exact(YcK x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After SF I)|refine(Keep items x y(or_introl SF)_ Qx);intros;rewrite(f_equal(@memory 64 _)SF:memory y=memory x);reflexivity]|].
exact(YhF x y ev rec(f_equal(@Yx _)SF)St). }
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yaf r ->P z /\Ya0 z ev rec).
2:{ destruct(YaQ YI Yz a)as(k & W).
destruct(YgY a out _ k(proj1 M)Fetch Call W)as(z & j & J & Result).
assert(Good:exists r,evaluate(dispatcher,en_d)=(r,z) /\Yaf r).
{ destruct Result as[(rv & Run & _)|(exn & h & Run & _)];[eexists;exact(conj Run Logic.I)|eexists;exact(conj Run eq_refl)]. }
destruct Good as(r & Run & Ok).
destruct(Transfer z r Run Ok)as((items & Live & Qz) & Stack).
assert(Post:Ybs out bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Q items out /\Ya0 out ev rec).
{ refine(Yc7r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After(Q items) (Keep items)a out _ ev rec Fetch M Fe Low Gap _ Call).
intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as <- <-;auto. }
exact(conj(ex_intro _ items(conj(proj1 Post)(proj1(proj2 Post))))(proj2(proj2 Post))). }
intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main start en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main start en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
Qed.
End Qcad.

Module Qciu.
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
Import QdV QaB Qbzv Qcp Qas QT QU QRr Qg6 QQ Qsk Qn5 QKg Q0P Qab Qip QJ Qac QaG QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yak x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Q:=(@Yaov F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Move:=(@YaQw F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Join:=(@YbwF F bs pl rows n bo arr tx log builder msg fence first).

Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.

Lemma YklU(s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->YeJ s bs key ->Ya s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YoL _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(YhW s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(Y5F mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(Yanh mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(YeUT bs pl rows n bo arr tx log builder msg fence first mark marked value Tm Tz Mm Write)as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness(proj1 B)Read)as End.
exact(Join s mark t Start(Join mark marked t W(Join marked before t B(Join before done_ t End(Move done_ t(proj1 End)Exit))))).
Qed.

Lemma YgJm(s t:state 64 F)key ret:
reached root start(Yh guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=Ymp(Yh guestFn_get_account_optional)).
destruct(YaB(YdR 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(Ycw0 bs pl rows n bo arr tx log builder msg fence first true s u key Tables Phase Ms Addr Mark)as(A & PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(YX0 s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YCw s u key Addr Mark)as Au.
destruct(Yxt _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(Ycw0 bs pl rows n bo arr tx log builder msg fence first false mark marked key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(C & _).
pose proof(YX0 mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(YhW u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(YklU marked last key value AtBlock(proj1 C)BlockZ
(YCw mark marked key AddrM MarkM)Read)as D.
exact(Join u mark t B(Join mark marked t C(Join marked last t D(Move last t(proj1 D)Exit)))).
Qed.
End Account.
End Qciu.

Module Q9F.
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
Import QaA Qa6Q QT QU QaOF QzN QqH Qan Qaj QMX QQ QbZ Qsk Qn5 QTy Qab Qai Qaf QJ QaS Qcm Qaa QKX QaG QaR QKO QN Qaq QG Qvr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Lemma Ybvc {F}(s t:state 64 F)low ret:
code s=Yi ->YaG low(globals s) ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
YaG low(globals t).
Proof.
intros C Init Run;refine(Yhk _ s t low ret C _ _ _ Init Run);vm_compute;reflexivity.
Qed.

Theorem YjSx input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YtL s bs pl rows n bo arr tx log builder msg fence first L ->
Yak t bs pl rows n bo arr tx log builder msg fence first /\
YtL t bs pl rows n bo arr tx log builder msg fence first L /\
frozen(YFn(YR bs pl rows n bo arr tx log builder fence first)L)bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Ext.
pose proof(YN _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(Yasj s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YFn(YR bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W: YFA(Yh guestFn_get_account_optional)s
(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first /\YZ u bs tx msg fence first O /\frozen O bs s u)).
{ intros en last v AtW(Rm & Ro & Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(Y0k en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yaa4 en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
destruct(tri_optional_account_tables(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)
as(Post & Own & Keep).
split;[exact Post|split;[|exact Keep]].
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & _ & Lim & _).
destruct(Ybvc s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)
as(stop & Ptr & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(YaKg s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B _ Own).
intros r b len a I Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(YaA2 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold YA in Cell;lia.
Qed.
End Q9F.

Module Qbdq.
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
Import Qciu Q9F Qbzv QaV2 QT Qa2 QU QaOF Qqa Qan Qp7 Qaj QaD QMX Qj8 QQ QbZ Qsk Qn5 Qab Qai QhJ Qaf QJ Qaa QaG QKO QN Qaq QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YjSF input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yaov bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YgJm bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account_optional)s Ms _
s t key ret(reached_root _ _)RM Kp Kb Ka Run).
intros x y rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(YcwZ bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(YTK input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
Qed.

Lemma Yguw {F}(s t:state 64 F)r:
panSem.code s=Yi ->evaluate(Yh guestFn_get_account_optional,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbD _ _(@Yms F key) (Yh guestFn_get_account_optional)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.

Theorem YjSG input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
forall key,account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Yo s hp ->YagJ s t tx hp ->
Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H Mutable.
pose proof(YN _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
destruct(YjSx input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L
D Visit U P Run Time Sponge key Kp Kb Ka RM Ext)as((stop & old' & fresh' & warm' & New) & Et & Keep).
destruct RM as(h & old & fresh & warm & Lay).
pose proof(Yc7 s hp h H(proj1 Lay))as Eq;subst h.
pose proof Lay as(_ & _ & Lim & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof New as(Pt & _ & _ & _ & _ & _ & _ & _ & Bs' & Ts' & _).
destruct(Ybvc s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)
as(next & Ptr & Grow & _).
pose proof(Yc7 t stop next Pt Ptr)as Eq;subst next.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(YakP s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay New Grow After Dom B _ _ _ Et Mutable _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(Yguw s t _ Code Run);cbn;auto.
- intros a Cell;apply Keep;split;[unfold YA in Cell;lia|].
exists tx,72;split;[left;left;right;split;reflexivity|exact Cell].
- intros a Cell;apply Keep;split;[unfold YA in Cell;lia|].
exists log,YH;split;[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros r I b len a Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(YaA2 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold YA in Cell;lia.
Qed.
Theorem YaIP input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
forall key,account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
destruct(YjSF input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM)as(_ & _ & _ & _ & Keep).
destruct RM as(hp & _ & _ & _ & H & _).
exact(YjSG input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp
D Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H(Keep hp H)).
Qed.
End Qbdq.

Module QbJ1.
Import QaMV.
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
Import Q9R Qbpl QaAn Qtj Qcp QxM QbM Qew Qas QY Qah Qan QZ Qnq QdL QQ QtA QlT Qcs Qab Qai QJ QKO QN QB8 QG QCo Qad Qeu Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Example witness_builder_keys:
keeps_key(Yae true)YgW after_block_read=true /\
keeps_key(Yae false)YgW after_block_read=true /\
keeps_key(strlit "bal_accounts")YgW after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YbCM {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(Yae flag)=FLOOKUP(globals s)(Yae flag)) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,(w2n pl<=w2n a \/YaGP head bs pl bo a) ->w2n a+8<=w2n hp ->memory t a=memory s a) ->G t.
Proof.
intros G M Before PL B L O BA Low Ptr Pt Al Span BG TG Ac Names Dom By Preserve.
assert(Keep:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a Start;exact(Preserve a(or_introl Start))).
pose proof Before as(Pair & (Warm & Fields) & Early).
destruct(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head s Before)
as(h & old & fresh & warm & Lay).
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
split.
- refine(YbUk s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
M Pair Lay Pt Al Span BG TG Ac Names Dom By Low ltac:(lia)L _ _).
+ intros;apply Keep;lia.
+ intros a Cell;apply Keep.
* pose proof(YHe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm Lay a Cell);lia.
* exact(Ysq s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm Lay a Cell).
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+ split.
* apply(YqU s t msg ltac:(lia));[intros a[Start Limit];apply Keep;lia|exact Warm].
* apply(Yhg s t tx Fields);intros spec I;pose proof(YBv spec I).
unfold Yj;apply Keep;rewrite Yq by lia;lia.
+ intros a E;rewrite <-(Early a E);apply Preserve;[right;exact E|].
exact(YcOX head s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1 Pair)Ptr a E).
Qed.

Theorem YcIw input ctxt s0 k lower head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->reached QG.entry_call start after_block_read s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n pl ->FLOOKUP(globals head)YaD=Some(ValWord nib) ->
evaluate(after_block_read,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G M Site U P State PL B L O BA Low Sponge Nib Bound HeadNib Run Time.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj1 State))as(hp & os & fs & ws & H & A & Hi & BT & TF & FM & MF & FH & _).
destruct(YwJ input ctxt s0 k s t lower pl hp nib ret D Site U P Time H A ltac:(lia)Sponge Nib Bound Run)
as(top & Pt & Al & Span & BG & TG & Dom & By & Keep).
destruct witness_builder_keys as(KT & KF & KA).
refine(YbCM head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top
Ms State PL B L O BA Low H Pt Al Span BG TG _ _ Dom By _).
- exact(Yao _ _(proj1 accounts_key_preserved)(after_block_read,s)(proj1 Ms)KA _ _ Run).
- intros[].
+ exact(Yao _ _(proj1 system_keeps_builder_globals)(after_block_read,s)(proj1 Ms)KT _ _ Run).
+ exact(Yao _ _(proj1 system_account_index_name)(after_block_read,s)(proj1 Ms)KF _ _ Run).
- intros a[Lo|[E|(_ & Below & Frontier & _ & Gap)]]End.
+ exact(Keep a Lo End).
+ apply Keep;[|exact End];pose proof(w2n_lt arr);destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+ destruct(YwJ input ctxt s0 k s t lower a hp nib ret D Site U P Time H A ltac:(lia)
Frontier Nib(Gap nib HeadNib)Run)as(_ & _ & _ & _ & _ & _ & _ & _ & Same).
exact(Same a(N.le_refl _)End).
Qed.
End QbJ1.

Module QbS3.
Import Qcs Qdj.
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
Import QaAn Qbdq Qtj QbJ1 Qcp Qas QT QU Qan Qp7 QaD Qlj QMX QQ QbZ Qsk Qn5 Qab Qai QJ Qaa QN QG QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YbnT input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kbuf address lo items key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t /\R t.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Run Time.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
split.
2:{ exact(YaIP input ctxt s0 k s t ret lower bs pl rows n bo arr tx prior log kbuf address(BuilderKeyBuffer buf)msg fence first lo items
D Root U P Run Time ltac:(lia)B L key Phase Block Addr Rows). }
refine(YfAD bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head
(Yh guestFn_get_account_optional)s Ms _ s t key ret(reached_root _ _)Tables Phase Block Addr Run).
intros x y rv AtW Gx Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Root AtW)as Hit.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Hit)as(bs' & nib & BG & Nib & _).
pose proof(YjS input ctxt s0 k sys after_block_read x D Sys
(Qaa.Yn _ _ _ _ _ _ Path AtW))as Eq.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Cut.
exact(YcIw input ctxt s0 k lower head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib rv
D Map Hit U P Gx PL B ltac:(lia)O BA Low Sponge Nib(Order nib(eq_trans(eq_sym Eq)Nib)) (eq_trans OriginHead(eq_trans(eq_sym Eq)Nib))Read ltac:(lia)).
Qed.
End QbS3.

Module QbXX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbP QaRR QT Qa2 QU QTI Qap Qap0 QFC QdK QQ Qn5 Qab Qai QhJ Qcf QJ QNg QaG QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import list.
Import ListNotations.

Import SourceSemantics.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Local Example query_keys:
List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") ||
call_global_check k(enabled(YEu k))query)frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Local Example query_scratch:arena_check YbGu query=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YcZN input ctxt s0 k en result target rv lower bs pl rows n bo arr tx log builder msg fence first ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start query en ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true en tx target ->
Ya en(strlit "addr")target ->YG ev ->Ya0 en ev rec ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(query,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->
Ya0 result ev rec.
Proof.
intros D start Map At R Phase Key Fr Live U P Run Time.
pose proof(path_mapped _ _ _ _ Map At)as M.
pose proof Live as(_ & _ & _ & base & h & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Ptr & _ & _ & _ & Bound).
refine(Yalv en result ev rec(w2n ev)Fr(N.le_refl _)_ _ Live).
- intros k0 In;pose proof(proj1(List.forallb_forall _ _)query_keys k0 In)as G.
apply orb_true_iff in G as[G|G].
+ apply bool_decide_spec in G;subst k0;rewrite Ptr.
pose proof(YoB Yp4(@YtB(Yll sp)_) (@YCI(Yll sp)(YSw sp)_)Ya35 Yaq9(@YaVj HostMemory.HostMemory sp))as Env.
exact(Yp8 _(YSw sp)_ Env _ query_scratch en result _ M Ptr Run Logic.I).
+ exact(YbD k0 _(@Yms _ k0)_ G en result _(proj1 M)Run).
- intros a A;exact(YaXu input ctxt s0 k en result target rv a sp lower bs pl rows n bo arr tx log builder msg fence first
D At R Phase Key Ptr ltac:(lia) (N.le_trans _ _ _(proj1 Fr)A)U P Run Time).
Qed.
End QbXX.

Module QcY9.
Import Qcs Qdj.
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
Import QbS3 Qtj Qpa QCE Qas QT QU Qan Qp7 QaD QQ QbZ Qsk Qn5 Q0P Qab Qai QJ Qac Qaa QN QG QaDn QaSr QdZ.
Import QaSB QbXX QaAn Qcf Qap.
Import QaC7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation body:=(Yh guestFn_set_storage).

Theorem Yg9x input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
account_key_phase true s tx target ->YeJ s bs target ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin,(YDZ s ->YDZ en) /\(forall ev rec,YG ev ->Ya0 s ev rec ->Ya0 en ev rec) /\
mapped en /\G en /\R en /\Ya en(strlit "addr")target /\
Ya en(strlit "key")kb /\Ya en(strlit "outer")address /\
evaluate(Yawd,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(Y9k s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcK x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YbnT input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead
(account_key_phase_frame true s account tx target Entry Phase)
(YhW s account bs target Entry Block)Arg Read ltac:(lia))as(Ga & Ra).
exists en,fin;split;[exact Width|split].
{ intros ev rec Fr Live.
apply(YpM after en ev rec Frame).
exact(YcZN input ctxt s0 k account after target v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec
D Map(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))
(account_key_phase_frame true s account tx target Entry Phase)Arg Fr
(YpM s account ev rec Entry Live)U P Read ltac:(lia)). }
refine(conj _(conj(MoveG after en Frame Ga)(conj(MoveR after en Frame Ra)
(conj Ad(conj K(conj _(conj Tail Exit))))))).
- pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))].
- destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot).
Qed.
End QcY9.

Module Qciv.
Import SourceSemantics.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA Qtj QaLN Qbzj Qbb Qas QY QT QU Qau QbN8 QaOF QNA Qan Qp7 QZ Qaj Q4c Qg6 QaD QaI QQ Qcs Qsk Qa9 Qab Qai Qbn QXN QJ QbW Qcm Qk2 Qaa Qaf3 QaG QN Qaq Qar QG QaRN Qamo QaO Qad Qbm QeE Qcd Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Lemma YdJq {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YcB s bs ->
(w2n key+20<=w2n bs \/ (w2n Yy<=w2n key /\ w2n key+20<=dimword 64)) ->
YeJ s bs key.
Proof.
intros RM Index[Low|High];[right|left;exact(conj Index High)].
destruct RM as(hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct Index as(hb & b & Hb & Sb & Rb & Wb).
unfold Yo in Hb;rewrite H in Hb;injection Hb as <-.
assert(O:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybp;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaP s base)specs items ->List.In spec specs ->
Yaj s base(record_offset spec)(Yv q) ->YaM s hp q ->Yas q=20 ->Y5y hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybg s base specs items spec Re In)as(pr & actual & po & Eq & Sa0 & _).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
assert(Same:q=actual)by(apply(Ya6 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaC])old YaC b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
Lemma Ygwa {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YeJ s bs key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YcB t bs.
Proof.
intros RM[(Index & High & Fit)|Low]M Addr Run.
- exact(proj2(Y5F s t bs pl rows n bo arr tx log builder msg fence first key ret RM Index High Fit M Addr Run)).
- exact(proj2(YcSO s t bs pl rows n bo arr tx log builder msg fence first key ret RM Low M Addr Run)).
Qed.
Theorem YlnP input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=YaEx s bs pl rows n bo arr tx log builder msg fence first L in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
YDG s X ->evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YcB s bs ->YcB t bs.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time Index.
pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
destruct RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Limit & BT & TF & FM & MF & FH & _ & _ & Block & _ & _ & Group & _).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(Yad _ _ _ Decl)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yhk Yck s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct Index as(hb & b & Hb & Sb & Rb & Wb).
unfold Yo in Hb;rewrite H in Hb;injection Hb as <-.
destruct(Ybg s bs(block_rows++[YaC])old YaC Block
ltac:(apply in_or_app;right;left;reflexivity))as(pr & actual & po & Eq & Sa & _).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Same:b=actual)by(apply(Ya6 s hp hp b actual(proj1 Rb)(proj1(proj1 Group actual I)));clear -Sb Sa;change(Yaj s bs 72(Yv actual))in Sa;pose proof(proj2 Sb);pose proof(proj2 Sa);congruence).
subst actual.
assert(Live:YdZF s bs pl rows n bo arr tx log builder msg fence first L b).
{ exists hp,old,fresh,warm;split;[exact Lay|split;[exact Ext|apply in_or_app;now right]]. }
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(Keep:forall base len a,X base len ->YA base len a ->
88<=w2n base ->24<=len ->w2n base+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros base len a Part C B Sz Max Lw.
apply(YatZ input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists base,len;auto|exact Cache|exact Run|exact Time]. }
assert(Row:forall base len a,YV b base len ->YA base len a ->memory t a=memory s a).
{ intros base len a Sg C.
assert(Fp:Yazn s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ right;right;right;right;exists b,base,len;split;[left;exists hp,old,fresh,warm,L;split;[exact Lay|split;[exact Ext|apply in_or_app;now right]]|auto]. }
pose proof(Yb9y s bs pl rows n bo arr tx log builder msg fence first kbuf a
(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay))))ltac:(lia)Fp)as B.
destruct(Ycrx s bs pl rows n bo arr tx log builder msg fence first kbuf hp b base len H
ltac:(destruct Live as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data)Sg)as(Lb & Sz & Hi).
apply(Keep base len a);[left;right;right;right;right;exists b;auto|exact C|exact Lb|exact Sz|exact Hi|lia]. }
exists top,b;split;[exact P|split].
- unfold Yaj,Yj;rewrite D.
pose proof(w2n_lt hp);rewrite(Keep bs 80(bs+n2w 72)%w);[exact Sb|left;left;auto|unfold YA;rewrite Yq by lia;lia|lia|lia|lia|rewrite Yq by lia;lia].
- split;[|exact Wb];split;[|exact(proj2(Yed s t hp b Rb D Byte Row))].
destruct(proj1 Rb)as(B & Width & Wide & Rep).
split;[exact B|split;[exact Width|split;[exact Wide|]]].
exact(Ylh s t hp top _ _ _(table_lanes b)_ Rep(proj1 Span)Width eq_refl D Byte Row).
Qed.
End Qciv.

Module Qatz.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qbe QNy QaKb Ql7 QT Qtr QxC QeP QjK Qao Qac Qi8 QN Qa3.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Definition prefix_call f:=List.existsb(fun n=>bool_decide(f=n))
(List.map strlit["stack_pop";"u256_to_be32";"is_warm_storage_key";"charge_gas"]) || arithmetic_reader 8 f.
Definition Yd4v(p:prog 64):=match p with
|Seq(If _(Call _ f _)Skip)_=>bool_decide(f=strlit "warm_storage_key")
|_=>false end.
Definition Yhn2:=Eval vm_compute in match first_mark_before_call Yd4v(strlit "warm_storage_key")
opcode with Some p=>p|None=>Skip end.
Local Example warm_checked:contextual_prefix_check(fun _=>false)Yd4v prefix_call opcode=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ya0o {F}(h x:state 64 F)(P:state 64 F->Prop)site args:
code h=Yi ->P(Yl h) ->
YlA opcode h P prefix_call ->
lreach opcode h site x ->YJ site(strlit "warm_storage_key")args ->
P(Yl x).
Proof.
intros C Init Calls At Here.
destruct(YBI Yd4v(strlit "warm_storage_key")opcode
Yhn2 h x site args eq_refl At Here)as(mid & Prefix & Rest).
pose proof(Yaj4 _ h P(fun _=>false)Yd4v prefix_call _ _ _ _ C
ltac:(intros p Bad;discriminate)Calls Prefix warm_checked(lr0 _ _)Init)as Ready.
unfold Yhn2 in Rest.
apply Yew in Rest;destruct Rest as[[-> _]|[Branch|(z & _ & Later)]].
- contradiction.
- apply YFo in Branch;destruct Branch as[[-> _]|(w & _ & B)];[contradiction|].
destruct(negb _)in B.
+ destruct(call_leaf _ _ _ _ _ B)as(_ & ->);exact Ready.
+ exfalso;refine(YnX _ _ _ _ _ _ _ B Here);vm_compute;reflexivity.
- exfalso;refine(YnX _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.

Definition Y3Z f:=prefix_call f || bool_decide(f=strlit "warm_storage_key").
Definition Yb46:=YuD(strlit "original").
Definition Yof:=Eval vm_compute in match first_mark_before_call Yb46(strlit "get_storage_original")
opcode with Some p=>p|None=>Skip end.
Local Example original_checked:contextual_prefix_check(fun _=>false)Yb46 Y3Z opcode=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yblf {F}(h x:state 64 F)(P:state 64 F->Prop)site args:
code h=Yi ->P(Yl h) ->
YlA(Yh guestFn_op_sstore)h P Y3Z ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage_original")args ->
P(Yl x) /\site=Yof.
Proof.
intros C Init Calls At Here.
destruct(YBI Yb46(strlit "get_storage_original") (Yh guestFn_op_sstore)
Yof h x site args eq_refl At Here)as(mid & Prefix & Rest).
pose proof(Yaj4 _ h P(fun _=>false)Yb46 Y3Z _ _ _ _ C
ltac:(intros p Bad;discriminate)Calls Prefix original_checked(lr0 _ _)Init)as Ready.
unfold Yof in Rest.
apply Yhi in Rest;destruct Rest as[[-> ->]|(b & ls & rt & v & u & _ & _ & _ & _ & Later)].
- split;[exact Ready|reflexivity].
- exfalso;refine(YnX _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
End Qatz.

Module QaBW.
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
Import Qatz QT QU Qtr QxC QjK Qao QJ QN Qa3.
Import QxD.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Definition Y94:=match Yof with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition read_args:list(exp 64):=[Var Local(strlit "target");Var Local(strlit "key")].

Lemma YLI {F}(h x:state 64 F)site args:
lreach opcode h site x ->YJ site(strlit "get_storage")args ->
site=Y94 /\
exists prior p ls rt v z,lreach opcode h Yof prior /\
YJ Yof(strlit "get_storage_original")read_args /\
QJ.entry_call prior(strlit "get_storage_original")read_args p ls rt /\
evaluate(p,set_locals ls(dec_clock prior))=(Some(panSem.Return v),z) /\
x=set_var(strlit "original")v(set_locals(locals prior)z).
Proof.
intros At Here.
destruct(YBI Yb46(strlit "get_storage")opcode
Yof h x site args eq_refl At Here)as(mid & Prefix & Rest).
unfold Yof in Rest.
apply Yhi in Rest;destruct Rest as[[-> _]|(b & ls & rt & v & u & En & Call & _ & _ & Later)].
{ destruct Here as[Bad _];discriminate. }
apply Yhi in Later;destruct Later as[[-> ->]|(p & l & r & w & z & _ & _ & _ & _ & Next)].
- split;[reflexivity|exists mid,b,ls,rt,v,u].
split;[exact(YEt _ _ _ _ _ Prefix)|].
split;[split;reflexivity|exact(conj En(conj Call eq_refl))].
- exfalso;refine(YnX _ _ _ _ _ _ _ Next Here);vm_compute;reflexivity.
Qed.

Lemma YaAz {F}(x:state 64 F)target args p ls rt:
code x=Yi ->Ya x(strlit "target")target ->
YJ Y94(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
p=(Yh guestFn_get_storage) /\Ya(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C T[_ <-] (vs & A & L & _).
change(OPT_MMAP(eval x)[Var Local(strlit "target");Var Local(strlit "key")]=Some vs)in A.
unfold Ya in T;cbn[OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]eqn:K;rewrite ?K in A;try discriminate A.
injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],((Yh guestFn_get_storage),Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
split;[reflexivity|unfold Ya;cbn[set_locals locals ZIP map fst];lk;reflexivity].
Qed.
End QaBW.

Module Qctj.
Import Qar Qcs Qdj.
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
Import QJf QjB Qa24 Qtj Qpa QCE Qbt4 Q8u QaWS QaLN Qas QT QU Qan Qp7 QaD Qlj QQ Qa6 Qsk Q0P Qab Qai QXN QfO QJ Qcn Qac Qaa QN QG Qaz QaUy Qby QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YjWu {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YeJ c bs addr ->
(forall before last,reached original c Yck before ->Ya before(strlit "addr")addr ->
YbB before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Yck,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->G last /\R last) ->
G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->G t /\R t.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yl y=Yl x ->G x /\R x ->G y /\R y).
{ intros x y Eq(Gx & Rx);split.
- exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcK x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YYe original c c t addr v(reached_root _ _) (proj1 M)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(Move c t Frame(conj Gc Rc)).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(YbzD head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark)After(YhW c mark bs addr Entry Key)Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(Move done_ t Exit).
pose proof(YaMy mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value
(YcD c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(YhW c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcD marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read).
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Yck,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YDd _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem Ydja input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YeJ c bs addr ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items item ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
Yat(YH5 pl)item ->
G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->G t /\R t.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep HeadNib InputGap Gc Rc Run Time.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
refine(YjWu head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(YjS input ctxt s0 k sys Yck before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(YdZ2 input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib) (eq_trans HeadNib Nib)_ _ Read End).
- destruct KeyOrd;lia.
- apply(YFb input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready InputGap).
rewrite Read;exact End.
- apply(YFb input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(Y9i before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qctj.

Module QaBX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qbe Qatz Qaqw QT Qt5 Qy3 Qak QxD Qij QQ Qbc QhY Qao QJ QN QaX Qa3 QeN Qaz Qby.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.


Import ListNotations.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Local Lemma YhCv {F}(s:state 64 F)b ls rt v z ev args:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
QJ.entry_call s(strlit "stack_pop")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
globals z=globals s /\memaddrs z=memaddrs s /\be z=be s /\code z=code s /\forall a,a<>(ev+n2w 16)%w ->memory z a=memory s a.
Proof.
intros C Ev En Run.
pose proof(Qij.lookup_body s _ _ _ _ _ _ _ _ C En YaX9)as ->.
pose proof Run as Run';cbn[Yh guestFn_stack_pop body]in Run'.
destruct(returned_decl _ _ _ _ _ _ _ Run')as(sv & _ & Read & _ & _).
destruct(ld1 _ _ sv Read)as(ad & _ & ->).
destruct(YDF(set_locals ls(dec_clock s))z ev(match memory s ad with Word w=>w end)v Ev ltac:(change(eval(set_locals ls(dec_clock s))(Ya7(strlit "ev")16)=Some(Val(memory s ad)))in Read;rewrite Read;destruct(memory s ad);reflexivity)Run)as(Gz & _ & Mz).
destruct(evaluate_invariants _ _ _ _ Run)as(Dz & _ & Bz & _).
repeat split;try assumption;try exact(evaluate_code_invariant _ _ _ _ Run).
Qed.

Definition YbQE(ev a:word 64):=
a=(ev+n2w 16)%w \/a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w.

Theorem YIG {F}(h x z:state 64 F)ev kb bs site f args body ls rt v:
mapped h ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(YE bs)+52<=dimword 64 ->
lreach opcode h site x ->YJ site f args ->prefix_call f=true ->
QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->
globals z=globals x /\
((forall a,~YbQE ev a -> memory z a=memory x a) \/
YdA x z(w2n kb)32 \/YdA x z(w2n(YE bs))52).
Proof.
intros M Key Fit Room At Here Allow En Run Ex Sk.
pose proof(YcV _ _ _ _(proj1 M)At)as C.
unfold prefix_call in Allow;apply orb_true_iff in Allow as[Names|Read].
2:{ destruct En as(vs & _ & Lk & _);rewrite C in Lk.
pose proof(YbP 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z _ C Run)as Eq.
split;[exact(f_equal snd Eq)|left;intros a _;rewrite(f_equal fst Eq:memory z=memory x);reflexivity]. }
apply existsb_exists in Names as(q & I & E);apply bool_decide_spec in E;subst q.
cbn[List.map List.In]in I;destruct I as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YhCv x body ls rt v z ev args C Ex En Run)as(G & _ & _ & _ & W).
split;[exact G|left;intros a N;apply W;intro Eq;apply N;now left].
- destruct(Ywn guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Key Fit At Here En Run Logic.I)as(G & W).
split;[exact G|right;now left].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YJT)as ->.
destruct(YKH(set_locals ls(dec_clock x))z v(YE bs)C Sk Room Run)as(G & _ & _ & _ & W & _).
split;[exact G|right;right;exact W].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Qy3.charge_lookup)as ->.
destruct(YI8(set_locals ls(dec_clock x))z ev v Ex Run)as(G & W).
split;[exact G|left;intros a N;apply W;intro Eq;apply N;right;auto].
Qed.
End QaBX.

Module QaCn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaAD QaA7 QaBX QZ Qap QD8 QdN Qa6 Qbc QaG QN Qaz Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.


Import ListNotations.

Lemma Yuj ev a:
YG ev ->YbQE ev a -> w2n Yy<=w2n a.
Proof.
intros(Start & Top & _) [->|[->| ->]];change scratchStart with(w2n Yy)in Start;
change scratchEnd with 2965299200 in Top;
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YcB9 {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev(kb:word 64)a b:
YG ev ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yah bs tx ->
YcZ x bs pl rows n bo arr tx log builder msg fence first ev a b ->
Yak z bs pl rows n bo arr tx log builder msg fence first ->
memaddrs z=memaddrs x ->be z=be x ->
((forall addr,~YbQE ev addr ->memory z addr=memory x addr) \/
YdA x z(w2n kb)32 \/YdA x z(w2n(YE bs))52) ->
exists c d,YcZ z bs pl rows n bo arr tx log builder msg fence first ev c d.
Proof.
intros Fr Lo Hi Order Links Rz D B Effect.
pose proof Links as(Rx & (hp & Car) & L).
destruct Effect as[Stack|[Key|Sk]].
- pose proof(YXX x bs pl rows n bo arr tx log builder msg fence first ev kb a b Links Lo Hi)as Q.
assert(Safe:forall p,QaAD.link_cell msg ev p ->~YbQE ev p).
{ intros p Link Bad.
pose proof(QaAD.link_bounds x bs pl rows n bo arr tx log builder msg fence first ev kb Rx Fr Lo Hi p Link)as(_ & Bound).
destruct Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
destruct Bad as[->|[->| ->]];rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(QaAD.cold_step bs msg ev kb Lo Hi x z(YbQE ev)Q D B Stack Safe(fun p H=>or_introl(Yuj ev p Fr H)))as(fl & a' & b' & New & _).
exists a',b';split;[exact Rz|split;[now exists fl|]].
exact(QaAD.links_keep msg ev x z L(fun p Link=>Stack p(Safe p Link))).
- pose proof(YXX x bs pl rows n bo arr tx log builder msg fence first ev kb a b Links Lo Hi)as Q.
set(W:=fun p:word 64=>~(w2n p+8<=w2n kb \/w2n kb+32<=w2n p)).
assert(Safe:forall p,QaAD.link_cell msg ev p ->~W p).
{ intros p Link Bad;apply Bad;right.
pose proof(QaAD.link_bounds x bs pl rows n bo arr tx log builder msg fence first ev kb Rx Fr Lo Hi p Link).
destruct Order;lia. }
destruct(QaAD.cold_step bs msg ev kb Lo Hi x z W Q D B(fun p N=>Key p(NNPP _ N))Safe(fun p H=>or_intror H))as(fl & c & d & New & _).
exists c,d;split;[exact Rz|split;[now exists fl|]].
exact(QaAD.links_keep msg ev x z L(fun p Link=>Key p(NNPP _(Safe p Link)))).
- destruct(YaaA x z bs pl rows n bo arr tx log builder msg fence first ev hp a b Rx Car L Fr Order D B Sk)as(New & Lz).
exists a,b;split;[exact Rz|split;[now exists hp|exact Lz]].
Qed.
End QaCn.

Module Qbic.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA Qbb QY QT QU QZ QaI QQ Qa9 QeR QbW Qmy Qbf QaG QN Qaq Qar Ql2 QaO Qbm QaT.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Theorem Yfbk {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YbS s bs tx ->(Yj s tx 24=Word tab \/Yj s msg 160=Word tab) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbS t bs tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
assert(Member:exists r,List.In r((old++fresh)++warm) /\Yv r=tab /\Yas r=52).
{ destruct Field as[Field|Field].
- set(spec:=Build_record_table 24 52 56 32).
assert(Mem:List.In spec tx_rows)by(right;right;left;reflexivity).
destruct(Ybg s tx tx_rows fresh spec Tx Mem)as(pre & r & post & Ef & ((_ & Cell) & Size & _)).
exists r;split;[apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt|].
change(Yj s tx 24=Word(Yv r))in Cell;split;[congruence|exact Size].
- set(spec:=Build_record_table 160 52 56 4).
assert(Mem:List.In spec message_access_rows)by(right;left;reflexivity).
destruct(Ybg s msg message_access_rows warm spec Warm Mem)as(pre & r & post & Ef & ((_ & Cell) & Size & _)).
exists r;split;[apply in_or_app;right;rewrite Ef;apply in_elt|].
change(Yj s msg 160=Word(Yv r))in Cell;split;[congruence|exact Size]. }
destruct Member as(r & Ir & <- & Size).
destruct(proj1 Group r Ir)as(Ready & Away).
destruct(Yoy s t hp ret M H Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(YjU s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YR bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yj t base off=Yj s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L & Le & End);unfold Yj.
apply(W base len _ L Le End(proj1(YeZ _ _)Away base len Own));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
apply(YaDr s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Hp(proj1 Span)Dom Byte).
- apply(Record tx 72);[left;right;auto|lia].
- apply(Record bs 80);[left;left;left;auto|lia].
- intros base off q Which Slot Row _ b len a Seg C.
assert(Find:forall rw rs items base, (forall i,List.In i items ->List.In i((old++fresh)++warm)) ->List.Forall2(YaP s base)rs items ->List.In rw rs ->
Yaj s base(record_offset rw)(Yv q) ->List.In q((old++fresh)++warm) /\Yas q=record_key_size rw).
{ intros rw rs items owner Side Bind Member QS.
destruct(Ybg s owner rs items rw Bind Member)as(p & actual & z & Eq & ((_ & Sc) & Wi & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya6 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual I)));pose proof(proj2 QS);congruence).
subst actual;auto. }
assert(Q:List.In q((old++fresh)++warm) /\Yas q=20).
{ destruct Which as[(-> & ->)|(-> & ->)].
- apply(Find YaC _ old bs ltac:(intros;apply in_or_app;left;apply in_or_app;auto)Block);[apply in_or_app;right;left;reflexivity|exact Slot].
- apply(Find(Build_record_table 8 20 24 32)_ fresh tx ltac:(intros;apply in_or_app;left;apply in_or_app;auto)Tx);[left;reflexivity|exact Slot]. }
destruct Q as(Iq & Width).
assert(Ne:Yv r<>Yv q)by(intro Eq;pose proof(Ya6 s hp hp r q Ready(proj1 Row)Eq)as ->;change(Yas q=52)in Size;lia).
pose proof Row as((Base & Wi & Str & Rep) & _);destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(L & N & End).
exact(W b len a L N End(proj1(YeZ _ _)(proj2 Group r q Ir Iq Ne)b len Seg)C).
Qed.
End Qbic.

Module QbwB.
Import QxD.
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
Import QdV Qbic QgW Qcj QY QT QzQ QU QsA Qdl FirstDirectRows Qt5 QAK Qap QD8 QQ Qa6 Qgr Qat QaC QaO4 QeR QfY Qac QbA QaG QN Qar Qaz Qby QDy QaO Qbm QaT Qav.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

 
Lemma Yhog {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:
mapped c ->YG ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
YeH c fl ev a b ->Ybf c ev msg ->Yah bs tx ->
Yak c bs pl rows n bo arr tx log builder msg fence first ->
YbS c bs tx ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
YbS t bs tx.
Proof.
intros M Fr Ev Sk Car Links Order Rx Idx Run.
pose proof(proj1 M)as C.
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YDB in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YD8 c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjn c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YaaA c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yh5 c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(YbI _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(Yav3 x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Car1 as(_ & Pb1 & _).
assert(Tb:Yv b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yv b)).
{ unfold Yj in *;cbn[owner_record record_offset];rewrite Tb;exact(YabN x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yak e bs pl rows n bo arr tx log builder msg fence first)
by exact(Yhy z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Final:Yl(YcP c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
apply(YdD u2 _ bs tx Final).
refine(Yfbk e u2 bs pl rows n bo arr tx log builder msg fence first tab _ _ v2 Re _ _ Me T K V Run2).
- apply(YdD z1 e bs tx eq_refl).
exact(Yc3X c1 z1 bs pl rows n bo arr tx log builder msg fence first Rc1
(YdD c c1 bs tx eq_refl Idx)(proj1 Order)(proj2 Order)G1 D1 B1 U1).
- right;rewrite <-Tb;exact Field.
Qed.

Lemma Yfe9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YbS s bs tx ->mapped s ->Ya s(strlit "k")key ->
evaluate(YdR 24 "k",s)=(None,t) ->YbS t bs tx.
Proof.
intros G Idx M Key Run.
set(row:=Build_record_table 24 52 56 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t(record_offset row) "k" tx(Yv item)key(proj1 M)TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).

assert(SlotE:Yj en tx(record_offset row)=Word(Yv item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
apply(YdD fin t bs tx Exit).
exact(Yfbk en fin bs pl rows n bo arr tx log builder msg fence first _ _ _ rv
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)
(YdD s en bs tx Entry Idx)(or_introl SlotE)Me T K V Body).
Qed.
End QbwB.

Module Qa4k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QJf QjB Qtj Qpa Qbez Qatz QaBX QaCn QCE QbJU Qas QT Qa2 QsA Qt5 Qp7 Qap Qij QaD QeP QdN QQ Qa6 Qsk Q0P Qab Qao Qac Qag QN Qa3 Qaz Qby Qae.
Import Qbc QJ.
Import QeR QbwB QfY.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.


Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem YabD {F}(head h:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
G h ->R h ->YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(forall x site args,lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage_original")args ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\
G x /\R x /\YbB x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,YeJ h bs addr ->YeJ x bs addr) /\site=Yof) /\
(forall x site args body ls rt v z,lreach opcode h site x ->YJ site(strlit "warm_storage_key")args ->
QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->(G z /\R z) /\(YbS x bs tx ->YbS z bs tx) /\
(exists c d,YcZ x bs pl rows n bo arr tx log builder msg fence first ev c d)).
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(P:=fun u:state 64 F=>(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) /\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\G u /\R u /\
YbB u ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
forall addr,YeJ h bs addr ->YeJ u bs addr).
assert(Move:forall u z,Yl z=Yl u ->P u ->P z).
{ intros u z Eq(Sl & E & Gu & Ru & Cu & K).
split;[rewrite(f_equal(@memory 64 _)Eq:memory z=memory u);exact Sl|].
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z Eq Gu)|].
split;[exact(YcK u z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Ru)|].
split;[exact(YcD u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(YhW u z bs addr Eq(K addr A)). }
assert(Initial:P h)by(split;[intros;reflexivity|exact(conj Ev(conj Gh(conj Rh(conj Ch(fun addr A=>A)))))]).
set(Q:=fun u:state 64 F=>P u /\exists c d,YcZ u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(MoveQ:forall u z,Yl z=Yl u ->Q u ->Q z).
{ intros u z Eq(Prior & c & d & L).
split;[exact(Move u z Eq Prior)|exists c,d].
exact(Yoe u z bs pl rows n bo arr tx log builder msg fence first ev c d
(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L). }
assert(Qh:Q h)by(split;[exact Initial|now exists a,b]).
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(PrefixSlab:forall(u z:state 64 F),
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) ->
((forall ptr,~YbQE ev ptr ->memory z ptr=memory u ptr) \/
YdA u z(w2n kb)32 \/YdA u z(w2n(YE bs))52) ->
forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory z ptr=memory h ptr).
{ intros u z Prior[S|[W|W]]ptr L H;rewrite <-(Prior ptr L H).
- apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
assert(Calls:YlA opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(MoveQ(Yl u)u eq_refl Pre)as((Sl & E & Gu & Ru & Cu & K) & c & d & Lu).
destruct(YIG h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
Visit Call Allowed En Run E(All q u Visit))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Visit))as Mu.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(Yaeq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z
prior kbuf address lo items kb Mu Gu Ru KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B)
as(Gz & Rz & Kz & Cz).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia.
- apply(MoveQ z(Yl z)eq_refl).
split;[split;[exact(PrefixSlab u z Sl Eff)|]|];[exact(conj(eq_trans(f_equal(fun gs=>FLOOKUP gs(strlit "ev"))Gl)E)
(conj Gz(conj Rz(conj(Cz ws cache Cu)(fun addr A=>Kz addr(K addr A))))))|].
pose proof Rz as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
exact(YcB9 u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr K88 KB Order Lu Tables D B Eff). }
assert(Whole:YlA opcode h P Y3Z).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yl u)u eq_refl Pre)as(Sl & E & Gu & Ru & Cu & K).
unfold Y3Z in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- destruct(YIG h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
Visit Call Prefix En Run E(All q u Visit))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Visit))as Mu.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(Yaeq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z
prior kbuf address lo items kb Mu Gu Ru KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B)
as(Gz & Rz & Kz & Cz).
+ destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia.
+ apply(Move z(Yl z)eq_refl).
split;[exact(PrefixSlab u z Sl Eff)|].
split;[rewrite Gl;exact E|exact(conj Gz(conj Rz(conj(Cz ws cache Cu)(fun addr A=>Kz addr(K addr A))))) ].
- apply bool_decide_spec in Warm;subst f.
pose proof(Ya0o h u Q q argv(proj1 M)(MoveQ h(Yl h)eq_refl Qh)Calls Visit Call)as Ready.
destruct(MoveQ(Yl u)u eq_refl Ready)as(_ & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Visit))as Mu.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En Yv5)as ->.
set(en:=set_locals ls(dec_clock u))in *.
destruct(Ya95 head en z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v Mu Fr E(All q u Visit) (Yh5 u en fl ev c d eq_refl Car)L
Order PL Gap After O BA Low(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u en eq_refl Gu)
(YcK u en bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Run)
as(Wz & Gz & Rz & Kz & Cz).
apply(Move z(Yl z)eq_refl).
split;[intros ptr Lp Up;rewrite(Wz ptr ltac:(lia)Up);exact(Sl ptr Lp Up)|].
split;[exact(eq_trans(YbD(strlit "ev")_(Ybw _ 8)_ warm_ev en z _(proj1 Mu)Run)E)|].
split;[exact Gz|split;[exact Rz|split]].
+ exact(Cz ws cache kb(YcD u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)).
+ intros addr A;exact(Kz addr(YhW u en bs addr eq_refl(K addr A))). }
split.
2:{ intros u q argv bdy ls rt v z Visit Call En Run.
pose proof(Ya0o h u Q q argv(proj1 M)(MoveQ h(Yl h)eq_refl Qh)Calls Visit Call)as Ready.
pose proof(Whole q u(strlit "warm_storage_key")argv bdy ls rt Visit Call eq_refl En z v Run(proj1 Ready))as Post.
destruct(Move(Yl z)z eq_refl Post)as(_ & _ & Gz & Rz & _).
split;[exact(conj Gz Rz)|split].
2:{ exact(proj2(MoveQ(Yl u)u eq_refl Ready)). }
intros Iu.
destruct(MoveQ(Yl u)u eq_refl Ready)as((_ & E & _) & c & d & Tables & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Visit))as Mu.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En Yv5)as ->.
set(en:=set_locals ls(dec_clock u))in *.
exact(Yhog en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v Mu Fr E
(All q u Visit) (Yh5 u en fl ev c d eq_refl Car)L Order
(Ycd u en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables)
(YdD u en bs tx eq_refl Iu)Run). }
intros x site args At Here.
destruct(Yblf h x P site args(proj1 M)(Move h(Yl h)eq_refl Initial)Whole At Here)as(End & Shape).
destruct(Move(Yl x)x eq_refl End)as(Sl & _ & Gx & Rx & Cx & Kx).
split;[exact Sl|].
exact(conj Gx(conj Rx(conj Cx(conj Kx Shape)))).
Qed.

Theorem Yalu {F}(head h x:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
G h ->R h ->YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage_original")args ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\
G x /\R x /\YbB x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,YeJ h bs addr ->YeJ x bs addr) /\site=Yof.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch.
exact(proj1(YabD head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch)x site args).
Qed.
End Qa4k.

Module QaYO.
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
Import Qbe Q4u Qatz QdP QY QT QU QxC Qy3 QZ Qap QkV QQ QjK Qao QJ Qag Qi8 QN Qa3 Qav.
Import QxD.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Lemma Ya9V {F}(h x:state 64 F)ev cm target kb:
mapped h ->YG ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
lreach(Yh guestFn_op_sstore)h Yof x ->
Ya x(strlit "target")target.
Proof.
intros M Fr Ev Kb Fit Top Away Ptr Cell L.
pose proof(proj1 M)as C.
pose proof(YsU ev Fr)as(End & Lo).
change scratchEnd with 2965299200 in End.
assert(Small:scratchStart<dimword 64)by(vm_compute;reflexivity).
cbn[Yh guestFn_op_sstore body]in L.
apply Yew in L;destruct L as[[E0 _]|[L|(u & Require & L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);discriminate E0|].
assert(Data:Yx u=Yx h).
{ destruct(YbI _ _ _ _ _ Require Logic.I)as(vs & pc & ls & rt & val & mid & Args & Look & Call & _ & ->).
rewrite C in Look.
exact(YbP 8(strlit "require_not_static")ltac:(vm_compute;reflexivity)vs pc ls rt Look(set_locals ls(dec_clock h))mid _ C Call). }
pose proof(f_equal fst Data:memory u=memory h)as Mu.
pose proof(f_equal snd Data:globals u=globals h)as Gu.
pose proof(evaluate_code_invariant _ _ _ _ Require)as Cu.
pose proof(proj1(evaluate_invariants _ _ _ _ Require))as Du.
apply Yhi in L;destruct L as[[E0 _]|(b0 & ls0 & rt0 & v0 & z0 & En0 & Run0 & _ & _ & L)];[discriminate E0|].
destruct(Yasw u b0 ls0 rt0 v0 z0 ev(eq_trans Cu C)ltac:(now rewrite Gu)En0 Run0)as(G0 & D0 & B0 & C0 & M0).
set(x0:=set_var(strlit "kv")v0(set_locals(locals u)z0))in L.
apply Yhi in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & _ & _ & L)];[discriminate E0|].
destruct(Yasw x0 b1 ls1 rt1 v1 z1 ev(eq_trans C0(eq_trans Cu C))
ltac:(change(FLOOKUP(globals z0)(strlit "ev")=Some(ValWord ev));now rewrite G0,Gu)En1 Run1)as(G1 & D1 & B1 & C1 & M1).
change(globals z1=globals z0)in G1;rewrite G0,Gu in G1.
change(memaddrs z1=memaddrs z0)in D1;rewrite D0,Du in D1.
change(code z1=code z0)in C1;rewrite C0,Cu in C1.
assert(Keep:forall a,a<>(ev+n2w 16)%w ->memory z1 a=memory h a).
{ intros a A;rewrite M1 by exact A;change(memory z0 a=memory h a);now rewrite M0,Mu. }
set(x1:=set_var(strlit "new_value")v1(set_locals(locals x0)z1))in L.
apply Yl1 in L;destruct L as[[E0 _]|(v2 & Ev2 & _ & L)];[discriminate E0|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as <-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
apply Yew in L;destruct L as[[E0 _]|[L|(x3 & E3 & L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);discriminate E0|].
destruct(YbaI x2 x3 _ _ kb(eq_trans C1 C)ltac:(unfold x2;lk;reflexivity)ltac:(lia)E3)as(G3 & D3 & B3 & C3 & L3 & M3).
assert(Mx:mapped x3).
{ split;[exact(eq_trans C3(eq_trans C1 C))|rewrite D3;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]. }
assert(Ex:FLOOKUP(globals x3)(strlit "ev")=Some(ValWord ev))by(rewrite G3;change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));now rewrite G1).
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Px:Yj x3 ev 112=Word cm).
{ unfold Yj;rewrite M3 by(right;rewrite Off by lia;lia);change(memory z1(ev+n2w 112)%w=Word cm).
rewrite Keep;[exact Ptr|intros E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]. }
assert(Cx:Yj x3 cm 32=Word target).
{ assert(A:w2n(cm+n2w 32)%w=w2n cm+32)by(rewrite Yq by lia;reflexivity).
unfold Yj;rewrite M3 by(rewrite A;lia);change(memory z1(cm+n2w 32)%w=Word target).
rewrite Keep;[exact Cell|intros E;apply(f_equal w2n)in E;rewrite A,Off in E by lia;lia]. }
apply Yl1 in L;destruct L as[[E0 _]|(v4 & Val & _ & L)];[discriminate E0|].
assert(V:[v4]=[ValWord target]).
{ apply(YazK x3 ev cm target _ Mx Fr Ex Px Cx).
change(eval x3 YHw=Some v4)in Val;cbn[OPT_MMAP];now rewrite Val. }
injection V as ->.
unfold Ya;lazymatch type of L with lreach ?root _ _ _ =>
rewrite(YiQ(strlit "target")root _ _ _ ltac:(vm_compute;reflexivity)L)end.
lk;reflexivity.
Qed.

Lemma YKU {F}(x:state 64 F)target args p ls rt:
code x=Yi ->Ya x(strlit "target")target ->
YJ Yof(strlit "get_storage_original")args ->
QJ.entry_call x(strlit "get_storage_original")args p ls rt ->
p=(Yh guestFn_get_storage_original) /\Ya(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C T[_ <-] (vs & A & L & _).
change(OPT_MMAP(eval x)[Var Local(strlit "target");Var Local(strlit "key")]=Some vs)in A.
unfold Ya in T;cbn[OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]eqn:K;rewrite ?K in A;try discriminate A.
injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_storage_original")=
Some([(strlit "addr",One);(strlit "key",One)],((Yh guestFn_get_storage_original),Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
split;[reflexivity|unfold Ya;cbn[set_locals locals ZIP map fst];lk;reflexivity].
Qed.
End QaYO.

Module Qb3q.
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
Import Qtj Qazm QaLN Qbzj Qbb Qas QT Qau QbN8 QaOF QNA Qan Qp7 Qaj QaD QQ Qcs Qab Qai QXN QJ QeR Qcm Qaa QN Qaq QG QaRN Qamo QaO Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YdZ1 input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=YaEx s bs pl rows n bo arr tx log builder msg fence first L in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
YDG s X ->evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YbS s bs tx ->YbS t bs tx.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time Idx.
pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(hp & old & fresh & warm & H & Al & Limit & BT & TF & FM & MF & FH & _).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(Yad _ _ _ Decl)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yhk Yck s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(J:24<=YH)by(vm_compute;discriminate).
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(W:forall b len a,X b len ->YA b len a ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(YatZ input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
assert(Keep:forall a,Ydba s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a).
{ intros a I.
assert(Fp:Yazn s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ destruct I as[C|[C|[C|[C|(r & b & len & Rw & Sg & C)]]]];[now left|right;now left|right;right;now left|right;right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
destruct Rw as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data. }
pose proof(Yb9y s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia)Fp)as B.
destruct I as[C|[C|[C|[C|(r & b & len & Lr & Sg & C)]]]].
+ apply(W bs 80 a);[left;left;auto|exact C|lia|lia|lia|lia].
+ apply(W tx 72 a);[left;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W msg 176 a);[left;right;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W log YH a);[left;right;right;right;left;auto|exact C|lia|lia|lia|lia].
+ destruct(Ycrx s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H ltac:(destruct Lr as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data)Sg)as(Lb & Sz & Hi).
apply(W b len a);[left;right;right;right;right;exists r;auto|exact C|exact Lb|exact Sz|exact Hi|lia].
}
pose proof RM as(h & os & fs & ws & Lay).
pose proof(proj1 Lay)as H';pose proof(eq_trans(eq_sym H)H')as Eq;injection Eq as <-.
assert(Frame:forall a,Ya05 s bs tx msg os fs ws a ->memory t a=memory s a).
{ intros a I;apply Keep;destruct I as[C|[C|[C|(r & b & len & Ir & _ & Sg & C)]]];[now left|right;now left|right;right;now left|].
do 4 right;exists r,b,len;split;[|auto];exists hp,os,fs,ws;split;[exact Lay|split;[exact Ext|apply List.in_or_app;now right]]. }
destruct Idx as((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb).
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(Bin:List.In YaC(block_rows++[YaC]))by(apply List.in_or_app;right;left;reflexivity).
destruct(YddL s t bs pl rows n bo arr tx log builder msg fence first hp top os fs ws false(Build_record_table 8 20 24 32)a Lay(or_introl eq_refl)ltac:(intros;cbn;tauto)ltac:(change(8+8<=72);lia)Sa Ra(proj1 Span)D Byte Frame)as(As & Ar).
destruct(YddL s t bs pl rows n bo arr tx log builder msg fence first hp top os fs ws true _ b Lay Bin ltac:(discriminate)ltac:(change(72+8<=80);lia)Sb Rb(proj1 Span)D Byte Frame)as(Bs & Br).
split;[exists top,a;exact(conj P(conj As(conj Ar Wa)))|exists top,b;exact(conj P(conj Bs(conj Br Wb)))].
Qed.
End Qb3q.

Module QcZa.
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
Import QJf QjB QaAn Qciv Qa24 Qtj Qpa QCE Qbt4 Q8u QaWS Qb3q QarH Qas QT QU Qan Qp7 QaD Qlj QQ Qa6 Qsk Q0P Qab Qai QXN QfO QJ Qcn QeR Qac Qaa QN QG Qaz QaUy Qby QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YftY input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YeJ c bs addr ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items item ->
G c ->R c ->YbS c bs tx ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->YbS t bs tx.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 KeyOrd);lia).
assert(Move:forall x y,Yl y=Yl x ->G x /\R x ->G y /\R y).
{ intros x y Eq(Gx & Rx);split.
- exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcK x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YYe original c c t addr v(reached_root _ _) (proj1 M)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(YdD c t bs tx Frame Idx).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(YbzD head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark)After(YhW c mark bs addr Entry Key)Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(YdD done_ t bs tx Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:YbS marked bs tx).
{ split.
- exact(Yaqe mark marked bs pl rows n bo arr tx log builder msg fence first value Tk
(proj1(YdD c mark bs tx Entry Idx))Mk Write).
- exact(Ygwa mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk
(YhW c mark bs addr Entry Key)Mk K Write). }
pose proof(YaMy mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(YcD c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(YhW c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcD marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Yck,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YDd _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
pose proof(Yn _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(YjS input ctxt s0 k sys Yck before D Sys Visit)as Eq.
assert(End:lower<=clock done_)by lia.
refine(YdZ1 input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL Before After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End(YdD marked before bs tx Next Ik)).
apply(YFb input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(Y9i before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QcZa.

Module QbS4.
Import Qcs Qdj Qar QaLN.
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
Import QJf QjB Qctj Qtj Qpa Qa4k QaYO QCE Q8u Qiw Qas QY QT Qan Qp7 Qap QaD QdN QQ Qa6 Qsk Q0P Qab Qai Qao QJ Qcn Qaa QN Qa3 QG Qaz Qby QdZ Qae.
Import QeR QcZa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Theorem Ya2j input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yat(YH5 pl)cache ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage_original")args ->
QJ.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(YbS x bs tx ->YbS t bs tx).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(Yalu head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_ & Gx & Rx & Cx & Keys & Shape).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(Ya9V h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(YKU x target args p ls rt(YcV _ _ _ _(proj1 M)At)T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(Ydja input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(YhW x c bs target eq_refl(Keys target Key))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
- intros Ix.
exact(YftY input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(YhW x c bs target eq_refl(Keys target Key))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
(YdD x c bs tx eq_refl Ix)Run Time).
Qed.
End QbS4.

Module Qdth.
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
Import Qamw QJf QjB QaLP QaAn Qtj Qpa QCE QbOv Qbt4 QaWS QbwB QaGd QbeA QahW Qa4i QaQ8 QarH Qas QT QzQ QU Qbd Qdl FirstDirectRows Qt5 Qp7 Q4c Qg6 Qij QaD QQ Qa6 Qsk Q0P Qab QXN QfO QJ QaO4 QeR Qac QN Qa3 Qaz Qby QDy Qav.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem Ylnb {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YeJ c bs addr ->YbS c bs tx ->
(forall before last,reached Yfg c Yck before ->Ya before(strlit "addr")addr ->
YbB before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Yck,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->YbS before bs tx ->YbS last bs tx) ->
G c ->R c ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->YbS t bs tx.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Idx Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Prefix:exists mid last,lreach Yfg c YAo mid /\
evaluate(YAo,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last /\
Ya mid(strlit "addr")addr /\YeJ mid bs addr /\YbB mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\(G mid /\R mid) /\YbS mid bs tx).
{ pose proof(proj1 M)as C;pose proof(proj1 Order)as BL.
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
- split.
{ pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YbDe c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(YhW c c1 bs addr eq_refl Key))as Kz.
exact(YcD2 x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
(Yhy z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(YhW z1 x1 bs addr eq_refl Kz) (YP _ _ _ _ Run1 M) (YaS _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YP _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YV6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
+ pose proof(Y0N c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcD c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(YaSl head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(YcD z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark).
+ split.
2:{ pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
exact(Yfe9 x1 mid bs pl rows n bo arr tx log builder msg fence first(YE bs)
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x1 Gx)
(YdD z1 x1 bs tx eq_refl
(Yc3X c1 z1 bs pl rows n bo arr tx log builder msg fence first Rc1
(YdD c c1 bs tx eq_refl Idx)BL(proj2 Order)G1 D1 B1 U1))
Mx(YaS _ _ _)Mark). }
refine(YaEv head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _(YaS _ _ _)Mark).
apply(YcK z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDo c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(YcK c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
}
assert(Move:forall x y,Yl y=Yl x ->G x /\R x ->G y /\R y).
{ intros x y Eq(Gx & Rx);split.
- exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcK x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct Prefix as(mid & last & L & End & Close & A & Km & Cm & (Gm & Rm) & Im).
apply(YdD last t bs tx Close).
pose proof(Yac _ _ _ _ L)as Visit.
destruct(Yaey Yfg c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(YdD mid last bs tx Frame Im).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk & Rk).
pose proof(YbzD head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark)After(YhW mid mark bs addr Entry Km)Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(YdD done_ last bs tx Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:YbS marked bs tx).
{ split.
- exact(Yaqe mark marked bs pl rows n bo arr tx log builder msg fence first value Tk
(proj1(YdD mid mark bs tx Entry Im))Mk Write).
- destruct(YhW mid mark bs addr Entry Km)as[(Linked & Lo & Fit)|Heap].
+ exact(proj2(Y5F mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk Linked Lo Fit Mk K Write)).
+ exact(proj2(YcSO mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk Heap Mk K Write)). }
pose proof(YaMy mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value
(YcD mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(YhW mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcD marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read);[|exact(YdD marked before bs tx Next Ik)].
assert(Bound:clock(snd(evaluate(Yfg,c)))<=clock(snd(evaluate(Yck,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YDd _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
End Qdth.

Module QcZb.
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
Import QjB Qtj Q8u QahW Qdth Qb3q Qas QT QU Qan Qp7 QaD Qlj QQ Qa6 Qsk Qab Qai QXN QJ Qcn QeR Qaa QN QG Qaz QaUy Qby QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YftN input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys Yfg c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YeJ c bs addr ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items item ->
G c ->R c ->YbS c bs tx ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->lower<=clock t ->YbS t bs tx.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
refine(Ylnb head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key Idx _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut Ib.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(YjS input ctxt s0 k sys Yck before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(YdZ1 input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End Ib).
- destruct KeyOrd;lia.
- apply(YFb input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(Y9i before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QcZb.

Module QcZc.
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
Import Qtj Qpa QCE Qbt4 QahW QcGf Qa4i Qas QT QU Qp7 QaD QQ Qa6 Qsk Qab QXN QfO QJ Qac QN Qa3 Qaz Qby.
Import Q0P.
Import QaWS QjB QJf Qamw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Import QaSB QaAn Qap Qcf Qaa QG Qcn Qai Qae QaW.

Theorem YfLJ input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
reached main sys Yfg c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->
YG ev ->Ya0 c ev rec ->
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YeJ c bs addr ->
G c ->R c ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ya0 t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Stack builder G R Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
destruct(storage_read_prefix head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb
M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid & last & L & End & Close & StackMid & A & Km & Cm & Gm & Rm).
apply(YpM last t ev rec Close).
pose proof(StackMid ev rec Fr Stack)as Live.
pose proof(Yac _ _ _ _ L)as Visit.
destruct(Yaey Yfg c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(YpM mid last ev rec Frame Live).
- apply(YpM done_ last ev rec Exit).
pose proof(YaN _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
exact(YgnD input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws cache kb ev rec D Map Base Sys(Yn _ _ _ _ _ _ At AtWitness)U P Work Bs Limit Fr
(YpM mid mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark)
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid mark Entry Gm))
(YcD mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(YhW mid mark bs addr Entry Km)K Write Next Read ltac:(lia)).
Qed.
End QcZc.

Module Qdti.
Import Qcs Qdj QaLN Qar.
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
Import QJf QjB Qa24 Qtj Qpa Qatz QaBW QbS4 Qa4k QaYO QCE Q8u Qb91 Qiw Qas QY QT QU Qan Qp7 Qap QaD QdN QQ Qa6 Qsk Q0P Qab Qai QXN Qao QJ Qcn Qac Qaa QN Qa3 QG Qaz Qby QdZ Qae.
Import QeR QcZb.
Import Qcf QcZc QaSB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YhIv input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
Yat(YH5 pl)cache ->
 
(forall e z value,reached opcode h original e ->Ya e(strlit "addr")target ->
evaluate(original,e)=(Some(panSem.Return value),z) ->lower<=clock z ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory e ptr=memory h ptr) ->
G e ->R e ->G z ->R z ->YeJ e bs target ->
YbB e ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(exists m fin,reached original e Yck m /\
evaluate(Yck,m)=(Some(panSem.Return value),fin) /\Yl z=Yl fin) ->
YeJ z bs target /\exists next,
YbB z ws next kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence items next /\ Yat(YH5 pl)next) ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(YbS x bs tx ->YbS t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Ya0 x ev rec ->Ya0 t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Miss Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YLI h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(Ya2j input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target Yof read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)
as((Gz & Rz) & _).
destruct(Yalu head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b Yof read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab & Gu & Ru & Cu & Keys & _).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(Ya9V h u ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell Visit)as Tu.
destruct(YKU u target read_args op ol ort(YcV _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> & Addr).
set(e:=set_locals ol(dec_clock u))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Next:YeJ z bs target /\exists next,
YbB z ws next kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence items next /\ Yat(YH5 pl)next).
{ destruct(YYe original e e z target value(reached_root _ _) (YcV _ _ _ _(proj1 M)Visit)Addr Read)
as[Eq|(mark & marked & m & fin & ret & _ & _ & _ & _ & _ & _ & AtM & ReadM & Frame)].
- split;[exact(YhW u z bs target Eq(Keys target Key))|].
exists cache;exact(conj(YcD u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)(conj Sep InputGap)).
- exact(Miss e z value Original Addr Read Tz Slab
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcK u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Gz Rz(YhW u e bs target eq_refl(Keys target Key))
(YcD u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)
(ex_intro _ m(ex_intro _ fin(conj AtM(conj ReadM Frame))))). }
destruct Next as(Kz & next & Cz & GapZ & InputNext).
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YaAz x target args p ls rt(YcV _ _ _ _(proj1 M)At)Tx Here En)as(-> & Ax).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
split.
- exact(Ydi9 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low
(YhW z c bs target Close Kz)
(YcD z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ HeadNib InputNext
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcK z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time).
- split.
+ intros Ix.
exact(YftN input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low
(YhW z c bs target Close Kz)
(YcD z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcK z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
(YdD x c bs tx eq_refl Ix)Run Time).
+ intros rec Base Bs Live.
exact(YfLJ input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb ev rec D Map Base Sys(Yn _ _ _ _ _ _ Hit Body)
U P Work Bs ltac:(lia)Fr(YpM x c ev rec eq_refl Live)
Ax(All _ _ At)Order PL Gap After O BA Low
(YcD z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)
(YhW z c bs target Close Kz)
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcK z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time).
Qed.
End Qdti.

Module Qdtj.
Import Qcs Qdj QaLN Qar.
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
Import QJf QjB Qciv Qa24 Qtj Qpa QCE Qbt4 Q8u QaWS Qas QT QU Qan Qp7 Qg6 QaD Qlj QQ Qa6 Qsk Q0P Qab Qai QXN QfO QJ Qcn Qac Qaa QN QG Qaz QaUy QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YjWz input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
Ya c(strlit "addr")addr ->
Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YeJ c bs addr ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items item ->Yat(YH5 pl)item ->
(w2n addr+20<=w2n bs \/ (w2n Yy<=w2n addr /\ w2n addr+20<=dimword 64)) ->
(forall x y,reached original c Yck x ->Ya x(strlit "addr")addr ->
YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first ->G x ->R x ->
evaluate(Yck,x)=(Some(panSem.Return v),y) ->lower<=clock y ->
(forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory c ptr) ->
exists next,YbB y ws next kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence items next /\ Yat(YH5 pl)next) ->
G c ->R c ->R t ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
YeJ t bs addr /\exists next,
YbB t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence items next /\ Yat(YH5 pl)next.
Proof.
intros D start main builder G R Map Sys At U P Sponge NibOrder Work Addr Order PL Gap After O BA Low Key Cache Sep InputGap Position Grow Gc Rc Rt Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yl y=Yl x ->G x /\R x ->G y /\R y).
{ intros x y Eq(Gx & Rx);split.
- exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcK x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YYe original c c t addr v(reached_root _ _) (proj1 M)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- split;[exact(YhW c t bs addr Frame Key)|].
exists item;exact(conj(YcD c t ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cache)(conj Sep InputGap)).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(YbzD head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark)After(YhW c mark bs addr Entry Key)Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
pose proof(YaMy mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(YcD c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(YhW c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcD marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Yck,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YDd _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
assert(End:lower<=clock done_)by lia.
split.
+ pose proof Rk as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof Rt as(_ & (_ & _ & _ & _ & _ & RMt & _) & _).
pose proof(Ygwa mark marked bs pl rows n bo arr tx log builder msg fence first addr value RM
(YhW c mark bs addr Entry Key)(path_mapped _ _ _ _ M AtMark)K Write)as Idx.
apply(YdJq t bs pl rows n bo arr tx log builder msg fence first addr RMt);[|exact Position].
apply(YmT done_ t bs Exit).
pose proof(Yn _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as(_ & _ & _ & nib & Nib & _).
pose proof(YjS input ctxt s0 k sys Yck before D Sys Visit)as Eq.
refine(YlnP input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL Before After O BA Low Sponge(eq_trans Eq Nib) (NibOrder nib Nib)_ Read End
(YmT marked before bs Next Idx)).
apply(YFb input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(Y9i before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
+ assert(Keep:forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory before ptr=memory c ptr).
{ intros ptr L H;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked), (Slab ptr L H).
rewrite(f_equal(@memory 64 _)Entry:memory mark=memory c);reflexivity. }
destruct(Grow before done_ AtWitness Ab Cb Gb Rb Read End Keep)as(next & Cn & Sn).
exists next;exact(conj(YcD done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first Exit Cn)Sn).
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
Import QjB Qtj Qdti Q8u Qas QY QT QU Qan Qp7 Qap QaD QdN QQ Qa6 Qsk Qai QXN Qao QJ Qcn Qaa QN Qa3 QG Qaz Qby QdZ Qae.
Import QeR.
Import Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).


Theorem YhIy input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yat(YH5 pl)cache ->
(w2n target+20<=w2n bs \/ (w2n Yy<=w2n target /\ w2n target+20<=dimword 64)) ->
(forall m y value,reached opcode h Yck m ->Ya m(strlit "addr")target ->
YbB m ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G m ->R m ->
evaluate(Yck,m)=(Some(panSem.Return value),y) ->lower<=clock y ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory m ptr=memory h ptr) ->
exists next,YbB y ws next kb bs pl rows n bo arr tx log builder msg fence first /\
Ygj bs pl bo tx log msg fence items next /\ Yat(YH5 pl)next) ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(YbS x bs tx ->YbS t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Ya0 x ev rec ->Ya0 t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Grow Gh Rh At Here En Run Time.
refine(YhIv input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib InputGap _ Gh Rh At Here En Run Time).
intros e z value Original Addr Read Tz Slab Ge Re Gz Rz Ke Ce _.
refine(YjWz input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low Ke Ce Sep InputGap Position _ Ge Re Rz Read Tz).
intros m y Visit Am Cm Gm Rm Eval Cut Post.
apply(Grow m y value(Yn _ _ _ _ _ _ Original Visit)Am Cm Gm Rm Eval Cut).
intros ptr L H;rewrite(Post ptr ltac:(lia)H);exact(Slab ptr L H).
Qed.
End Qdtj.

Module QcGH.
Import Qcs Qdj QaLN Qar Qadg.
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
Import QcGA QcGB QcY4 QjB Qtj Qdtj Q8u Qas QY QT QU Qan Qp7 Qap QaD Qlj QdN QQ Qa6 Qsk Qai QXN Qao QJ Qcn Qaa QN Qar Qa3 QG Qaz QaUy Qby Qad QdZ Qae QcX.
Import QeR.
Import Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YhIu input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yat(YH5 pl)cache ->
(w2n target+20<=w2n bs \/ (w2n Yy<=w2n target /\ w2n target+20<=dimword 64)) ->
(forall m y value,reached opcode h Yck m ->Ya m(strlit "addr")target ->
YbB m ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G m ->R m ->
evaluate(Yck,m)=(Some(panSem.Return value),y) ->lower<=clock y ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory m ptr=memory h ptr) ->
forall hp,Yo m hp ->
let X:=fun b len=>YH5 pl b len \/ YcCH m bs pl rows n bo arr tx log builder msg fence first items kb b len in
Yat X cache ->(forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
exists top next,Yo y top /\YbR y top ws next /\Yat X next) ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(YbS x bs tx ->YbS t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Ya0 x ev rec ->Ya0 t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Grow Gh Rh At Here En Run Time.
refine(YhIy input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position _ Gh Rh At Here En Run Time).
intros m y value Site Addr Cb Gb Rb Read End Keep.
pose proof(Yn _ _ _ _ _ _ Hit Site)as Visit.
pose proof(proj1 Cb)as(hp & HpPtr & _ & Limit & _ & Ready).
pose proof Work as(_ & _ & _ & nib & Nw & _).
pose proof(YjS input ctxt s0 k sys Yck m D Sys Visit)as Eq.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(YFb input ctxt s0 k sys m hp ws cache lower _ D Sys Visit U P HpPtr Limit Work Ready
(Y9i m bs pl rows n bo arr tx log builder msg fence first items ws cache kb Cb Sep)
ltac:(rewrite Read;exact End))as Sites.
pose proof(YgU5 m bs pl rows n bo arr tx log builder msg fence first items kb ws cache Cb Sep)as Old.
assert(BoundX:forall b len,YH5 pl b len \/ YcCH m bs pl rows n bo arr tx log builder msg fence first items kb b len ->
88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros base len[(-> & ->)|[I|[(-> & ->)|(-> & ->)]]].
+ pose proof Rb as(_ & (_ & _ & _ & _ & _ & (q & _ & _ & _ & Hq & _ & _ & BT & TF & FM & MF & FH & _) & _) & _).
unfold Yo in Hq;rewrite HpPtr in Hq;injection Hq as <-.
change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n pl)in Sponge;lia.
+ destruct(Yfbd head m bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items hp
Gb Rb HpPtr Sponge PL Before After O BA base len I)as(Lb & Sz & Hi & _);auto.
+ pose proof Rb as(_ & (_ & _ & _ & _ & _ & (q & _ & _ & _ & Hq & _ & _ & BT & TF & FM & MF & FH & _) & _) & _).
unfold Yo in Hq;rewrite HpPtr in Hq;injection Hq as <-.
change(2701132496<=w2n pl)in Sponge;destruct Order;lia.
+ pose proof Rb as(_ & (_ & _ & _ & _ & _ & (q & _ & _ & _ & Hq & _ & _ & BT & TF & FM & MF & FH & _) & _) & _).
unfold Yo in Hq;rewrite HpPtr in Hq;injection Hq as <-;lia. }
destruct(Grow m y value Site Addr Cb Gb Rb Read End Keep hp HpPtr
ltac:(intros b0 n0 c0 k0[I|I];[apply(InputGap b0 n0 c0 k0 I)|apply(Old b0 n0 c0 k0 I)])BoundX)
as(top & next & PtrNew & New & Apart).
destruct(Yhbw input ctxt s0 k sys head m y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower value ws cache kb D Sys Visit U P Gb Rb PL Before After O BA Low Sponge
(eq_trans Eq Nw) (Nib nib Nw)Sites Read End Cb
(ex_intro _ top(ex_intro _ next(conj PtrNew(conj New ltac:(intros b0 n0 c0 k0 I;exact(Apart b0 n0 c0 k0(or_intror I))))))))as(row & Ct & GapOut).
pose proof(proj1 Ct)as(hr & _ & _ & _ & _ & _ & (_ & A) & _ & _ & R1).
pose proof New as(_ & (_ & B) & _ & _ & R2).
rewrite A in B;injection B as Same.
assert(row=next)by(rewrite <-(YaJI y hr row R1),<-(YaJI y top next R2),Same;reflexivity).
subst row;exists next;split;[exact Ct|split;[exact GapOut|]].
intros b0 n0 c0 k0 I;exact(Apart b0 n0 c0 k0(or_introl I)).
Qed.
End QcGH.

Module QcZd.
Import Qcs Qdj QaLN Qar Qadg.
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
Import QjB Qtj QcGH Q8u Qbgh Qas QY QT QU Qan Qp7 Qap QaD QdN QQ Qa6 Qsk Qai QXN Qao QJ Qcn Qaa QN Qa3 QG Qaz Qby Qad QdZ Qae.
Import QeR.
Import Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YhIx input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yat(YH5 pl)cache ->
(w2n target+20<=w2n bs \/ (w2n Yy<=w2n target /\ w2n target+20<=dimword 64)) ->
(forall m y value,reached opcode h Yck m ->Ya m(strlit "addr")target ->
YbB m ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G m ->R m ->
evaluate(Yck,m)=(Some(panSem.Return value),y) ->lower<=clock y ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory m ptr=memory h ptr) ->
YakV m ws) ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(YbS x bs tx ->YbS t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Ya0 x ev rec ->Ya0 t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Reader Gh Rh At Here En Run Time.
refine(YhIu input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position _ Gh Rh At Here En Run Time).
intros m y value Site Addr Cb Gb Rb Read End Keep hp HpPtr X SepX Bounds.
pose proof(proj1 Cb)as(q & Hq & _ & _ & _ & Ready).
unfold Yo in Hq;rewrite HpPtr in Hq;injection Hq as <-.
exact(Yd9w input ctxt s0 k sys m y lower hp ws cache X value D Sys
(Yn _ _ _ _ _ _ Hit Site)U P Work HpPtr Ready
(Reader m y value Site Addr Cb Gb Rb Read End Keep)SepX Bounds Read End).
Qed.
End QcZd.

Module Qdtk.
Import Qcs Qdj Qar QaLN.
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
Import QjB Qtj QcGH Q8u Qbgh Qas QY QT QU Qan Qp7 Qap QaD QdN QQ Qa6 Qsk Qai QXN Qao QJ Qcn Qaa QN Qa3 QG Qaz Qby Qad QdZ Qae.
Import QcZd QbS1 QatJ.
Import QeR.
Import Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YhIw input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yat(YH5 pl)cache ->
(w2n target+20<=w2n bs \/ (w2n Yy<=w2n target /\ w2n target+20<=dimword 64)) ->
(forall m y value,reached opcode h Yck m ->Ya m(strlit "addr")target ->
YbB m ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G m ->R m ->
evaluate(Yck,m)=(Some(panSem.Return value),y) ->lower<=clock y ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory m ptr=memory h ptr) ->
exists beg last,88<=beg /\Yul m ws bs beg last) ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(YbS x bs tx ->YbS t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Ya0 x ev rec ->Ya0 t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Reader Gh Rh At Here En Run Time.
refine(YhIx input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position _ Gh Rh At Here En Run Time).
intros m y value Site Addr Cb Gb Rb Read End Keep.
destruct(Reader m y value Site Addr Cb Gb Rb Read End Keep)as(beg & last & L & Forest).
exact(Yfc9 input ctxt s0 k sys m lower ws bs beg last D Sys
(Yn _ _ _ _ _ _ Hit Site)U P Work(N.le_trans _ _ _ End(evaluate_clock _ _ _ _ Read))L Forest).
Qed.
End Qdtk.

Module Qb3r.
Import Qcs Qdj Qar QaLN.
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
Import QjB Qtj QcGH Q8u Qbgh Qas QY QT QU Qan Qp7 Qap QaD QdN QQ Qa6 Qsk Qai QXN Qao QJ Qcn Qaa QN Qa3 QG Qaz Qby Qad QdZ Qae.
Import QcZd QbS1 QatJ.
Import Qdtk QaAf.
Import QeR.
Import Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YbUn input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yat(YH5 pl)cache ->
(w2n target+20<=w2n bs \/ (w2n Yy<=w2n target /\ w2n target+20<=dimword 64)) ->
w2n pl<=w2n ws ->
(exists beg last,88<=beg /\Yul h ws bs beg last) ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(YbS x bs tx ->YbS t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Ya0 x ev rec ->Ya0 t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Below(beg & last & L & Forest)Gh Rh At Here En Run Time.
refine(YhIw input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position _ Gh Rh At Here En Run Time).
intros m y value Site Addr Cb Gb Rb Read End Keep.
exists beg,last;split;[exact L|].
destruct Forest as(_ & _ & Witness & Upper).
pose proof Rb as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & PtrM & _ & Lim & BT & TF & FM & MF & FH & Bs & _) & _) & _).
split;[exact Bs|split;[exists hp;split;[exact PtrM|lia]|split;[|exact Upper]]].
destruct(proj1 Cache)as(_ & _ & _ & _ & _ & Ws & _).
destruct(proj1 Cb)as(_ & _ & _ & _ & _ & WsM & _).
apply(Yaou h m ws bs beg last Witness(eq_trans WsM(eq_sym Ws))).
intros ptr Lo Hi;apply Keep;lia.
Qed.
End Qb3r.

Module QbC8.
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
Import Qa6 Qbc QaO4 QeR QaG QN Qaz Qad Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

 
Lemma YaLd {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first(kb:word 64):
Yak x bs pl rows n bo arr tx log builder msg fence first ->
YbS x bs tx ->w2n kb+32<=w2n bs ->Yah bs tx ->
globals z=globals x ->memaddrs z=memaddrs x ->be z=be x ->
((forall a,w2n a+8<=w2n Yy ->memory z a=memory x a) \/
YdA x z(w2n kb)32 \/YdA x z(w2n(YE bs))52) ->
YbS z bs tx.
Proof.
intros R I Lo Order G D B W.
destruct W as[Heap|[Early|Key]].
- pose proof R as(hp & _ & _ & _ & H & _ & Fit & _).
refine(YaDq x z bs pl rows n bo arr tx log builder msg fence first hp hp R I H _(N.le_refl _)D B _).
+ unfold Yo;now rewrite G.
+ intros;apply Heap;lia.
- pose proof R as(hp & _ & _ & _ & H & _ & Fit & _).
refine(YaDq x z bs pl rows n bo arr tx log builder msg fence first hp hp R I H _(N.le_refl _)D B _).
+ unfold Yo;now rewrite G.
+ intros;apply Early;right;lia.
- exact(Yc3X x z bs pl rows n bo arr tx log builder msg fence first R I(proj1 Order)(proj2 Order)G D B Key).
Qed.
End QbC8.

Module QaYP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QPb QT Qa2 QZ Qap QaJ QaF QbV QnU Qbr Qqw QQ Qab Qag QJ Qd1 Qis Qaa QN Qa3.

Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Definition YRd p:=Ysa p ||
match p with Store a e=>YuS[96]a e|_=>false end.
Definition Yaet f:=arithmetic_reader 8 f ||
Ydv(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f ||
Ydv(List.map strlit["u256_to_be32";"is_warm_storage_key";"warm_storage_key";
"get_storage_original";"get_storage";"set_storage"])f.
Lemma YbQC:YeM YRd Yaet opcode=true.
Proof. vm_compute;reflexivity. Qed.


Lemma Ycbw {F}(h x z:state 64 F)ev q r:
code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YG ev ->
YRd q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaU r ->Yk5 x z.
Proof.
intros C Ev(Lo & Hi & _)Check At Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ylk(fun _=>false)q=true).
{ destruct q;cbn[Ysa]in Check;try discriminate Check;
cbn[Qag.Ylk Qac.Ylk];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Yf6 _ NoCalls q Read x z r(YcV _ _ _ _ C At)Run)as Eq.
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with YuS _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
refine(conj(proj2(Ybi _ _ _ _ Run))(conj D(conj B _))).
intros addr End;apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run)));intro Eq;subst addr.
destruct In as[<-|[]];change scratchEnd with 2965299200 in Hi.
rewrite Yq in End by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QaYP.

Module QaPe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QPb QT Qa2 Qy3 Qap QbV Qij QaV QTs QQ QgR Q3J QJ QN QBl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Lemma Y6K {F}(x z:state 64 F)ev f args p ls rt r:
mapped x ->YG ev ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
Ydv(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f=true ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->Yk5 x z.
Proof.
intros M Fr Ev Name En Run Good.
pose proof(proj1 M)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Far:forall addr,w2n addr+8<=scratchStart ->forall i,List.In i[64;72;192] ->addr<>(ev+n2w i)%w).
{ intros a Low i[<-|[<-|[<-|[]]]];apply Ypy;try exact Fr;lia. }
apply Ymf in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Qy3.YaX9)as ->.
refine(conj _(conj D(conj B(YfAJ(set_locals ls(dec_clock x))z ev r M Fr Ev Run Good)))).
apply fmap_eq_flookup;intro k;exact(YbD k _(Ybw k 4)(Yh guestFn_stack_pop)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z r C Run).
- refine(conj _(conj D(conj B(Ydme x z(strlit "charge_gas")args p ls rt ev r eq_refl M Ev Fr En Run)))).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Qy3.charge_lookup)as ->.
apply fmap_eq_flookup;intro k;exact(YbD k _(Ybw k 4)(Yh guestFn_charge_gas)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z r C Run).
- refine(conj _(conj D(conj B(Ydme x z(strlit "pc_add")args p ls rt ev r eq_refl M Ev Fr En Run)))).
destruct En as(vs & _ & Lk & _);rewrite C in Lk.
apply fmap_eq_flookup;intro k;exact(Ybw k 4(strlit "pc_add")ltac:(vm_compute;reflexivity)vs p ls rt Lk(set_locals ls(dec_clock x))z r C Run).
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YamB)as ->.
refine(conj(YbE8(set_locals ls(dec_clock x))z r C Run)(conj D(conj B _))).
destruct credit_writes_checked as(A & G & W).
intros a Low;exact(YF7(set_locals ls(dec_clock x))z ev _ _ r C Ev A G W credit_cw Run a(Far a Low)).
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En QTs.charge_lookup)as ->.
refine(conj(YaF8(set_locals ls(dec_clock x))z r C Run)(conj D(conj B _))).
destruct state_charge_writes_checked as(A & G & W).
intros a Low;exact(YF7(set_locals ls(dec_clock x))z ev _ _ r C Ev A G W charge_cw Run a(Far a Low)).
Qed.
End QaPe.

Module QaFS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QPb QaYP QaPe Qiw QT Qah Qce Qap QbV QaV Qbr QBT Qqw QQ QbZ QeV Qab Qd7 Qag Qao QJ Qis Qaa QN Qa3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Lemma YDE:keeps_key(strlit "ev")Yme opcode=true.
Proof. vm_compute;reflexivity. Qed.

Definition YTW:=List.map strlit["u256_to_be32";"is_warm_storage_key";"warm_storage_key";
"get_storage_original";"get_storage";"set_storage"].
Lemma YbQD:List.forallb Yeu YTW=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yapj {F}(h t:state 64 F)ev(P:state 64 F->Prop)r lower:
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
(forall x y,mapped x ->Yk5 x y ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f YTW ->
lreach opcode h site x ->YJ site f args ->P x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->
P h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->P t.
Proof.
intros M Ev Fr Move Write Init Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE L))Ev). }
refine(YEG opcode h P YRd Yaet M _ _ _ YbQC r t Init Run _).
- intros x y Mx Eq D B;apply(Move x y Mx).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ L))
(Ycbw h x z ev q o(proj1 M)(Active q x L)Fr Check L Body Flow)Px).
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold Yaet in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(YbP 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+ exact(Move x z Mx(Y6K x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow)Px).
+ apply Ymf in W.
pose proof((proj1(List.forallb_forall _ _))YbQD f W)as Quiet.
destruct(YcG _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v & ->).
pose proof(YeP _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya4 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.
End QaFS.

Module Qbid.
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
Import QbC8 QjB QaAn Qtj Qpa Qbez Qatz QaBX QaFS QaCn Qa4k QCE Qas QT Qce Qp7 Qap QaD QBT QdN QQ Qa6 Qab Qao QeR Qac QN Qa3 Qaz Qby Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YaiO {FF}(head h:state 64 FF)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache site0 x0 args0:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
G h ->R h items ->YbS h bs tx ->
lreach opcode h site0 x0 ->YJ site0(strlit "get_storage_original")args0 ->G x0 /\R x0 items /\YbS x0 bs tx.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih At0 Here0.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Inv:=fun u=>G u /\R u items /\YbS u bs tx).

assert(Frame:forall x y,Yl y=Yl x ->Inv x ->Inv y).
{ intros x y Eq(Gx & Rx & Ix).
exact(conj(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(YcK x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(YdD x y bs tx Eq Ix))).
}
apply(Frame(Yl x0)x0 eq_refl).
refine(proj1(Yblf h x0 Inv site0 args0(proj1 M)
(Frame h(Yl h)eq_refl(conj Gh(conj Rh Ih)))_ At0 Here0)).
intros site x f args p ls rt At Here Split En z v Body Pre.
apply(Frame z(Yl z)eq_refl).
destruct(Frame(Yl x)x eq_refl Pre)as(Gx & Rx & Ix).
unfold Y3Z in Split;apply orb_true_iff in Split.
assert(Keep:(G z /\ R z items) /\(YbS x bs tx ->YbS z bs tx) ->Inv z)
by(intros((A & B) & F);exact(conj A(conj B(F Ix)))).
destruct Split as[Allowed|Warm].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE At))Ev)as Ex.
destruct(YIG h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex(All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(Yaeq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|]].
refine(YaLd x z bs pl rows n bo arr tx log builder msg fence first kb
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia)Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia. }
+ apply bool_decide_spec in Warm;subst f;apply Keep;destruct(proj2(YabD head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post & Iwarm & _);exact(conj Post Iwarm).
Qed.
End Qbid.

Module Qcae.
Import QaMV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Q9R QbSY Qtj Qas QY QbC Qqa QZ QaD Qge QQ QlT Qbn QN Qaq QwS Qad Qeu Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Ycqn {F}(head s en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top nj:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->Yo s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
globals en=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord nj) ->
memaddrs en=memaddrs s ->be en=be s ->YPn s en hp top log ->
G en.
Proof.
intros G M(P & (Warm0 & Fields) & Old)H Al Span PL Before After Bo Arr FloorLo Ge De Be Jf.
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(IdxLo:w2n log+YH<=w2n arr+128)by lia.
pose proof(proj1 P)as(h & _ & _ & _ & Ptr & _ & _ & _ & TxEnd & FM & MF & FH & _).
pose proof(Yc7 s hp h H Ptr)as Eq;subst h.
assert(Own:owns log YH)by(left;left;left;unfold Ybp;right;right;right;left;right;split;reflexivity).
assert(Hen:Yo en top).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- refine(YbUi s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top
M P H Hen Al Span Before After IdxLo FloorLo Own _ _ _ _ De Be(fun a Bound=>Jf a(or_introl Bound))).
+ apply Keys;discriminate.
+ apply Keys;discriminate.
+ apply Keys;discriminate.
+ intros[];apply Keys;discriminate.
- pose proof(w2n_lt hp);pose proof(w2n_lt arr).
split.
+ split.
* apply(YqU s en msg ltac:(lia));[|exact Warm0].
intros x A;apply Jf;unfold YA in *;lia.
* apply(Yhg s en tx Fields).
intros q J;pose proof(Yazd q J);unfold Yj;apply Jf;rewrite Yq by lia;lia.
+ intros x E.
refine(eq_trans _(Old x E)).
apply Jf;[left;exact(YcOX head s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1 P)H x E)|].
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yq by lia;lia.
Qed.
End Qcae.

Module Qdtl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcae Qtj Qpa Qch3 QTB QY QT QU Qqa QZ QaD QQ Qab QJ QrC Qim QazE QN Qaq Qar Qx2 QaO Qad Qdk QeE Qcd QbJv Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhId {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp outer key value ret:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->Yo s hp ->YaM s hp outer ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n log+YH<=w2n(Yv outer) ->w2n key<=w2n log ->
Yj s tx 32=Word(Yv outer) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")(Yv outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M P H Row PL Before After Bo Arr FloorLo Far Early Slot J Cap T K V Run.
pose proof(proj1(proj1 P))as(h & _ & _ & _ & Ptr & _ & Lim & _ & TxEnd & FM & MF & FH & _).
pose proof(Yc7 s hp h H Ptr)as Eq;subst h.
pose proof(w2n_lt hp)as Dim.
destruct(Ybl9 _ s s t hp log outer key value ret Row M H Lim ltac:(lia)J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & count & At & Ev & Fr & _ & Te & Ke & Ve & Al & Span & _ & Ge & De & Be & Jf).
set(top:=Yaa hp(n2w(Yas outer)))in *.
pose proof(Ycqn head s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top _
M P H Al Span PL Before After Bo Arr FloorLo Ge De Be Jf)as Pen.
assert(Se:Yj en tx 32=Word(Yv outer)).
{ unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yq by lia;lia|rewrite Yq by lia;lia]. }
assert(Hen:Yo en top).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(R:YaM en top outer).
{ apply(YVi en hp top outer);[|exact(proj1 Span)].
apply(Yed s en hp outer Row De Be).
intros b len a Seg C.
pose proof(Yil s hp outer b len Row Seg).
pose proof(YHK s hp log outer Row Far log YH b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YA,YS in *;lia. }
assert(Q:Yabr en(Yv outer)key).
{ exists top,outer;split;[exact Hen|split;[reflexivity|split;[exact R|]]].
destruct R as((_ & Width & _ & _ & _ & _ & _ & End & pos & z & ls & free & Lay & _) & _).
assert(Small:Yas outer<=60)by(unfold YkQ in Width;intuition lia).
change YH with 16777216 in Far.
eapply YaQ1;[exact Lay|exact End|exact Al|left;lia]. }
apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Fr).
exact(Yfua head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
(Build_record_table 32 20 24 8)(Yv outer)key value rv(path_mapped _ _ _ _ M At)Pen
ltac:(cbn;auto 10)ltac:(cbn;intuition discriminate)Se Q Te Ke Ve Ev).
Qed.
End Qdtl.

Module QcZe.
Import Qbb7 QaMV Qa5r Qan.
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
Import QaA Q9R QbSY Qdtl Qtj Qpa Qas QY QT Qah QU QbC QJl QZ QaD Qu7 Qgt QQ QH4 QD5 Qbn Qac Qbs QNM QF6 QN Qaq Qar QBY Qad QeE Qcd.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).


Import extra.
Lemma YjeC:forallb(fun key=>forallb(entry_ok key YQr)(functions guestAst) && keeps_key key YQr(Yh guestFn_htab_new))[strlit "bal_accounts";strlit "bal_idx_stor";strlit "bal_idx_accts"]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ydqe {F}(s t:state 64 F)name k:List.In k[strlit "bal_accounts";strlit "bal_idx_stor";strlit "bal_idx_accts"] ->mapped s ->
evaluate(Yb34 name,s)=(None,t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I M Run.
destruct(YcW s t(Some name)_ _ Run)as(body & ls & sh & ret & u & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
change(FLOOKUP(globals(Yl t))k=FLOOKUP(globals s)k);rewrite Frame.
pose proof(proj1(forallb_forall _ _)YjeC k I)as Check;apply andb_true_iff in Check as[Closed Checked].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exact(Yao _ _ Closed(_,en)(proj1 M)Checked _ _ Body).
Qed.

Theorem YhIC {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp target kb registry key:
let P:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->P s ->Ym1 s tx hp log kb target registry ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n key<=w2n log ->Ya s(strlit "outer")(Yv target) ->Ya s(strlit "addr")key ->
evaluate(Yo3,s)=(None,t) ->P t.
Proof.
intros P M(Pair & Orders) (_ & (_ & Slot) & Base & Al & H & Fit & J & Cap & (Tr & Far & _) & _)PL Before After Bo Arr FloorLo Early T K Run.
unfold Yo3 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YabH,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(Yakj s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)
as(Loc & G & Keep0 & h & src & Ptr & A & Span & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(YaCy mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner")
(YP _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)
ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)
as(en & fin & rv & Entry & Exit & Tab & Key & Val & Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(Yl en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact(YP _ _ _ _ Alloc M)).
assert(He:Yo en h)by(change(Yo(Yl en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D & _ & B & _).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)B).
assert(Re:YaM en h target).
{ apply(Yqf en hp h target);[apply(Yed s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YAV s hp target b len Tr Seg);unfold YA in W;lia. }
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Pen:P en).
{ split.
- refine(YbUi s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp h
M Pair H He A ltac:(lia)Before After ltac:(lia)FloorLo _ _ _ _ _ Dom Byte(fun a Bound _=>Old a Bound)).
+ left;left;left;unfold Ybp;right;right;right;left;right;split;reflexivity.
+ rewrite Gl;apply(Ydqf s mid(strlit "inner"));[cbn;tauto|exact M|exact Alloc].
+ rewrite Gl;apply(Ydqf s mid(strlit "inner"));[cbn;tauto|exact M|exact Alloc].
+ rewrite Gl;apply(Ydqe s mid(strlit "inner"));[cbn;tauto|exact M|exact Alloc].
+ intros[];rewrite Gl;apply(Ydqe s mid(strlit "inner"));[cbn;tauto|exact M|exact Alloc|cbn;tauto|exact M|exact Alloc].
- exact(YbX8 head s en bs pl rows n bo arr tx log buf msg fence first packet stop hp H Old(proj1 Pair)Orders). }
pose proof(proj1 Pair)as(u & _ & _ & _ & Pu & _ & _ & _ & TxEnd & FM & MF & FH & _).
pose proof(eq_trans(eq_sym H)Pu)as Eq;injection Eq as <-.
apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
refine(YhId head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h target key hp rv
Me Pen He Re PL Before After Bo Arr FloorLo Far Early _ _ _ Tab Key Val Ev).
- unfold Yj;rewrite Old;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- rewrite Gl,G by(cbn;tauto);exact J.
- rewrite Gl,G by(cbn;tauto);exact Cap.
Qed.
End QcZe.
